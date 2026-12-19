import Geppetto

open LeanSVM
open LeanSVM.Verify

namespace Draft021

/-- The state `transferLamports` leaves on success, store by store. -/
def transferState (src dst : LeanSVM.AccountView) (amount : UInt64) (s : SvmState) : SvmState :=
  (s.writeU64 (src + ABI.accLamportsOffset)
      (s.readU64 (src + ABI.accLamportsOffset) - amount)).writeU64
    (dst + ABI.accLamportsOffset)
      (s.readU64 (dst + ABI.accLamportsOffset) + amount)

theorem transferLamports_state (src dst : LeanSVM.AccountView) (amount : UInt64) (s s' : SvmState)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    amount ≤ s.readU64 (src + ABI.accLamportsOffset) ∧
    (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64 ∧
    s' = transferState src dst amount s := by
  unfold Geppetto.AccountView.transferLamports LeanSVM.AccountView.lamports at h
  dsimp only [bind, SolanaM.bind] at h
  cases hpe : pubkeyEq (LeanSVM.AccountView.keyPtr src) (LeanSVM.AccountView.keyPtr dst) s with
  | err _ _ => rw [hpe] at h; cases h
  | ok same s0 =>
    rw [hpe] at h; dsimp only at h
    have hs0 : s0 = s := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ same s s0).mp hpe |>.2
    rw [hs0] at h
    cases same
    · simp only [Bool.not_false, ↓reduceIte, SolanaM.require, SolanaM.pure] at h
      unfold LeanSVM.rawLoadU64 at h
      dsimp only at h
      by_cases hge : s.readU64 (src + ABI.accLamportsOffset) ≥ amount
      · have hgeT : decide (s.readU64 (src + ABI.accLamportsOffset) ≥ amount) = true :=
          decide_eq_true hge
        rw [hgeT] at h; simp [SolanaM.pure] at h
        cases hadd : checkedAdd64 (s.readU64 (dst + ABI.accLamportsOffset)) amount s with
        | err _ _ => rw [hadd] at h; cases h
        | ok newDst sadd =>
          rw [hadd] at h
          have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newDst s sadd).mp hadd
          refine ⟨hge, hspec.1, ?_⟩
          rcases hspec with ⟨-, rfl, -, rfl⟩
          simp only [LeanSVM.AccountView.setLamports, LeanSVM.rawStoreU64] at h
          unfold transferState
          cases h
          rfl
      · have hgeF : decide (s.readU64 (src + ABI.accLamportsOffset) ≥ amount) = false :=
          decide_eq_false hge
        rw [hgeF] at h; simp [SolanaM.fail] at h
    · simp [SolanaM.require, SolanaM.fail] at h

theorem spansDisjoint_off (a b : UInt64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    spansDisjoint a 8 b 8 := by
  unfold spansDisjoint
  simpa using hd

/-- Draft exact-readback version for bounty b-021 (adapt hypotheses to the
    published statement when it opens). -/
theorem transferLamports_exact_draft (src dst : LeanSVM.AccountView) (amount : UInt64)
    (s s' : SvmState)
    (hsrc8 : (src + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hdst8 : (dst + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hdisj : (src + ABI.accLamportsOffset).toNat + 8 ≤ (dst + ABI.accLamportsOffset).toNat ∨
      (dst + ABI.accLamportsOffset).toNat + 8 ≤ (src + ABI.accLamportsOffset).toNat)
    (h : Geppetto.AccountView.transferLamports src dst amount s = .ok () s') :
    s'.readU64 (src + ABI.accLamportsOffset) =
        s.readU64 (src + ABI.accLamportsOffset) - amount ∧
    s'.readU64 (dst + ABI.accLamportsOffset) =
        s.readU64 (dst + ABI.accLamportsOffset) + amount := by
  obtain ⟨-, -, rfl⟩ := transferLamports_state src dst amount s s' h
  unfold transferState
  constructor
  · rw [readU64_writeU64_disjoint_span _ _ _ _ hdst8 hsrc8 (spansDisjoint_off _ _ hdisj.symm),
      SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same]

end Draft021
