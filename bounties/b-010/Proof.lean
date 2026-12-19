import Foundra.AuraProofMarket

open LeanSVM

namespace Foundra.AuraProofMarket

/-- Pair-match predicate, exactly the condition in `matchingVerdictReadsExactPair`. -/
def PairMatch (state : SvmState) (a b : Ptr) : Prop :=
  state.readU64 a ≠ 0 ∧ state.readU64 a = state.readU64 b ∧
    Verify.readPubkey state (a + 16) = Verify.readPubkey state (b + 16)

/-- `acceptedVerdict` computes the first matching pair's verdict, else 0. -/
theorem acceptedVerdict_eq (votes : Ptr) (state : SvmState) :
    acceptedVerdict votes state = .ok
      (if state.readU64 votes ≠ 0 ∧ state.readU64 votes = state.readU64 (votes + voteSize) ∧
            Verify.readPubkey state (votes + 16) =
              Verify.readPubkey state (votes + voteSize + 16)
          then state.readU64 votes
        else if state.readU64 votes ≠ 0 ∧
            state.readU64 votes = state.readU64 (votes + voteSize + voteSize) ∧
            Verify.readPubkey state (votes + 16) =
              Verify.readPubkey state (votes + voteSize + voteSize + 16)
          then state.readU64 votes
        else if state.readU64 (votes + voteSize) ≠ 0 ∧
            state.readU64 (votes + voteSize) = state.readU64 (votes + voteSize + voteSize) ∧
            Verify.readPubkey state (votes + voteSize + 16) =
              Verify.readPubkey state (votes + voteSize + voteSize + 16)
          then state.readU64 (votes + voteSize)
        else 0) state := by
  have h1 := matchingVerdictReadsExactPair votes (votes + voteSize) state
  have h2 := matchingVerdictReadsExactPair votes (votes + voteSize + voteSize) state
  have h3 := matchingVerdictReadsExactPair (votes + voteSize) (votes + voteSize + voteSize) state
  unfold acceptedVerdict
  simp only [Bind.bind, SolanaM.bind, h1, h2, h3, Pure.pure, SolanaM.pure]
  try split <;> try split <;> try split <;> try split <;> try split <;> try split <;> try split <;> try split
  all_goals (try simp only [SolanaM.pure])
  all_goals (try simp [Bind.bind, SolanaM.bind, h1, h2, h3, SolanaM.pure, Pure.pure])
  all_goals (try simp_all [Bind.bind, SolanaM.bind, h1, h2, h3, SolanaM.pure, Pure.pure])
  all_goals (try contradiction)
  all_goals (try (split <;> simp_all [SolanaM.pure, Pure.pure, Bind.bind, SolanaM.bind, h1, h2, h3]))

/-- Core characterization for bounty b-010 (draft; adapt to the published
    statement when it opens): `acceptedVerdict` returns a nonzero verdict
    exactly when one of the three report pairs matches. -/
theorem acceptedVerdict_spec (votes : Ptr) (state : SvmState) :
    ∃ v : UInt64, acceptedVerdict votes state = .ok v state ∧
      (v ≠ 0 ↔ PairMatch state votes (votes + voteSize) ∨
        PairMatch state votes (votes + voteSize + voteSize) ∨
        PairMatch state (votes + voteSize) (votes + voteSize + voteSize)) := by
  refine ⟨_, acceptedVerdict_eq votes state, ?_⟩
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [PairMatch])
  all_goals (try (constructor <;> intro h <;> simp_all))
  all_goals (try (intro h1 h2 h3 <;> simp_all))
  all_goals (try omega)
  all_goals (try (refine ⟨?_, ?_, ?_⟩ <;> assumption))
  all_goals (try (refine ⟨fun h => Or.inr (Or.inl h), ?_⟩))
  all_goals (try (intro h))
  all_goals (try (obtain (h | h | h) := h))
  all_goals (try exact h.1)
  all_goals (try exact h)
  all_goals (try (rw [← h.2.1]))
  all_goals (try exact h.1)

end Foundra.AuraProofMarket
