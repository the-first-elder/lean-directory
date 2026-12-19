import FoundraPayoutProof

open Foundra.PayoutProof

/-- Core bit characterization of `payoutFindings` (draft for bounty b-008;
    to be adapted to the exact published statement when it opens). -/
theorem payoutFindings_bits (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    ((payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 1) =
      if balanceMatches vaultBefore vaultAfter expected then 0 else 1) ∧
    ((payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter &&& 2) =
      if balanceMatches receiverAfter receiverBefore expected then 0 else 2) := by
  cases h1 : balanceMatches vaultBefore vaultAfter expected <;>
    cases h2 : balanceMatches receiverAfter receiverBefore expected <;>
    simp [payoutFindings, h1, h2]

/-- `payoutFindings` vanishes exactly when both balances match. -/
theorem payoutFindings_eq_zero_iff (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) :
    payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter = 0 ↔
      balanceMatches vaultBefore vaultAfter expected = true ∧
        balanceMatches receiverAfter receiverBefore expected = true := by
  cases h1 : balanceMatches vaultBefore vaultAfter expected <;>
    cases h2 : balanceMatches receiverAfter receiverBefore expected <;>
    simp [payoutFindings, h1, h2]
