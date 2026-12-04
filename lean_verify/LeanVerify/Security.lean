import LeanVerify.Invariants
namespace LeanVerify
theorem clearnz_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : clearnzMint st amt val = none := by
  simp [clearnzMint, hLock]

theorem clearnz_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * clearnzUnitCostWei) : clearnzMint st amt val = none := by
  unfold clearnzMint
  simp [Nat.not_le_of_lt hUnder]

theorem clearnz_zero_owner_rejected (st : ContractState) :
    clearnzAcceptOwner st 0 = none := by
  simp [clearnzAcceptOwner]
end LeanVerify
