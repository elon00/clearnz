import LeanVerify.Correctness
namespace LeanVerify
def clearnzInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (clearnzMint clearnzInit 2 (2 * clearnzUnitCostWei)).isSome = true := by decide
example : clearnzMint { clearnzInit with locked := 2 } 1 clearnzUnitCostWei = none := by decide
example : clearnzAcceptOwner clearnzInit 0 = none := by decide
end LeanVerify
