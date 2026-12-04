import LeanVerify.Transitions
namespace LeanVerify
def clearnzSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= clearnzMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
