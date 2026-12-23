import Canon.Lemmas.RootSystem.TypeASchur
import Canon.Published3.SymmetricFunction.Alternant

/-!
# The staircase of type `A`

The exponents `n, n - 1, …, 0`, whose weight is the Weyl vector of type `A_n`, are the staircase in
`n + 1` variables.
-/

namespace Published3.Links

/-- The decreasing vector of type `A_n` is the staircase in `n + 1` variables. -/
theorem typeADelta_eq_addStaircase (n : ℕ) :
    QuantumGroup.CartanDatum.typeADelta n = addStaircase 0 :=
  funext fun _ => (Nat.zero_add _).symm

end Published3.Links
