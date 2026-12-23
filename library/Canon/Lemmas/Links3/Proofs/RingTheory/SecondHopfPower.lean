import Canon.Lemmas.RingTheory.GradedPrimitiveSplitting
import Canon.RingTheory.HopfAlgebra.SweedlerPower

/-!
# The second Hopf power

A proof about graded bialgebras uses the endomorphism `Bialgebra.doubling` of a commutative
bialgebra, the coproduct followed by the product.  It is the second of the official Hopf powers
`Hopf.sweedlerPower`.
-/

namespace Published3.Links

/-- **The second Hopf power.**  In a commutative bialgebra over a field the coproduct followed by
the product is the second Sweedler power. -/
theorem doubling_eq_sweedlerPower_two (K A : Type*) [Field K] [CommRing A] [Bialgebra K A] :
    (Bialgebra.doubling K A).toLinearMap = Hopf.sweedlerPower K A 2 := by
  have h : Hopf.sweedlerPower K A 2 = LinearMap.mul' K A ∘ₗ Coalgebra.comul := by
    simp [Hopf.sweedlerPower, pow_two, LinearMap.convMul_def]
  rw [h]
  rfl

end Published3.Links
