/-
The loop parameters of the presentation by charges.
-/
import Canon.Lemmas.PlanarAlgebra.ChargePresentation
import Canon.PlanarAlgebra.Trace

/-!
# The loop parameters of the presentation by charges

In the presentation by the charges of tangles for the unit `c`, the closed string with unshaded
outer region has the value `c` and the closed string with shaded outer region the value `c⁻¹`;
the combination of tangles chosen to present a scalar has that scalar as its value.
-/

universe u

namespace PlanarAlgebraB

variable {K : Type*} [CommRing K] (L : ℕ → Type u) (c : Kˣ)

/-- In the presentation by charges the closed string with unshaded outer region has the value
`c`. -/
theorem Presentation.ofCharge_loopParameter_false :
    (Presentation.ofCharge L c).loopParameter false = c := by
  unfold Presentation.loopParameter
  rw [Presentation.ofCharge_partitionFunction_false, chargeFun_of, TangleB.charge_closeRight,
    TangleB.charge_one, zero_add]
  simp

/-- In the presentation by charges the closed string with shaded outer region has the value
`c⁻¹`. -/
theorem Presentation.ofCharge_loopParameter_true :
    (Presentation.ofCharge L c).loopParameter true = ((c⁻¹ : Kˣ) : K) := by
  unfold Presentation.loopParameter
  rw [Presentation.ofCharge_partitionFunction_true, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single, chargeFun_single, TangleB.charge_addStrandLeft,
    TangleB.charge_closeRight, TangleB.charge_one, zero_add, one_mul]
  simp

/-- The combination of tangles chosen to present a scalar in the presentation by charges has
that scalar as its value. -/
theorem Presentation.ofCharge_chargeFun_surjInv (k : ℕ) (x : K) :
    chargeFun c k (Function.surjInv ((Presentation.ofCharge L c).surjective k) x) = x :=
  Function.surjInv_eq ((Presentation.ofCharge L c).surjective k) x

end PlanarAlgebraB
