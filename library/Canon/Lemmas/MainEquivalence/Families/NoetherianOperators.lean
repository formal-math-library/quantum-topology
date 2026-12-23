import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.MainEquivalence.Frame.Coefficients

/-!
# Operators with coefficients in an algebra form a noetherian ring

## Main result

* `DerivedGeometry.CoordinateSystem.isNoetherianRing_tensor`
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k A R : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing R]
  [Algebra k R]

/-- **Differential operators with coefficients** in an algebra form a noetherian ring. -/
theorem isNoetherianRing_tensor {n : ℕ} (c : CoordinateSystem k A (Fin n))
    [IsNoetherianRing (R ⊗[k] A)] : IsNoetherianRing (R ⊗[k] differentialOperators k A) :=
  (c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a)
    R).isNoetherian_of_finite (R ⊗[k] differentialOperators k A)

end DerivedGeometry.CoordinateSystem

end
