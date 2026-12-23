import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.Smooth.Basic

/-!
# The variables of a contracting chart

The algebra of a contracting chart is smooth, and consists of polynomials over the base.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.smooth_point`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.polynomialEquiv`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.ContractingChart

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth

/-- The algebra of a contracting chart is smooth. -/
theorem smooth_point (c : X.ContractingChart) : Algebra.Smooth k (X.p.obj c.point) := by
  have : Algebra.Smooth c.base (MvPolynomial (Fin c.n) c.base) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (MvPolynomial (Fin c.n) c.base) := .comp k c.base _
  exact .of_equiv c.coordinates.symm

/-- The algebra of a contracting chart as one over the base. -/
abbrev baseAlgebra (c : X.ContractingChart) : Algebra c.base (X.p.obj c.point) :=
  (c.coordinates.symm.toRingEquiv.toRingHom.comp MvPolynomial.C).toAlgebra

theorem isScalarTower_baseAlgebra (c : X.ContractingChart) :
    letI := c.baseAlgebra
    IsScalarTower k c.base (X.p.obj c.point) :=
  letI := c.baseAlgebra
  .of_algebraMap_eq fun r => (c.coordinates.symm.commutes r).symm

/-- The coordinates of a contracting chart are linear over the base. -/
def polynomialEquiv (c : X.ContractingChart) : letI := c.baseAlgebra
    MvPolynomial (Fin c.n) c.base ≃ₐ[c.base] X.p.obj c.point :=
  letI := c.baseAlgebra
  AlgEquiv.ofRingEquiv (f := c.coordinates.symm.toRingEquiv) fun _ => rfl

end DerivedGeometry.ClassicalPrestack.ContractingChart

end
