/-
Simple objects of a multifusion category and their double duals.
-/
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.UnitEndTrace.Basic

/-!
# Double duals of simple objects of a multifusion category

* `TensorCat.nonempty_iso_rightDual_rightDual_of_isMultifusion`: in a multifusion category over
  any field, a simple object is isomorphic to its double dual.  The unit object need not be
  simple.
* `TensorCat.trace_quantumTraceB_mul_eq_of_simple`: for isomorphic simple objects of a
  multifusion category over an algebraically closed field and any isomorphisms with their
  double duals, the product of the scalars of the quantum trace of the isomorphism and of the
  quantum trace of the dual of its inverse is the same; the scalar of an endomorphism of the
  unit object is the trace of the composition with it.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

omit [IsAlgClosed k] in
include k in
/-- In a multifusion category over any field, a simple object `X` is isomorphic to its double
dual: `Xᘁᘁ` is a right dual and `X` is a left dual of the simple object `Xᘁ`. -/
theorem nonempty_iso_rightDual_rightDual_of_isMultifusion (X : C) [Simple X] :
    Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := by
  have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨e⟩ := IsMultifusion.nonempty_iso_of_exactPairing k (Xᘁ : C) ((Xᘁ : C)ᘁ : C) X
  exact ⟨e.symm⟩

/-- **Independence of the choices in a multifusion category.**  For isomorphic simple objects
of a multifusion category over an algebraically closed field and any isomorphisms with their
double duals, the product of the scalars of the quantum trace of the isomorphism and of the
quantum trace of the dual of its inverse is the same. -/
theorem trace_quantumTraceB_mul_eq_of_simple {X X₂ : C} [Simple X] (e : X ≅ X₂)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (ψ₂ : X₂ ≅ ((X₂ᘁ : C)ᘁ : C)) :
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ₂.hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ₂.invᘁ))) =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ.hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ.invᘁ))) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact trace_quantumTraceB_mul_eq_of_iso k (IsLocallyFinite.bijective_algebraMap_end k X) e
    ψ ψ₂

end TensorCat
