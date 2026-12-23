import Canon.Lemmas.ClassicalLanglands.DModule.AffineHom
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SelfExtension

/-!
# Simple D-modules on one affine open

On a smooth quasi-separated scheme let `A` be a simple quasi-coherent D-module with a non-zero
section on the affine open `U`. A self-extension of `A` whose sections on `U` split splits, and
`A` is the only simple D-module with its sections on `U`. For an intermediate extension `U` is an
affine neighbourhood of a point of its orbit, where the slice and the group acting on the open cell
make the sections explicit.

## Main results

* `ClassicalLanglands.exists_retraction_of_sections`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [QuasiSeparatedSpace X.left] {U : X.left.Opens}

omit [CharZero k] [Smooth X.hom] [QuasiSeparatedSpace X.left] in
/-- A module with a non-zero section on `U` does not vanish on `U`. -/
theorem not_isZero_over_of_ne_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {a : sectionsModule X M U} (ha : a ≠ 0) : ¬ IsZero (M.over U) := fun h =>
  ha (((SheafOfModules.isZero_over_iff M).1 h U le_rfl).elim _ _)

variable (hU : IsAffineOpen U) {A : DModule X} [Simple A] {a : sectionsModule X A.obj U}
  (ha : a ≠ 0)

include hU ha

/-- A self-extension of a simple D-module whose sections on an affine open split splits. -/
theorem exists_retraction_of_sections {E : DModule X} {i : A.obj ⟶ E.obj} {q : E.obj ⟶ A.obj}
    {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (φ : sectionsModule X A.obj U →ₗ[differentialOperatorsOn X U] sectionsModule X E.obj U)
    (hφ : ∀ x, q.val.app (op U) (φ x) = x) : ∃ r : E.obj ⟶ A.obj, i ≫ r = 𝟙 A.obj := by
  obtain ⟨σ, hσ⟩ := exists_overApp_eq hU A.property φ
  refine exists_retraction_of_section_over
    (fun V hV => QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV.isCompact U.isOpen
      hU.isCompact) (not_isZero_over_of_ne_zero ha) hS (σ := σ) (hom_over_ext hU A.property ?_)
  exact fun x => (congrArg (q.val.app (op U)) (hσ x)).trans (hφ x)

end SatakePackage.ClassicalLanglands
