/-
Gradings of the rings, products, and modules as linear functors.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Mathlib.Algebra.DirectSum.Module

/-!
# Gradings of the rings, products, and modules as linear functors

The functions on an open are the direct sum of the functions of each weight.  The product of two
diagrams of graded rings is their product for equivariant morphisms.  Complex conjugation turns
the scalars on a point into a functor that is additive but no module.

## Main results

* `FurtherTheory.EquivariantSheaf.isInternal_piece`
* `FurtherTheory.EquivariantSheaf.existsUnique_map_prod`
* `FurtherTheory.EquivariantSheaf.not_isLinearCopresheaf_conjScalars`
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}

variable (X) in
/-- **The functions on an open are the direct sum of the functions of each weight.** -/
theorem isInternal_piece (U : P) : DirectSum.IsInternal (X.piece U) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨LaurentCoaction.iSupIndep_piece, LaurentCoaction.iSup_piece (X.isCoaction U)⟩

/-- **The universal property of the product.** -/
theorem existsUnique_map_prod (φ : Map X Y) (ψ : Map X Z) :
    ∃! θ : Map X (Y.prod Z), θ.comp (Map.fst Y Z) = φ ∧ θ.comp (Map.snd Y Z) = ψ := by
  refine ⟨Map.lift φ ψ, ⟨Map.lift_fst φ ψ, Map.lift_snd φ ψ⟩, ?_⟩
  rintro θ ⟨rfl, rfl⟩
  rw [← Map.comp_lift, Map.lift_fst_snd, Map.comp_id]

/-- The scalars on a point, on which functions act by their complex conjugates. -/
def conjScalars : point.Site ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ
  map f := ModuleCat.ofHom (LinearMap.mulRight ℂ (starRingEnd ℂ (pointScalar f)))
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun r : ℂ => by
    show r * starRingEnd ℂ (pointScalar (𝟙 A)) = r
    rw [pointScalar_id, map_one, mul_one]
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun r : ℂ => by
    show r * starRingEnd ℂ (pointScalar (f ≫ g)) =
      r * starRingEnd ℂ (pointScalar f) * starRingEnd ℂ (pointScalar g)
    rw [pointScalar_comp, map_mul, mul_assoc]

/-- They respect sums. -/
theorem conjScalars_map_add {A B : point.Site} (f g : A ⟶ B) :
    conjScalars.map (f + g) = conjScalars.map f + conjScalars.map g :=
  ModuleCat.hom_ext <| LinearMap.ext fun r : ℂ => by
    show r * starRingEnd ℂ (pointScalar (f + g)) =
      r * starRingEnd ℂ (pointScalar f) + r * starRingEnd ℂ (pointScalar g)
    rw [← one_smul ℂ f, pointScalar_smul_add, one_smul, one_smul, map_add, mul_add]

/-- **They are no module**: scalars do not act by themselves. -/
theorem not_isLinearCopresheaf_conjScalars :
    ¬Linear.IsLinearCopresheaf ℂ point.Site conjScalars := fun h => by
  let A : point.Site := ⟨PUnit.unit, 0⟩
  have h₁ : (1 : ℂ) * starRingEnd ℂ (pointScalar (Complex.I • 𝟙 A + 0)) =
      Complex.I * (1 * starRingEnd ℂ (pointScalar (𝟙 A))) +
        1 * starRingEnd ℂ (pointScalar (0 : A ⟶ A)) :=
    ConcreteCategory.congr_hom (h Complex.I (𝟙 A) 0) (1 : ℂ)
  rw [pointScalar_smul_add, pointScalar_id, show pointScalar (0 : A ⟶ A) = 0 from rfl] at h₁
  have h₂ := congrArg Complex.im h₁
  norm_num at h₂

end FurtherTheory.EquivariantSheaf

end
