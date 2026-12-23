import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveToHomotopy

/-!
# Natural transformations into an operator category

Let a category lie over another one with small morphisms, as the operator categories lie over
pointed finite sets.  A natural transformation whose components are strongly cocartesian over one
arrow of the base is a coCartesian transformation of the nerves.

## Main results

* `InfinityCat.isCoCartesianTransformation_nerveHomotopy`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{0} D] {P : C ⥤ D}
  {π : nerve C ⟶ nerve D}
  (hπ : ∀ (n : SimplexCategoryᵒᵖ) (F : (nerve C).obj n),
    (π.app n F : ComposableArrows D n.unop.len) = F ⋙ P)
  {J : Type (u + 1)} [Category.{u} J] {F G : J ⥤ C}

include hπ in
/-- The nerve of a functor into the fibre over an object is constant over the base. -/
theorem nerveMap_comp_eq_const {R : D} (h : F ⋙ P = (Functor.const J).obj R) :
    nerveMap F ≫ π = SSet.const (nerveEquiv.symm R) := by
  ext n x
  exact (hπ n _).trans ((congrArg (x ⋙ ·) h).trans
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl))

include hπ in
/-- **Transformations with strongly cocartesian components are coCartesian.** -/
theorem isCoCartesianTransformation_nerveHomotopy (α : F ⟶ G) {R S : D} (f : R ⟶ S)
    (hF : nerveMap F ≫ π = SSet.const (nerveEquiv.symm R))
    (hG : nerveMap G ≫ π = SSet.const (nerveEquiv.symm S))
    (hα : ∀ j, P.IsStronglyCocartesian f (α.app j)) :
    IsCoCartesianTransformation π (nerve.edgeMk f).edge (nerveHomotopy α) := by
  refine ⟨cylinder_hom_ext ?_ ?_ fun x => ?_, fun x => ?_⟩
  · rw [ι₀_nerveHomotopy_assoc, hF, ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · rw [ι₁_nerveHomotopy_assoc, hG, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    have h₁ := component_eq_app_σ (nerveHomotopy α ≫ π) (nerveEquiv.symm j)
    have h₂ := component_eq_app_σ (snd (nerve J) Δ[1] ≫ yonedaEquiv.symm (nerve.edgeMk f).edge)
      (nerveEquiv.symm j)
    refine h₁.symm.trans (Eq.trans ?_ ((component_snd_yonedaEquiv_symm _ _).symm.trans h₂))
    refine (component_comp (nerveHomotopy α) π _).trans
      ((congrArg (π.app _) (component_nerveHomotopy α j)).trans
        ((app_mk₁_of_eq_comp hπ _).trans ?_))
    have := (hα j).toIsHomLift
    subst_hom_lift P f (α.app j)
    rfl
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    rw [component_nerveHomotopy α j]
    exact isCoCartesianEdge_mk₁_of_isStronglyCocartesian hπ (hα j)

end InfinityCat
