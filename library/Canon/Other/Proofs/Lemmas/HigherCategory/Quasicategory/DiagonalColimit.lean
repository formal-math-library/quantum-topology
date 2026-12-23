import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.IteratedColimit
import Mathlib.CategoryTheory.Products.Basic

/-!
# Colimits over sifted indices

Over a category with final diagonal, a map in two variables takes two colimits it preserves in
each variable to a colimit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {J : Type} [SmallCategory J]

/-- The nerve of a product of categories as the product of the nerves. -/
noncomputable def nerveProdHom (C D : Type) [SmallCategory C] [SmallCategory D] :
    uliftFunctor.{u, 0}.obj (nerve (C × D)) ⟶
      uliftFunctor.{u, 0}.obj (nerve C) ⊗ uliftFunctor.{u, 0}.obj (nerve D) :=
  lift (uliftFunctor.map (nerveMap (CategoryTheory.Prod.fst C D)))
    (uliftFunctor.map (nerveMap (CategoryTheory.Prod.snd C D)))

instance (C D : Type) [SmallCategory C] [SmallCategory D] : IsIso (nerveProdHom.{u} C D) := by
  have : ∀ m, IsIso ((nerveProdHom.{u} C D).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ by
      obtain ⟨x⟩ := x
      obtain ⟨y⟩ := y
      have h₁ : x ⋙ CategoryTheory.Prod.fst C D = y ⋙ CategoryTheory.Prod.fst C D :=
        congrArg (fun z ↦ z.1.down) h
      have h₂ : x ⋙ CategoryTheory.Prod.snd C D = y ⋙ CategoryTheory.Prod.snd C D :=
        congrArg (fun z ↦ z.2.down) h
      refine congrArg ULift.up ?_
      change Functor.prod' (x ⋙ CategoryTheory.Prod.fst C D) (x ⋙ CategoryTheory.Prod.snd C D) =
        Functor.prod' (y ⋙ CategoryTheory.Prod.fst C D) (y ⋙ CategoryTheory.Prod.snd C D)
      rw [h₁, h₂],
    fun z ↦ ⟨⟨Functor.prod' z.1.down z.2.down⟩,
      Prod.ext (ULift.ext _ _ rfl) (ULift.ext _ _ rfl)⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable {X₀ X₁ Y : SSet.{u}} [Quasicategory Y]

/-- Over an index with final diagonal a map in two variables takes two colimits which it preserves
in each variable to a colimit. -/
theorem isColimitCylinder_lift_of_final_diag
    (hJ : ∀ l : J × J,
      Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag J)))))
    (μ : X₀ ⊗ X₁ ⟶ Y) {k₀ : uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ X₀}
    {k₁ : uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ X₁} {z₀ : X₀ _⦋0⦌} {z₁ : X₁ _⦋0⦌}
    (h₀ : ι₁ ≫ k₀ = const z₀) (h₁ : ι₁ ≫ k₁ = const z₁)
    (hfirst : ∀ y, IsColimitCylinder (k₀ ≫ lift (𝟙 _) (const y) ≫ μ) (μ.app _ (z₀, y)))
    (hsecond : ∀ x, IsColimitCylinder (k₁ ≫ lift (const x) (𝟙 _) ≫ μ) (μ.app _ (x, z₁))) :
    IsColimitCylinder (lift k₀ k₁ ≫ μ) (μ.app _ (z₀, z₁)) := by
  let U := uliftFunctor.{u, 0}
  let e := nerveProdHom.{u} J J
  have h := isColimitCylinder_pairCylinder μ h₀ h₁ (hfirst z₁) fun a ↦ hsecond _
  obtain ⟨H, eH, -⟩ := h.exists_homotopy
  have h' := (IsColimitCylinder.precomp_iff_rightAnodyne (eH ▸ H.h₁) e
    (rightAnodyne.of_isIso e)).2 h
  have h'' := h'.precomp (U.map (nerveMap (Functor.diag J)))
    fun H H' ↦ coconeSpace_o.isColimitCocone_reindex_final _ hJ H H'
  rw [← comp_whiskerRight_assoc, ← Category.assoc] at h''
  refine Eq.mp (congrArg (fun k ↦ IsColimitCylinder (k ≫ μ) (μ.app _ (z₀, z₁))) ?_) h''
  exact SSet.hom_ext fun _ ↦ rfl

end SSet
