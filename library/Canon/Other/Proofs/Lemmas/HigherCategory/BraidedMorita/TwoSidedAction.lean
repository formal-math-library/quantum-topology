import Canon.Other.Proofs.Lemmas.Category.Center.TwoSidedModule
import Canon.Other.Proofs.Lemmas.Category.Action.Cocontinuous
import Canon.Other.Proofs.Lemmas.Category.TwoSidedTensor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Two-sided actions given by endofunctors

When a monoidal functor to cocontinuous linear endofunctors restricts along pairs to
multiplication from both sides, monoidally, the action it gives is a two-sided action.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ u₁

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)
  {Q : Type u₁} [Category.{v₁} Q] [MonoidalCategory Q]
  (J : C.carrierᴹᵒᵖ × C.carrier ⥤ Q) [J.Monoidal]
  (G : Q ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : J ⋙ G ≅ C.twoSidedTensorMop) [NatTrans.IsMonoidal α.hom]

/-- A monoidal functor to endofunctors that is multiplication from both sides on pairs gives a
two-sided action. -/
noncomputable def TwoSidedAction.ofEndofunctor :
    letI := leftActionOfCocontinuous G
    TwoSidedAction J :=
  letI := leftActionOfCocontinuous G
  { iso := fun p x ↦ ((ObjectProperty.ι _).mapIso (α.app p).unmop).app x
    naturality_left := fun {p q} f x ↦
      congrArg (fun t ↦ t.unmop.hom.app x) (α.hom.naturality f)
    naturality_right := fun p x y g ↦ (α.hom.app p).unmop.hom.naturality g
    iso_unit := fun x ↦ by
      have h : G.map (ε J) ≫ α.hom.app (𝟙_ _) = η G ≫ ε C.twoSidedTensorMop := by
        have h₁ := NatTrans.IsMonoidal.unit (τ := α.hom)
        rw [comp_ε, Category.assoc] at h₁
        rw [← cancel_epi (ε G), h₁, Functor.Monoidal.ε_η_assoc]
      refine (congrArg (fun t ↦ t.unmop.hom.app x) h).trans ?_
      change (η G).unmop.hom.app x ≫ (ε C.twoSidedTensorMop).unmop.hom.app x =
        ((η G).unmop.hom.app x ≫ 𝟙 _) ≫ (λ_ x).inv ≫ (ρ_ _).inv
      rw [Category.comp_id]
      rfl
    iso_tensor := fun p q x ↦ by
      have h : G.map (μ J p q) ≫ α.hom.app (p ⊗ q) =
          δ G (J.obj p) (J.obj q) ≫ (α.hom.app p ⊗ₘ α.hom.app q) ≫
            μ C.twoSidedTensorMop p q := by
        have h₁ := NatTrans.IsMonoidal.tensor (τ := α.hom) p q
        rw [comp_μ, Category.assoc] at h₁
        rw [← cancel_epi (μ G (J.obj p) (J.obj q)), h₁, Functor.Monoidal.μ_δ_assoc]
      refine (congrArg (fun t ↦ t.unmop.hom.app x) h).trans ?_
      change (δ G (J.obj p) (J.obj q)).unmop.hom.app x ≫
          ((α.hom.app p ⊗ₘ α.hom.app q).unmop.hom.app x ≫
            (μ C.twoSidedTensorMop p q).unmop.hom.app x) =
        ((δ G (J.obj p) (J.obj q)).unmop.hom.app x ≫ 𝟙 _) ≫
          (G.obj (J.obj p)).unmop.obj.map ((α.hom.app q).unmop.hom.app x) ≫
            (α.hom.app p).unmop.hom.app _ ≫ (μ C.twoSidedTensorMop p q).unmop.hom.app x
      rw [Category.comp_id]
      refine congrArg (_ ≫ ·) ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
      exact ((α.hom.app p).unmop.hom.naturality ((α.hom.app q).unmop.hom.app x)).symm }

end Canon
