import Canon.Other.Proofs.Lemmas.Category.Action.BimoduleDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension

/-!
# Descent along a composite of central algebras

Transformations between cocontinuous linear functors out of a composite of central algebras are
given on pairs by families natural for morphisms of pairs and for the middle isomorphisms tensored
with pairs, so actions of composites descend along their projections.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}

namespace CentralAlgebraComposition

variable (γ : CentralAlgebraComposition C D T)

/-- The morphisms between values of the projection by which descent along it is tested: images of
morphisms of pairs and middle isomorphisms tensored with pairs. -/
def valueFamily : ∀ ⦃x y : C.carrier × D.carrier⦄, (γ.proj.obj x ⟶ γ.proj.obj y) → Prop :=
  fun x y f ↦ (∃ g : x ⟶ y, γ.proj.map g = f) ∨ γ.middleFamily f

/-- A composite of central algebras descends along its projection. -/
theorem descendsAlong {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
    [IsLocallyPresentable.{v} Z] :
    DescendsAlong γ.proj γ.valueFamily
      (fun F : T.carrier ⥤ Z ↦ IsCocontinuousLinear k F)
      (fun G : Z ⥤ Z ↦ IsCocontinuousLinear k G) where
  map_mem f := .inl ⟨f, rfl⟩
  exists_natTrans {F G} hF hG t ht := by
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    let θ : γ.proj ⋙ F ⟶ γ.proj ⋙ G :=
      { app := t, naturality := fun _ _ f ↦ ht _ (.inl ⟨f, rfl⟩) }
    obtain ⟨η, hη⟩ := γ.universal.exists_natTrans hF hG (fun c d ↦ t (c, d))
      (fun f d ↦ θ.naturality (f ×ₘ 𝟙 d)) (fun c _ _ g ↦ θ.naturality (𝟙 c ×ₘ g))
      (fun c b d ↦ γ.map_balance θ (fun _ _ f hf ↦ ht f (.inr hf)) c b d)
    exact ⟨η, fun x ↦ hη x.1 x.2⟩
  app_eq hF hG f g hf hg h p :=
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    γ.universal.hom_ext hF hG f g hf hg (fun c d ↦ h (c, d)) p
  tensorLeft_comp A _ hF := (T.toTensorCat.isCocontinuousLinear_tensorLeft A).comp hF
  tensorRight_comp A _ hF := (T.toTensorCat.isCocontinuousLinear_tensorRight A).comp hF
  comp hF hG := hF.comp hG

end CentralAlgebraComposition

end Canon
