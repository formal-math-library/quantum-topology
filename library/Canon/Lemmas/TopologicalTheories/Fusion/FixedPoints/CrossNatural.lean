/-
Naturality of the square pasted from a cell and a naturality square of half-braidings.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.TensorSquares

/-!
# Naturality of the cross square

The square `crossSquare n γ g` is natural in a compatible 2-morphism of the braided 1-morphism and
in an arbitrary 2-morphism of the 1-morphism it passes.

## Main results

* `FarTopology.Fusion.legsComm_crossSquare_left`, `FarTopology.Fusion.legsComm_crossSquare_right`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a a' x x' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'}

/-- The legs of the cross square are those of the pasted squares along the tensorator. -/
theorem legsComm_crossSquare (n : FamilySquares S h) {f : a ⟶ a'} (γ : CellOver S h h' f)
    (g : x ⟶ x') :
    LegsComm (crossSquare n γ g) (sqVPaste (n g) (γ x'))
      (S.tensorHomIso (λ_ f).symm (ρ_ g).symm ≪≫ (tensorator S.tensor (𝟙 a) f g (𝟙 x')).symm).hom
      (tensorator S.tensor g (𝟙 x') (𝟙 a) f ≪≫ S.tensorHomIso (ρ_ g) (λ_ f)).inv := by
  unfold LegsComm crossSquare
  simp only [sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id_assoc]
  simp

/-- A 2-morphism of the second factor of the tensorator with an identity, on the first side. -/
theorem map₂_tensorator_first {a a' x x' : M} {f f' : a ⟶ a'} (η : f ⟶ f') (g : x ⟶ x') :
    S.tensor.map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ≫ (S.tensor.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 x')).hom ≫
      S.tensor.map (𝟙 a ×ₘ g) ◁ S.tensor.map₂ (η ×ₘ 𝟙 (𝟙 x')) ≫
      (S.tensor.mapComp (𝟙 a ×ₘ g) (f' ×ₘ 𝟙 x')).inv ≫
      S.tensor.map₂ ((λ_ f').hom ×ₘ (ρ_ g).hom) = S.tensor.map₂ (η ×ₘ 𝟙 g) := by
  rw [← Pseudofunctor.map₂_whisker_left_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- A 2-morphism of the second factor of the tensorator with an identity, on the second side. -/
theorem map₂_tensorator_second {a a' x x' : M} {f f' : a ⟶ a'} (η : f ⟶ f') (g : x ⟶ x') :
    S.tensor.map₂ ((ρ_ g).inv ×ₘ (λ_ f).inv) ≫ (S.tensor.mapComp (g ×ₘ 𝟙 a) (𝟙 x' ×ₘ f)).hom ≫
      S.tensor.map (g ×ₘ 𝟙 a) ◁ S.tensor.map₂ (𝟙 (𝟙 x') ×ₘ η) ≫
      (S.tensor.mapComp (g ×ₘ 𝟙 a) (𝟙 x' ×ₘ f')).inv ≫
      S.tensor.map₂ ((ρ_ g).hom ×ₘ (λ_ f').hom) = S.tensor.map₂ (𝟙 g ×ₘ η) := by
  rw [← Pseudofunctor.map₂_whisker_left_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The cross square is natural in a 2-morphism of the braided 1-morphism which is compatible with
the cells at the target of the 1-morphism it passes. -/
theorem legsComm_crossSquare_left (n : FamilySquares S h) {f f' : a ⟶ a'}
    {γ : CellOver S h h' f} {δ : CellOver S h h' f'} {η : f ⟶ f'} (g : x ⟶ x')
    (hη : LegsComm (γ x') (δ x') (rightMap₂ η x') (leftMap₂ x' η)) :
    LegsComm (crossSquare n γ g) (crossSquare n δ g) (S.tensor.map₂ (η ×ₘ 𝟙 g))
      (S.tensor.map₂ (𝟙 g ×ₘ η)) := by
  have h₂ := ((legsComm_crossSquare n γ g).comp ((LegsComm.refl (n g)).sqVPaste hη)).comp
    (LegsComm.inv
      (S.tensorHomIso (λ_ f').symm (ρ_ g).symm ≪≫ (tensorator S.tensor (𝟙 a) f' g (𝟙 x')).symm)
      (tensorator S.tensor g (𝟙 x') (𝟙 a) f' ≪≫ S.tensorHomIso (ρ_ g) (λ_ f')).symm
      (legsComm_crossSquare n δ g))
  convert h₂ using 1
  · rw [id_whiskerRight, Category.id_comp]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
    exact (map₂_tensorator_first η g).symm
  · rw [id_whiskerRight, Category.id_comp]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    exact (map₂_tensorator_second η g).symm

/-- A 2-morphism of the first factor of the tensorator with an identity, on the first side. -/
theorem map₂_tensorator_third {a a' x x' : M} (f : a ⟶ a') {g g' : x ⟶ x'} (θ : g ⟶ g') :
    S.tensor.map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ≫ (S.tensor.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 x')).hom ≫
      S.tensor.map₂ (𝟙 (𝟙 a) ×ₘ θ) ▷ S.tensor.map (f ×ₘ 𝟙 x') ≫
      (S.tensor.mapComp (𝟙 a ×ₘ g') (f ×ₘ 𝟙 x')).inv ≫
      S.tensor.map₂ ((λ_ f).hom ×ₘ (ρ_ g').hom) = S.tensor.map₂ (𝟙 f ×ₘ θ) := by
  rw [← Pseudofunctor.map₂_whisker_right_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- A 2-morphism of the first factor of the tensorator with an identity, on the second side. -/
theorem map₂_tensorator_fourth {a a' x x' : M} (f : a ⟶ a') {g g' : x ⟶ x'} (θ : g ⟶ g') :
    S.tensor.map₂ ((ρ_ g).inv ×ₘ (λ_ f).inv) ≫ (S.tensor.mapComp (g ×ₘ 𝟙 a) (𝟙 x' ×ₘ f)).hom ≫
      S.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 a)) ▷ S.tensor.map (𝟙 x' ×ₘ f) ≫
      (S.tensor.mapComp (g' ×ₘ 𝟙 a) (𝟙 x' ×ₘ f)).inv ≫
      S.tensor.map₂ ((ρ_ g').hom ×ₘ (λ_ f).hom) = S.tensor.map₂ (θ ×ₘ 𝟙 f) := by
  rw [← Pseudofunctor.map₂_whisker_right_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The cross square is natural in a 2-morphism of the passed 1-morphism along which the squares
are natural. -/
theorem legsComm_crossSquare_right (n : FamilySquares S h) {f : a ⟶ a'} (γ : CellOver S h h' f)
    {g g' : x ⟶ x'} (θ : g ⟶ g')
    (hn : LegsComm (n g) (n g') (S.tensor.map₂ (𝟙 (𝟙 a) ×ₘ θ)) (S.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 a)))) :
    LegsComm (crossSquare n γ g) (crossSquare n γ g') (S.tensor.map₂ (𝟙 f ×ₘ θ))
      (S.tensor.map₂ (θ ×ₘ 𝟙 f)) := by
  have h₂ := ((legsComm_crossSquare n γ g).comp (hn.sqVPaste (LegsComm.refl (γ x')))).comp
    (LegsComm.inv
      (S.tensorHomIso (λ_ f).symm (ρ_ g').symm ≪≫ (tensorator S.tensor (𝟙 a) f g' (𝟙 x')).symm)
      (tensorator S.tensor g' (𝟙 x') (𝟙 a) f ≪≫ S.tensorHomIso (ρ_ g') (λ_ f)).symm
      (legsComm_crossSquare n γ g'))
  convert h₂ using 1
  · rw [whiskerLeft_id, Category.comp_id]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
    exact (map₂_tensorator_third f θ).symm
  · rw [whiskerLeft_id, Category.comp_id]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    exact (map₂_tensorator_fourth f θ).symm

end FarTopology.Fusion

end
