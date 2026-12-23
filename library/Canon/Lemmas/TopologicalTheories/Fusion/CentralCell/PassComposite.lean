/-
Passing a 1-morphism through a composite of module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cell

/-!
# Passing a 1-morphism through a composite

* `FarTopology.Fusion.passNat_compFunctor`: it is passing through the second factor followed by
  the image of passing through the first.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {L : Type u₄} [Bicategory.{w₄, v₄} L] {A : ModuleTwoCategory MC M}
  {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC L}

/-- Passing through a composite is passing through the second factor followed by the image of
passing through the first. -/
theorem passNat_compFunctor (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) {c c' : C}
    (f : c ⟶ c') (m : M) :
    (passNat (F.comp G) f m).hom =
      (pasteNat (passNat G f (F.obj m)) (G.toPseudofunctor.mapSquare (passNat F f m))).hom := by
  have hF : LegsComm (F.χNat f (𝟙 m)) (passNat F f m)
      (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m)).hom (𝟙 _) := by
    simp [LegsComm, passNat]
  have hG := chiNat_pass_legsComm G f (F.toPseudofunctor.mapId m)
  have hM := G.toPseudofunctor.mapSquare_legsComm hF
  have h := LegsComm.pasteNat hG hM
  let i := D.actHomIso (Iso.refl f)
    (G.toPseudofunctor.map₂Iso (F.toPseudofunctor.mapId m) ≪≫
      G.toPseudofunctor.mapId (F.obj m))
  change i.inv ▷ _ ≫ (compχNat F G f (𝟙 m)).hom = _
  unfold LegsComm at h
  erw [G.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
  unfold compχNat
  erw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end FarTopology.Fusion

end
