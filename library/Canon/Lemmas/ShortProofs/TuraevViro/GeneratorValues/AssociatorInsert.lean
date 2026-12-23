/-
A morphism on some legs of a vertex, applied after turning them to the front.
-/
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# Morphisms inside the word of a vertex

A morphism on the first legs of a turned vertex, turned back, is the morphism on those legs where
they stand.  So the contraction along an edge, which is read from that edge, inserts the mate of
one vertex in the word of the other.

## Main results

* `turnList_comp_turnList`: turning, a morphism, turning back.
* `appIso_inv_whiskerRight`: a morphism of one leg into a word, with the other legs in two words.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} (A : ι → C)

/-- A morphism of one leg into a word, with the other legs split into two words. -/
theorem appIso_inv_whiskerRight (q : ι) (W M K : List ι) (θ : A q ⟶ listObj A W) :
    θ ▷ listObj A (M ++ K) ≫ (appIso A W (M ++ K)).inv =
      (appIso A (q :: M) K).hom ≫ (θ ▷ listObj A M ≫ (appIso A W M).inv) ▷ listObj A K ≫
        (appIso A (W ++ M) K).inv ≫ (castIso A (List.append_assoc W M K)).hom := by
  have h : (appIso A W (M ++ K)).inv = listObj A W ◁ (appIso A M K).hom ≫ (α_ _ _ _).inv ≫
      (appIso A W M).inv ▷ listObj A K ≫ (appIso A (W ++ M) K).inv ≫
        (castIso A (List.append_assoc W M K)).hom := by
    rw [appIso_eq]
    simp
  rw [h, appIso_cons_hom, Category.assoc, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **Turning, a morphism on the first legs, and turning back.** -/
theorem turnList_comp_turnList {K L L' : List ι} (g : listObj A L ⟶ listObj A L')
    (ψ : 𝟙_ C ⟶ listObj A (K ++ L)) :
    turnList A L' K rfl rfl (turnList A K L rfl rfl ψ ≫ (appIso A L K).hom ≫
        g ▷ listObj A K ≫ (appIso A L' K).inv) =
      ψ ≫ (appIso A K L).hom ≫ listObj A K ◁ g ≫ (appIso A K L').inv := by
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id,
    Category.id_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_id g, turnEquiv_comp_tensorHom, turnEquiv_turnEquiv, id_tensorHom]
  simp only [Category.assoc]

end ShortProofs.TuraevViroExtended
