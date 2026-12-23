import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Mate

/-!
# Pseudofunctors on composites of three 1-morphisms

The comparison of a composite of three images with the image of the composite is natural, commutes
with a further factor on either side, and carries a square from one side of the middle factor to
the other.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  (F : Pseudofunctor B C) {a b c d e : B}

/-- The comparison of composites of three is natural in the outer factors. -/
theorem map₃Iso_natural {f f' : a ⟶ b} (g : b ⟶ c) {h h' : c ⟶ d} (η : f ≅ f') (θ : h ≅ h') :
    whiskerRightIso (F.map₂Iso η) _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (F.map₂Iso θ)) ≪≫ map₃Iso F f' g h' =
      map₃Iso F f g h ≪≫
        F.map₂Iso (whiskerRightIso η _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ θ)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  simp

/-- A square of a pseudofunctor. -/
abbrev mapBicatSquare {a' b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) : BicatSquare (F.map u) (F.map v) (F.map f) (F.map g) :=
  (F.mapComp f v).symm ≪≫ F.map₂Iso s ≪≫ F.mapComp u g

/-- A further factor in front. -/
theorem map₃Iso_prepend (v : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d) {z : B} (h : d ⟶ z) :
    whiskerLeftIso _ (map₃Iso F f g h) ≪≫ (F.mapComp v _).symm ≪≫
        F.map₂Iso (α_ v f (g ≫ h)).symm =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp v f).symm _ ≪≫ map₃Iso F (v ≫ f) g h := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [BicatSquare.map₂_associator_inv]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- A further factor behind. -/
theorem map₃Iso_append (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {z : B} (u : d ⟶ z) :
    whiskerRightIso (map₃Iso F f g h) _ ≪≫ (F.mapComp _ u).symm ≪≫
        F.map₂Iso (α_ f (g ≫ h) u ≪≫ whiskerLeftIso f (α_ g h u)) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (F.mapComp h u).symm) ≪≫ map₃Iso F f g (h ≫ u) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left]
  simp [F.map₂_associator]

/-- A square carried from behind the middle factor to its front. -/
theorem map₃Iso_transfer {c' : B} {f : a ⟶ b} {g : b ⟶ c} {w : b ⟶ e} {g' : e ⟶ c'} {v : c ⟶ c'}
    {h : c' ⟶ d} (s : BicatSquare g g' w v) :
    whiskerLeftIso _ (whiskerLeftIso _ (F.mapComp v h)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (mapBicatSquare F s).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp f w).symm _ ≪≫ map₃Iso F (f ≫ w) g' h =
      map₃Iso F f g (v ≫ h) ≪≫
        F.map₂Iso (whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso s.symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right]
  simp [F.map₂_associator, BicatSquare.map₂_associator_inv]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- Identities on either side of the middle factor are omitted. -/
theorem map₃Iso_id (g : a ⟶ b) :
    map₃Iso F (𝟙 a) g (𝟙 b) ≪≫ F.map₂Iso (λ_ _ ≪≫ ρ_ g) =
      whiskerRightIso (F.mapId a) _ ≪≫ λ_ _ ≪≫ whiskerLeftIso _ (F.mapId b) ≪≫ ρ_ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_left_unitor, F.map₂_right_unitor]
  simp
  rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc]
  simp

/-- A factor in front of the middle one joins it, followed by a 2-cell on the two. -/
theorem map₃Iso_middle_left (f : a ⟶ b) {m : B} (W : b ⟶ m) (G : m ⟶ c) {g : b ⟶ c} (T : W ≫ G ≅ g)
    (h : c ⟶ d) :
    map₃Iso F (f ≫ W) G h ≪≫
        F.map₂Iso (α_ f W (G ≫ h) ≪≫
          whiskerLeftIso f ((α_ W G h).symm ≪≫ whiskerRightIso T h)) =
      whiskerRightIso (F.mapComp f W) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((F.mapComp W G).symm ≪≫ F.map₂Iso T) _) ≪≫ map₃Iso F f g h := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right]
  simp [F.map₂_associator, BicatSquare.map₂_associator_inv]
  rw [whisker_exchange_assoc]
  simp

/-- A factor behind the middle one joins it, followed by a 2-cell on the two. -/
theorem map₃Iso_middle_right (f : a ⟶ b) {m : B} (G : b ⟶ m) (W : m ⟶ c) {g : b ⟶ c} (T : G ≫ W ≅ g)
    (h : c ⟶ d) :
    map₃Iso F f G (W ≫ h) ≪≫
        F.map₂Iso (whiskerLeftIso f ((α_ G W h).symm ≪≫ whiskerRightIso T h)) =
      whiskerLeftIso _ (whiskerLeftIso _ (F.mapComp W h) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ((F.mapComp G W).symm ≪≫ F.map₂Iso T) _) ≪≫ map₃Iso F f g h := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right]
  simp [BicatSquare.map₂_associator_inv]

end Canon
