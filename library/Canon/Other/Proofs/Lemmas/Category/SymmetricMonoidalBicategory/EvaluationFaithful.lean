import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationAt
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# Modifications at an object and at its dual

The component of a symmetric monoidal modification at an object determines the one at a dual of
it. Conversely an invertible 2-cell between two components at an object has exactly the partner at
the dual needed for naturality at the evaluation and at its right adjoint.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon.SymmetricMonoidalModification

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData HomFunctor
  SymmetricMonoidalTransformation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C} {θ θ' : SymmetricMonoidalTransformation H K}

/-- Two modifications agree at the unit. -/
theorem app_unit_eq (m m' : SymmetricMonoidalModification θ θ') : m.app unit = m'.app unit := by
  refine whiskerLeft_injective_of_iso H.unitComparison.counit ?_
  rw [← cancel_mono θ'.unitCell.hom, ← m.unitCell_compatible, ← m'.unitCell_compatible]

/-- Two modifications agreeing at an object agree at its dual. -/
theorem app_dual_eq (m m' : SymmetricMonoidalModification θ θ') {X : B} (d : SerreData X)
    (h : m.app X = m'.app X) : m.app d.dual = m'.app d.dual := by
  have h₁ : m.app (tensorObj X d.dual) ▷ K.map d.ev =
      m'.app (tensorObj X d.dual) ▷ K.map d.ev := by
    rw [← cancel_epi (θ.naturality d.ev).hom, ← m.naturality, ← m'.naturality, app_unit_eq m m']
  have h₂ : ∀ n : SymmetricMonoidalModification θ θ',
      tensorHom₂ (n.app X) (n.app d.dual) ▷ (K.tensorComparison X d.dual).hom =
        (θ.tensorCell X d.dual).hom ≫
          (H.tensorComparison X d.dual).hom ◁ n.app (tensorObj X d.dual) ≫
            (θ'.tensorCell X d.dual).inv := fun n => by
    rw [reassoc_of% (n.tensorCell_compatible X d.dual), Iso.hom_inv_id, Category.comp_id]
  have h₃ : tensorHom₂ (m.app X) (m.app d.dual) ▷ K.imageEv d.ev =
      tensorHom₂ (m'.app X) (m'.app d.dual) ▷ K.imageEv d.ev := by
    simp only [whiskerRight_comp, h₂, comp_whiskerRight, whisker_assoc, h₁]
  have := m'.isIso_app d
  have hθ := θ'.isInternalEquivalence_app d.toDualData
  have := SerreData.isEquivalence_liftFunctor (H.imageSerreData d) (K.imageSerreData d) hθ
  refine (SerreData.liftFunctor (H.imageSerreData d) (K.imageSerreData d) (θ'.app X)).map_injective
    (show tensorHom₂ (𝟙 (θ'.app X)) (m.app d.dual) ▷ K.imageEv d.ev =
      tensorHom₂ (𝟙 (θ'.app X)) (m'.app d.dual) ▷ K.imageEv d.ev from ?_)
  have : IsIso (tensorHom₂ (m'.app X) (𝟙 (θ.app d.dual))) :=
    (tensorIso (asIso (m'.app X)) (Iso.refl _)).isIso_hom
  rw [← cancel_epi (tensorHom₂ (m'.app X) (𝟙 (θ.app d.dual)) ▷ K.imageEv d.ev),
    ← comp_whiskerRight, ← comp_whiskerRight, ← tensorHom₂_comp, ← tensorHom₂_comp,
    Category.comp_id, Category.id_comp, Category.id_comp]
  rw [h] at h₃
  exact h₃

variable (θ θ')

/-- An invertible 2-cell between the components at an object has a partner at the dual such that
every compatible family extending the two is natural at the evaluation and at its right adjoint. -/
theorem exists_iso_dual {X : B} (d : SerreData X) (α : θ.app X ≅ θ'.app X) :
    ∃ β : θ.app d.dual ≅ θ'.app d.dual, ∀ m : ∀ a, θ.app a ⟶ θ'.app a,
      IsStructureCompatible θ θ' m → m X = α.hom → m d.dual = β.hom →
        IsNaturalAt θ θ' m d.ev ∧ IsNaturalAt θ θ' m d.evRight := by
  obtain ⟨β, h⟩ := SerreData.EvalLift.exists_iso_of_iso α
    (θ'.isInternalEquivalence_app d.toDualData) (θ.imageLift d) (θ'.imageLift d)
  refine ⟨β, fun m hm hX hD => ?_⟩
  have hev : BicatSquare.IsNatural (θ.imageLift d).evSquare (θ'.imageLift d).evSquare
      (tensorHom₂ (m X) (m d.dual)) (𝟙 (𝟙 unit)) := by
    rw [h, hX, hD]
    exact BicatSquare.isNatural_changeSides _ _ _
  have hevR : BicatSquare.IsNatural (θ.imageLift d).evRightSquare (θ'.imageLift d).evRightSquare
      (𝟙 (𝟙 unit)) (tensorHom₂ (m X) (m d.dual)) := by
    rw [(θ.imageLift d).evRightSquare_eq_changeSides α β h, hX, hD]
    exact BicatSquare.isNatural_changeSides _ _ _
  refine ⟨?_, ?_⟩
  · have h₁ := BicatSquare.IsNatural.of_paste_left (H.tensorComparison X d.dual).counit
      (hm.tensor X d.dual) hev
    have hc : ∀ η : SymmetricMonoidalTransformation H K, BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.paste (η.square d.ev) η.unitSquare.mate) η.unitSquare)
        (η.square d.ev) _ _ := fun η =>
      (BicatSquare.isCompatible_paste_assoc (η.square d.ev) η.unitSquare.mate η.unitSquare).trans
        (((BicatSquare.isCompatible_mate_paste η.unitSquare).pasteLeft (η.square d.ev)).trans
          (BicatSquare.isCompatible_paste_id _))
    exact BicatSquare.IsNatural.congr (hc θ) (hc θ') (h₁.paste hm.unit)
  · have hc : ∀ η : SymmetricMonoidalTransformation H K, BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.paste (BicatSquare.paste η.unitSquare (η.square d.evRight))
          (η.tensorCell X d.dual).mate) (η.tensorCell X d.dual))
        (BicatSquare.paste η.unitSquare (η.square d.evRight)) _ _ := fun η =>
      (BicatSquare.isCompatible_paste_assoc
          (BicatSquare.paste η.unitSquare (η.square d.evRight))
          (η.tensorCell X d.dual).mate (η.tensorCell X d.dual)).trans
        (((BicatSquare.isCompatible_mate_paste (η.tensorCell X d.dual)).pasteLeft _).trans
          (BicatSquare.isCompatible_paste_id _))
    exact BicatSquare.IsNatural.of_paste_left H.unitComparison.counit hm.unit
      (BicatSquare.IsNatural.congr (hc θ) (hc θ') (hevR.paste (hm.tensor X d.dual)))

end Canon.SymmetricMonoidalModification
