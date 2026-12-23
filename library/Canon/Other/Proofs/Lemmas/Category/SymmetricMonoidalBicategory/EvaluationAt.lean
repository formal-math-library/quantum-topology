import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Evaluation
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Adjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.HomomorphismDual

/-!
# Evaluation at a trivialised fully dualizable object

The images of a dual, its adjunction and the comparison of Serre automorphisms under the two ends
of a transformation make compatible pairs, so the component of the transformation respects the
transported trivialisations. As components of modifications are invertible, evaluation is a
pseudofunctor into Calabi–Yau objects.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

namespace BicatSquare

variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Squares whose composites with changes of the horizontal sides agree are compatible along
those changes. -/
theorem isCompatible_of_comp_eq {a b a' b' : C} {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u' v' f g}
    {p : BicatSquare u u' (𝟙 a) (𝟙 b)} {q : BicatSquare v v' (𝟙 a') (𝟙 b')}
    (h : BicatSquare.comp p t = changeSides (Bicategory.rightUnitor f ≪≫
      (Bicategory.leftUnitor f).symm) (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm)
      (BicatSquare.comp s q)) :
    IsCompatible s t (isoOfIdSides p) (isoOfIdSides q) := by
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ q.inv ⊗≫ 𝟙 a ◁ t.hom ⊗≫ (p.hom ≫ p.inv) ▷ g ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ q.inv ⊗≫ (BicatSquare.comp p t).hom ⊗≫ p.inv ▷ g ⊗≫ 𝟙 _ := by
      dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (q.inv ≫ q.hom) ⊗≫ (s.hom ▷ 𝟙 b' ⊗≫ p.inv ▷ g) ⊗≫ 𝟙 _ := by
      rw [h]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ s.hom ⊗≫ p.inv ▷ g ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end BicatSquare

namespace SerreData

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

/-- Lifts of isomorphic equivalences are joined by a 2-cell between the maps of duals compatible
with the evaluation squares. -/
theorem EvalLift.exists_iso_of_iso {X Y : C} {d : SerreData X} {d' : SerreData Y}
    {f f₁ : X ⟶ Y} (η : f ≅ f₁) (hf : IsInternalEquivalence f₁) (l : EvalLift f d d')
    (l₁ : EvalLift f₁ d d') :
    ∃ θ : l.dualMap ≅ l₁.dualMap,
      l₁.evSquare = BicatSquare.changeSides (tensorIso η θ) (Iso.refl _) l.evSquare := by
  have := isEquivalence_liftFunctor d d' hf
  let i : (liftFunctor d d' f₁).obj l.dualMap ≅ (liftFunctor d d' f₁).obj l₁.dualMap :=
    whiskerRightIso (tensorIso η.symm (Iso.refl _)) _ ≪≫ l.evSquare ≪≫ l₁.evSquare.symm
  refine ⟨(liftFunctor d d' f₁).preimageIso i, ?_⟩
  refine BicatSquare.eq_changeSides ?_
  have h := (liftFunctor d d' f₁).map_preimage i.hom
  change tensorHom₂ (𝟙 f₁) _ ▷ d'.ev = _ at h
  change tensorHom₂ η.hom ((liftFunctor d d' f₁).preimageIso i).hom ▷ d'.ev ≫ _ = _
  rw [show tensorHom₂ η.hom ((liftFunctor d d' f₁).preimageIso i).hom =
      tensorHom₂ η.hom (𝟙 _) ≫ tensorHom₂ (𝟙 f₁) ((liftFunctor d d' f₁).preimage i.hom) by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp, Functor.preimageIso_hom],
    comp_whiskerRight, h]
  simp only [i, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Bicategory.whiskerLeft_id]
  change tensorHom₂ _ _ ▷ _ ≫ tensorHom₂ _ _ ▷ _ ≫ _ = _
  rw [← comp_whiskerRight_assoc, ← HomFunctor.tensorHom₂_comp, Iso.symm_hom, Iso.hom_inv_id,
    Iso.refl_hom, Category.comp_id, HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp]

/-- Lifts of isomorphic equivalences have Serre squares corresponding under the isomorphism. -/
theorem serrePasting_of_iso {X Y : C} {d : SerreData X} {d' : SerreData Y} {f f₁ : X ⟶ Y}
    (η : f ≅ f₁) (hf : IsInternalEquivalence f₁) (l : EvalLift f d d') (l₁ : EvalLift f₁ d d') :
    serrePasting l₁ = BicatSquare.changeSides η η (serrePasting l) := by
  obtain ⟨θ, h⟩ := EvalLift.exists_iso_of_iso η hf l l₁
  exact BicatSquare.serreSquare_natural η θ h

end SerreData

namespace ArrowPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  (F : SymmetricMonoidalHomomorphismData B (ArrowPair C)) [IsCompatibleData F]
  [IsCompatiblePair F.unitComparison.counit.hom] {x : B} (d : SerreData x)

/-- The unit of the image adjunction is a compatible pair. -/
theorem isCompatiblePair_adj_unit
    [∀ a b, IsCompatiblePair (F.tensorComparison a b).unit.hom]
    [IsCompatiblePair (F.map₂ d.adj.unit)] :
    IsCompatiblePair (F.imageSerreData d).adj.unit := by
  dsimp only [SymmetricMonoidalHomomorphismData.imageSerreData, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, Pseudofunctor.mapAdjunction, bicategoricalComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

set_option maxHeartbeats 2000000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxHeartbeats 400000 in
-- The pasting is long.
set_option synthInstance.maxSize 4000 in
/-- The comparison of Serre automorphisms is a compatible pair if the images of the units of the
associator and right unitor used in it are. -/
theorem isCompatiblePair_imageSerreIso
    [∀ a b, IsCompatiblePair (F.tensorComparison a b).counit.hom]
    [hα : IsCompatiblePair
      (F.map₂ (SymmetricMonoidalBicategoryData.associator x x d.dual).unit.inv)]
    [hρ : IsCompatiblePair (F.map₂ (SymmetricMonoidalBicategoryData.rightUnitor x).unit.inv)] :
    IsCompatiblePair (F.imageSerreIso d).hom := by
  have : IsCompatiblePair
      (F.map₂Iso (SymmetricMonoidalBicategoryData.associator x x d.dual).unit.symm).hom := hα
  have : IsCompatiblePair
      (F.map₂Iso (SymmetricMonoidalBicategoryData.rightUnitor x).unit.symm).hom := hρ
  dsimp only [SymmetricMonoidalHomomorphismData.imageSerreIso,
    SymmetricMonoidalHomomorphismData.imageSerreData, serreAutomorphism]
  infer_instance

end ArrowPair

namespace SymmetricMonoidalHomomorphism

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C} {x : B} (d : SerreData x)

/-- Serre squares of lifts to the chosen data and to the image data of two homomorphisms correspond
under the changes of data. -/
theorem isCompatible_serreSquare_changeLift (hX : IsFullyDualizableObject (H.obj x))
    (hY : IsFullyDualizableObject (K.obj x)) {f : H.obj x ⟶ K.obj x}
    (hf : IsInternalEquivalence f) (l : SerreData.EvalLift f hX.serreData hY.serreData)
    (L : SerreData.EvalLift f (H.imageSerreData d) (K.imageSerreData d)) :
    BicatSquare.IsCompatible (serreSquare l).symm (serreSquare L).symm
      (BicatSquare.isoOfIdSides (serreSquare (H.changeLift d hX)).symm)
      (BicatSquare.isoOfIdSides (serreSquare (K.changeLift d hY)).symm) := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := hf
  have h := SerreData.serrePasting_of_iso
    (Bicategory.rightUnitor f ≪≫ (Bicategory.leftUnitor f).symm)
    ⟨g, ⟨u ≪≫ whiskerRightIso (Bicategory.leftUnitor _).symm _⟩,
      ⟨whiskerLeftIso _ (Bicategory.leftUnitor _) ≪≫ c⟩⟩
    (l.comp (K.changeLift d hY)) ((H.changeLift d hX).comp L)
  rw [← serreSquare_symm, ← serreSquare_symm,
    BicatSquare.serreSquare_comp, BicatSquare.serreSquare_comp] at h
  exact BicatSquare.isCompatible_of_comp_eq h

end SymmetricMonoidalHomomorphism

namespace SymmetricMonoidalTransformation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation H K) {x : B}
  (d : SerreData x)

/-- The components of a transformation at an object and at its dual, as a lift to the images. -/
def imageLift :
    SerreData.EvalLift (θ.app x) (H.imageSerreData d) (K.imageSerreData d) where
  dualMap := θ.app d.dual
  evSquare := ArrowPair.Hom.square (θ.pairData.imageSerreData d).ev
  evRightSquare := ArrowPair.Hom.square (θ.pairData.imageSerreData d).evRight
  isMate := BicatSquare.inv_eq_mateEquiv (H.imageSerreData d).adj (K.imageSerreData d).adj _ _
    (ArrowPair.isCompatiblePair_adj_unit θ.pairData d).commutes

/-- The component at a fully dualizable object respects the transported trivialisations. -/
theorem isCompatible_app (hX : IsFullyDualizableObject (H.obj x))
    (hY : IsFullyDualizableObject (K.obj x)) (t : serreAutomorphism d ≅ 𝟙 x) :
    CalabiYauObject.IsCompatible ⟨H.obj x, hX, H.trivialisationImage hX t⟩
      ⟨K.obj x, hY, K.trivialisationImage hY t⟩ (θ.app x) := by
  have he := θ.isInternalEquivalence_app d.toDualData
  obtain ⟨l⟩ := SerreData.exists_lift hX.serreData hY.serreData he
  refine ⟨l, ?_⟩
  have := ArrowPair.isCompatiblePair_imageSerreIso θ.pairData d
  have h₁ := SymmetricMonoidalHomomorphism.isCompatible_serreSquare_changeLift d hX hY he l
    (θ.imageLift d)
  have h₂ : BicatSquare.IsCompatible (serreSquare (θ.imageLift d)).symm (BicatSquare.id (θ.app x))
      (H.imageSerreIso d ≪≫ H.map₂Iso t ≪≫ H.mapId x)
      (K.imageSerreIso d ≪≫ K.map₂Iso t ≪≫ K.mapId x) :=
    (ArrowPair.IsCompatiblePair.comp (θ.pairData.imageSerreIso d).hom
      (θ.pairData.map₂ t.hom ≫ (θ.pairData.mapId x).hom)
      (hθ := ArrowPair.IsCompatiblePair.comp _ _ (hη := θ.map₂_pair _)
        (hθ := ArrowPair.IsCompatibleData.mapId x))).commutes
  simpa only [SymmetricMonoidalHomomorphism.trivialisationImage,
    SymmetricMonoidalHomomorphism.serreComparison, Iso.trans_assoc] using h₁.trans h₂

end SymmetricMonoidalTransformation

namespace IsEvaluationAt

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C] {x : B} {d : SerreData x}
  (h : IsFullyDualizableObject x) (t : serreAutomorphism d ≅ 𝟙 x)

/-- Evaluation at a fully dualizable object with a trivialised Serre automorphism. -/
noncomputable def evaluation :
    SymmetricMonoidalHomomorphism B C ⥤ᵖ CalabiYauObject C where
  obj Z := ⟨Z.obj x, h.map Z.toSymmetricMonoidalHomomorphismData, Z.trivialisationImage _ t⟩
  map θ := ⟨θ.app x, θ.isInternalEquivalence_app d.toDualData, θ.isCompatible_app d _ _ t⟩
  map₂ m := haveI := m.isIso_app d; asIso (m.app x)
  map₂_id _ := Iso.ext rfl
  map₂_comp _ _ := Iso.ext rfl
  mapId _ := CalabiYauObject.Hom.mkIso (Iso.refl _)
  mapComp _ _ := CalabiYauObject.Hom.mkIso (Iso.refl _)
  map₂_whisker_left θ _ _ m := Iso.ext (by
    change θ.app x ◁ m.app x = 𝟙 _ ≫ θ.app x ◁ m.app x ≫ 𝟙 _
    simp)
  map₂_whisker_right m θ := Iso.ext (by
    change m.app x ▷ θ.app x = 𝟙 _ ≫ m.app x ▷ θ.app x ≫ 𝟙 _
    simp)
  map₂_associator θ θ' θ'' := Iso.ext (by
    change (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ''.app x ≫
      (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom ≫ θ.app x ◁ 𝟙 _ ≫ 𝟙 _
    simp)
  map₂_left_unitor θ := Iso.ext (by
    change (λ_ (θ.app x)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ.app x ≫ (λ_ (θ.app x)).hom
    simp)
  map₂_right_unitor θ := Iso.ext (by
    change (ρ_ (θ.app x)).hom = 𝟙 _ ≫ θ.app x ◁ 𝟙 _ ≫ (ρ_ (θ.app x)).hom
    simp)

/-- Evaluation is an evaluation in the sense of `IsEvaluationAt`. -/
theorem isEvaluationAt_evaluation : IsEvaluationAt t (evaluation C h t) where
  obj_eq _ := ⟨_, rfl⟩
  map_eq _ := HEq.rfl
  map₂_eq _ := HEq.rfl
  mapId_eq _ := HEq.rfl
  mapComp_eq _ _ := HEq.rfl

end IsEvaluationAt

end Canon
