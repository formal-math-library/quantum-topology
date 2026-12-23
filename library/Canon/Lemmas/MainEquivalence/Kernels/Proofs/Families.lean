import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters

/-!
# Families of pairings

A crystal `K` on `T × B` is a family of crystals on `B`, with parameters in `T`.  For each prestack
`Z` it gives a functor from crystals on `B × Z` to crystals on `T × Z`, the pairing with all members
of the family.  If the direct image of `K` along `T × B ⟶ B` is `R`, then pairing with `R` is the
pairing with the members, followed by direct image along `T × Z ⟶ Z`.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso_family`: the pairing at parameters.
* `SatakeTheory.MainEquivalence.HasKernel.comp_family`: the pairing with the direct image.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (pointsMap deRhamMap prodLift)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {T B Y Z : ClassicalPrestack k}

variable (T B) in
/-- The first projection of a product is a left fibration on points. -/
theorem leftFibrations_prodFst : SSet.leftFibrations (pointsMap (prodFst T B)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (LanglandsTheory.isPullback_pointsMap_prod T B).flip B.leftFibrations_pointsProjection

/-- A point of `T × Z` and a point of `B` give a point of `T × B × Z`. -/
@[reducible] def familyMap (B : ClassicalPrestack k) (t : Y.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (z : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (B.prod Y).toBasedCategory ⥤ᵇ ((T.prod B).prod Z).toBasedCategory :=
  prodLift (prodLift ((prodSnd B Y).comp t) (prodFst B Y)) ((prodSnd B Y).comp z)

/-- **The fibres of the projection that forgets the middle factor.** -/
theorem isPullback_familyMap (t : Y.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (z : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    IsPullback (pointsMap (familyMap B t z)) (pointsMap (prodSnd B Y))
      (pointsMap (timesMap (prodFst T B) Z)) (pointsMap (prodLift t z)) := by
  have s := (isPullback_timesMap (prodFst T B) Z).paste_horiz
    (LanglandsTheory.isPullback_pointsMap_prod T B).flip
  have h := LanglandsTheory.isPullback_pointsMap_prod B Y
  rw [← ClassicalPrestack.pointsMap_pointsProjection t] at h
  exact IsPullback.of_right h rfl s

/-- The square of de Rham spaces of these fibres. -/
theorem deRhamMap_familyMap (t : Y.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (z : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    deRhamMap (familyMap B t z) ≫ deRhamMap (timesMap (prodFst T B) Z) =
      deRhamMap (prodSnd B Y) ≫ deRhamMap (prodLift t z) :=
  (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm

variable [CharZero k]

/-- Direct images along one projection of a product give those along the other. -/
theorem isUniversallyLeftAdjointable_prodFst
    (hB : IsUniversallyLeftAdjointable (deRhamMap (prodSnd B T))) :
    IsUniversallyLeftAdjointable (deRhamMap (prodFst T B)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let σ := prodLift (prodSnd T B) (prodFst T B)
  have s : IsPullback (pointsMap σ ≫ pointsMap (prodFst B T)) (pointsMap (prodFst T B))
      B.pointsProjection (pointsMap (BasedFunctor.id _) ≫ T.pointsProjection) := by
    rw [ClassicalPrestack.pointsMap_pointsProjection]
    exact (LanglandsTheory.isPullback_pointsMap_prod T B).flip
  exact hB.of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
    (leftFibrations_prodSnd B T)) (ClassicalPrestack.isPullback_points_deRhamMap
      (s.of_right rfl (LanglandsTheory.isPullback_pointsMap_prod B T))
      ((LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm))

variable (hB : ∀ Y : ClassicalPrestack k, IsUniversallyLeftAdjointable (deRhamMap (prodSnd B Y)))

include hB in
variable (T Z) in
/-- Pairings with families exist if pairings do. -/
theorem isUniversallyLeftAdjointable_timesMap_prodFst :
    IsUniversallyLeftAdjointable (deRhamMap (timesMap (prodFst T B) Z)) :=
  isUniversallyLeftAdjointable_timesMap (isUniversallyLeftAdjointable_prodFst (hB T))
    (leftFibrations_prodFst T B) Z

variable {K : sheafColours (T.prod B).deRham}
  {Φ : sheafColours (B.prod Z).deRham ⥤ sheafColours (T.prod Z).deRham}
  (hΦ : HasKernel (deRhamMap (timesMap (prodSnd T B) Z)) (deRhamMap (timesMap (prodFst T B) Z))
    ((colourPullback (deRhamMap (prodFst (T.prod B) Z))).obj K) Φ)

include hB hΦ

/-- **The pairing with a family at given parameters** is that with the members there. -/
theorem HasKernel.nonempty_iso_family
    (t : Y.toBasedCategory ⥤ᵇ T.toBasedCategory) (z : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {Ψ : sheafColours (B.prod Y).deRham ⥤ sheafColours Y.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd B Y)) ((colourPullback
      (deRhamMap (prodLift ((prodSnd B Y).comp t) (prodFst B Y)))).obj K) Ψ) :
    Nonempty (Φ ⋙ colourPullback (deRhamMap (prodLift t z)) ≅
      colourPullback (deRhamMap (prodLift (prodFst B Y) ((prodSnd B Y).comp z))) ⋙ Ψ) := by
  have e := (colourPullback_obj_eq ((LanglandsTheory.deRhamMap_comp_eq (familyMap B t z)
    (prodFst (T.prod B) Z)).trans (Category.id_comp _).symm) K).trans (colourPullback_id_obj _)
  exact hΦ.nonempty_iso_pullback hΨ (isUniversallyLeftAdjointable_timesMap_prodFst T Z hB)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_timesMap (leftFibrations_prodFst T B) Z))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_familyMap t z)
      (deRhamMap_familyMap t z))
    ((LanglandsTheory.deRhamMap_comp_eq _ _).trans (Category.id_comp _).symm) (eqToIso e)

/-- **The pairing with the direct image of a family** is the pairing with the family, followed by
direct image. -/
theorem HasKernel.comp_family
    (hT : IsUniversallyLeftAdjointable (deRhamMap (prodSnd T B))) {R : sheafColours B.deRham}
    {κ : K ⟶ (colourPullback (deRhamMap (prodSnd T B))).obj R}
    (hκ : (colourPullback (deRhamMap (prodSnd T B))).IsUniversalArrowTo κ)
    {Ψ : sheafColours (T.prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd T Z)) (𝟙_ _) Ψ) :
    HasKernel (𝟙 _) (deRhamMap (prodSnd B Z)) ((colourPullback (deRhamMap (prodFst B Z))).obj R)
      (Φ ⋙ Ψ) := by
  obtain ⟨κ', hκ'⟩ := exists_isUniversalArrowTo_timesMap hT (leftFibrations_prodSnd T B) Z hκ
  let e : (colourPullback (𝟙 _)).obj ((colourPullback (deRhamMap (prodFst (T.prod B) Z))).obj K) ⊗
        (colourPullback (deRhamMap (timesMap (prodFst T B) Z))).obj (𝟙_ _) ≅
      (colourPullback (deRhamMap (prodFst (T.prod B) Z))).obj K :=
    (eqToIso (colourPullback_id_obj _) ⊗ᵢ (Functor.Monoidal.εIso _).symm) ≪≫ ρ_ _
  have (X : Prestack k) : IsIso (𝟙 X : X ⟶ X).hom.left := inferInstanceAs (IsIso (𝟙 X.obj.left))
  exact HasKernel.comp (p₁ := 𝟙 _) (p₂ := deRhamMap (timesMap (prodFst T B) Z))
    (m := deRhamMap (timesMap (prodSnd T B) Z)) (κ := e.hom ≫ κ') hΦ hΨ
    (isUniversallyLeftAdjointable_timesMap_prodFst T Z hB)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_timesMap (leftFibrations_prodFst T B) Z)) (IsPullback.of_horiz_isIso ⟨rfl⟩)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((deRhamMap_timesMap_snd _ Z).trans (deRhamMap_timesMap_snd _ Z).symm)
    (isUniversallyLeftAdjointable_timesMap hT (leftFibrations_prodSnd T B) Z)
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 hκ')

end SatakeTheory.MainEquivalence

end
