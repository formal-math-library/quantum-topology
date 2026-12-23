import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels

/-!
# Kernels and parameters

A crystal on a correspondence `a : E ⟶ T`, `b : E ⟶ T'` of prestacks in groupoids gives, for each
prestack `Z` of parameters, a functor from crystals on `T × Z` to crystals on `T' × Z`.  A crystal
`W` on `T` gives a pairing, the functor from crystals on `T × Z` to crystals on `Z` with kernel `W`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_timesMap`: direct images and parameters.
* `SatakeTheory.MainEquivalence.HasKernel.comp_timesMap`: the kernel of a composite.
* `SatakeTheory.MainEquivalence.HasKernel.pairing`: a kernel moves from one side of a pairing to the
  other.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (pointsMap deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E T : ClassicalPrestack k}

/-- Pullback along the identity keeps each object. -/
theorem colourPullback_id_obj {X : Prestack k} (A : sheafColours X) :
    (colourPullback (𝟙 X)).obj A = A :=
  Subtype.ext (congrArg (fun f : _ ⟶ _ =>
    (SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map f)).obj A.1)
      (Prestack.pullback_id X))

/-- Products with a prestack are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_timesMap {a : E.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (ha : IsUniversallyLeftAdjointable (deRhamMap a)) (ha' : SSet.leftFibrations (pointsMap a))
    (Z : ClassicalPrestack k) : IsUniversallyLeftAdjointable (deRhamMap (timesMap a Z)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact ha.of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap a ha')
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_timesMap a Z)
      (deRhamMap_timesMap a Z).symm)

/-- **Universal arrows stay universal with parameters.** -/
theorem exists_isUniversalArrowTo_timesMap {a : E.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (ha : IsUniversallyLeftAdjointable (deRhamMap a)) (ha' : SSet.leftFibrations (pointsMap a))
    (Z : ClassicalPrestack k) {M : sheafColours E.deRham} {N : sheafColours T.deRham}
    {κ : M ⟶ (colourPullback (deRhamMap a)).obj N}
    (hκ : (colourPullback (deRhamMap a)).IsUniversalArrowTo κ) :
    ∃ κ' : (colourPullback (deRhamMap (prodFst E Z))).obj M ⟶
        (colourPullback (deRhamMap (timesMap a Z))).obj
          ((colourPullback (deRhamMap (prodFst T Z))).obj N),
      (colourPullback (deRhamMap (timesMap a Z))).IsUniversalArrowTo κ' := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w := (deRhamMap_timesMap a Z).symm
  obtain ⟨j, -, hj⟩ := exists_colourPullback_square w
  exact ⟨_, isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    (ha.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (ClassicalPrestack.leftFibrations_points_deRhamMap a ha')
      (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_timesMap a Z) w) w hζ) hκ hj⟩

/-- **Kernels compose with parameters** as they do without. -/
theorem HasKernel.comp_timesMap {E₁ E₂ E₃ P T₁ T₂ T₃ : ClassicalPrestack k}
    {a₁ : E₁.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {b₁ : E₁.toBasedCategory ⥤ᵇ T₂.toBasedCategory}
    {a₂ : E₂.toBasedCategory ⥤ᵇ T₂.toBasedCategory} {b₂ : E₂.toBasedCategory ⥤ᵇ T₃.toBasedCategory}
    {a₃ : E₃.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {b₃ : E₃.toBasedCategory ⥤ᵇ T₃.toBasedCategory}
    {p₁ : P.toBasedCategory ⥤ᵇ E₁.toBasedCategory} {p₂ : P.toBasedCategory ⥤ᵇ E₂.toBasedCategory}
    {m : P.toBasedCategory ⥤ᵇ E₃.toBasedCategory} {S₁ : sheafColours E₁.deRham}
    {S₂ : sheafColours E₂.deRham} {S₃ : sheafColours E₃.deRham}
    (hb : IsUniversallyLeftAdjointable (deRhamMap b₁)) (hb' : SSet.leftFibrations (pointsMap b₁))
    (sq : IsPullback (pointsMap p₁) (pointsMap p₂) (pointsMap b₁) (pointsMap a₂))
    (w₁ : p₁.comp a₁ = m.comp a₃) (w₂ : p₁.comp b₁ = p₂.comp a₂) (w₃ : p₂.comp b₂ = m.comp b₃)
    (hm : IsUniversallyLeftAdjointable (deRhamMap m)) (hm' : SSet.leftFibrations (pointsMap m))
    {κ : (colourPullback (deRhamMap p₁)).obj S₁ ⊗ (colourPullback (deRhamMap p₂)).obj S₂ ⟶
      (colourPullback (deRhamMap m)).obj S₃}
    (hκ : (colourPullback (deRhamMap m)).IsUniversalArrowTo κ) (Z : ClassicalPrestack k)
    {Φ : sheafColours (T₁.prod Z).deRham ⥤ sheafColours (T₂.prod Z).deRham}
    {Ψ : sheafColours (T₂.prod Z).deRham ⥤ sheafColours (T₃.prod Z).deRham}
    (hΦ : HasKernel (deRhamMap (timesMap a₁ Z)) (deRhamMap (timesMap b₁ Z))
      ((colourPullback (deRhamMap (prodFst E₁ Z))).obj S₁) Φ)
    (hΨ : HasKernel (deRhamMap (timesMap a₂ Z)) (deRhamMap (timesMap b₂ Z))
      ((colourPullback (deRhamMap (prodFst E₂ Z))).obj S₂) Ψ) :
    HasKernel (deRhamMap (timesMap a₃ Z)) (deRhamMap (timesMap b₃ Z))
      ((colourPullback (deRhamMap (prodFst E₃ Z))).obj S₃) (Φ ⋙ Ψ) := by
  obtain ⟨κ', hκ'⟩ := exists_isUniversalArrowTo_timesMap hm hm' Z hκ
  obtain ⟨i, -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap p₁ Z)
  obtain ⟨j, -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap p₂ Z)
  let e : (colourPullback (deRhamMap (timesMap p₁ Z))).obj
          ((colourPullback (deRhamMap (prodFst E₁ Z))).obj S₁) ⊗
        (colourPullback (deRhamMap (timesMap p₂ Z))).obj
          ((colourPullback (deRhamMap (prodFst E₂ Z))).obj S₂) ≅
      (colourPullback (deRhamMap (prodFst P Z))).obj
        ((colourPullback (deRhamMap p₁)).obj S₁ ⊗ (colourPullback (deRhamMap p₂)).obj S₂) :=
    (i.app S₁ ⊗ᵢ j.app S₂) ≪≫
      Functor.Monoidal.μIso (colourPullback (deRhamMap (prodFst P Z))) _ _
  have w {A B C C' : ClassicalPrestack k} {f : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
      {g : B.toBasedCategory ⥤ᵇ C.toBasedCategory} {f' : A.toBasedCategory ⥤ᵇ C'.toBasedCategory}
      {g' : C'.toBasedCategory ⥤ᵇ C.toBasedCategory} (h : f.comp g = f'.comp g') :
      deRhamMap (timesMap f Z) ≫ deRhamMap (timesMap g Z) =
        deRhamMap (timesMap f' Z) ≫ deRhamMap (timesMap g' Z) := by
    rw [deRhamMap_timesMap_comp, deRhamMap_timesMap_comp, h]
  exact HasKernel.comp (p₁ := deRhamMap (timesMap p₁ Z)) (p₂ := deRhamMap (timesMap p₂ Z))
    (m := deRhamMap (timesMap m Z)) (κ := e.hom ≫ κ') hΦ hΨ
    (isUniversallyLeftAdjointable_timesMap hb hb' Z)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_timesMap hb' Z))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_timesMap_square sq Z) (w w₂)) (w w₁)
    (w w₃) (isUniversallyLeftAdjointable_timesMap hm hm' Z)
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 hκ')

/-- **A kernel moves from one side of a pairing to the other.**  Let `Φ` be the functor of crystals
on `T × Z` with kernel `S`.  If `W'` is the direct image of `S ⊗ W`, then pairing `Φ G` with `W` is
pairing `G` with `W'`. -/
theorem HasKernel.pairing {a b : E.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (ha : IsUniversallyLeftAdjointable (deRhamMap a)) (ha' : SSet.leftFibrations (pointsMap a))
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) (hb' : SSet.leftFibrations (pointsMap b))
    (Z : ClassicalPrestack k) {S : sheafColours E.deRham} {W W' : sheafColours T.deRham}
    {κ : S ⊗ (colourPullback (deRhamMap b)).obj W ⟶ (colourPullback (deRhamMap a)).obj W'}
    (hκ : (colourPullback (deRhamMap a)).IsUniversalArrowTo κ)
    {Φ : sheafColours (T.prod Z).deRham ⥤ sheafColours (T.prod Z).deRham}
    {Ψ : sheafColours (T.prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΦ : HasKernel (deRhamMap (timesMap a Z)) (deRhamMap (timesMap b Z))
      ((colourPullback (deRhamMap (prodFst E Z))).obj S) Φ)
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd T Z))
      ((colourPullback (deRhamMap (prodFst T Z))).obj W) Ψ) :
    HasKernel (𝟙 _) (deRhamMap (prodSnd T Z))
      ((colourPullback (deRhamMap (prodFst T Z))).obj W') (Φ ⋙ Ψ) := by
  obtain ⟨κ', hκ'⟩ := exists_isUniversalArrowTo_timesMap ha ha' Z hκ
  obtain ⟨j, -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap b Z)
  let e : (colourPullback (𝟙 _)).obj ((colourPullback (deRhamMap (prodFst E Z))).obj S) ⊗
        (colourPullback (deRhamMap (timesMap b Z))).obj
          ((colourPullback (deRhamMap (prodFst T Z))).obj W) ≅
      (colourPullback (deRhamMap (prodFst E Z))).obj (S ⊗ (colourPullback (deRhamMap b)).obj W) :=
    (eqToIso (colourPullback_id_obj _) ⊗ᵢ j.app W) ≪≫ Functor.Monoidal.μIso _ _ _
  have (X : Prestack k) : IsIso (𝟙 X : X ⟶ X).hom.left := inferInstanceAs (IsIso (𝟙 X.obj.left))
  exact HasKernel.comp (p₁ := 𝟙 _) (p₂ := deRhamMap (timesMap b Z)) (m := deRhamMap (timesMap a Z))
    (κ := e.hom ≫ κ') hΦ hΨ (isUniversallyLeftAdjointable_timesMap hb hb' Z)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_timesMap hb' Z))
    (IsPullback.of_horiz_isIso ⟨rfl⟩) ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((deRhamMap_timesMap_snd b Z).trans (deRhamMap_timesMap_snd a Z).symm)
    (isUniversallyLeftAdjointable_timesMap ha ha' Z)
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 hκ')

end SatakeTheory.MainEquivalence

end
