import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresPush
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ExteriorUniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Universal arrows and maps with smooth fibres

Universal arrows of crystals restrict along maps with smooth fibres, because push-forward along such
maps is pointwise.  So for maps `c : O ⟶ T` and `a : T × Z ⟶ Q`, such that `T × Z ⟶ T × Q` has
smooth fibres, an arrow universal to pullback along `c` gives one universal to pullback along
`O × Z ⟶ T × Z`, tensored with the pullback along `a` of any crystal on `Q`.  Pullback along `c`
need not have a left adjoint.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_of_hasSmoothFibres`: restriction.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_tensor`: tensored arrows.
-/

universe u

open CategoryTheory MonoidalCategory Opposite InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (pointsMap deRhamMap prodLift HasSmoothFibres fiberProductSnd
  leftFibrations_points_deRhamMap isPullback_points_deRhamMap)
open SatakeTheory.CoarseFunctor
open LanglandsTheory (deRhamMap_comp_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

section Prestacks

variable [CharZero k] {W E V X Y : Prestack k} {i : W ⟶ E} {π : E ⟶ V} {g : Y ⟶ V} {a : X ⟶ W}
  {f : X ⟶ Y} {ψ : W ⟶ V} (hi : IsPointwiseEquivalence i) (hψ : i ≫ π = ψ)
  (hπ : SSet.leftFibrations (Hom.points π)) (hP : HasPointwisePushforward π)
  (hg : SSet.leftFibrations (Hom.points g))
  (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points ψ) (Hom.points g))

include hi hψ hπ hP hg sq in
/-- Universal arrows restrict along maps that are, up to an equivalence, left fibrations with
pointwise push-forward. -/
theorem isKeptUniversal_of_isPointwiseEquivalence (w : f ≫ g = a ≫ ψ) {M : qcohHo.obj (op Y)}
    {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback g).obj N}
    (hη : (sheafPullback g).IsUniversalArrowTo η) : IsKeptUniversal w η := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨S, p, q, sqS, sqS', w'⟩ : ∃ (S : Prestack k) (p : S ⟶ E) (q : S ⟶ Y),
      IsPullback (Hom.points p) (Hom.points q) (Hom.points π) (Hom.points g) ∧
      IsPullback (dgPointsMap p) (dgPointsMap q) (dgPointsMap π) (dgPointsMap g) ∧ q ≫ g = p ≫ π :=
    ⟨_, _, _, strictPullback.isPullback_points π g hg, strictPullback.isPullback_dgPointsMap π g hg,
      (strictPullback.condition π g hg).symm⟩
  obtain ⟨c, hp, hq⟩ : ∃ c : X ⟶ S, c ≫ p = a ≫ i ∧ c ≫ q = f := by
    have h : Hom.points (a ≫ i) ≫ Hom.points π = Hom.points f ≫ Hom.points g := by
      subst hψ
      exact sq.w
    refine ⟨ObjectProperty.homMk (Over.homMk (sqS.lift _ _ h) ?_),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sqS.lift_fst _ _ _)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sqS.lift_snd _ _ _))⟩
    change sqS.lift _ _ h ≫ S.proj = X.proj
    rw [← Hom.points_proj q, sqS.lift_snd_assoc, Hom.points_proj]
  have sqc : IsPullback (Hom.points c) (Hom.points a) (Hom.points p) (Hom.points i) := by
    refine IsPullback.of_right (h₁₂ := Hom.points q) (h₂₂ := Hom.points π) ?_
      (congrArg Hom.points hp) sqS.flip
    subst hq hψ
    exact sq.flip
  have : (sheafPullback c).IsEquivalence := hi.isEquivalence_qcohHo_map_of_isPullback
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqS.flip hg) sqc
  have : (sheafPullback i).IsEquivalence := hi.isEquivalence_qcohHo_map
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 Y) (ι := 𝟙 V) w' w
    ((Category.id_comp _).trans (Category.comp_id _).symm) hp (hq.trans (Category.comp_id _).symm)
    (hψ.trans (Category.comp_id _).symm) η).2 (isKeptUniversal_of_leftFibration hπ hP sqS' w' hη)
  rw [IsKeptUniversal] at key ⊢
  simp only [CategoryTheory.Functor.congr_hom (sheafPullback_id Y) η, Functor.map_comp,
    eqToHom_map, Functor.id_map, Category.assoc, eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

end Prestacks

/-- **Universal arrows restrict along maps with smooth fibres.** -/
theorem exists_isUniversalArrowTo_of_hasSmoothFibres [CharZero k] {W V X Y : ClassicalPrestack k}
    {θ : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (hθ : HasSmoothFibres θ)
    {g : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} (hg : SSet.leftFibrations (pointsMap g))
    {a : X.toBasedCategory ⥤ᵇ W.toBasedCategory} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (sq : IsPullback (pointsMap a) (pointsMap f) (pointsMap θ) (pointsMap g))
    (w : deRhamMap a ≫ deRhamMap θ = deRhamMap f ≫ deRhamMap g) {A : sheafColours Y.deRham}
    {R : sheafColours V.deRham} {η : A ⟶ (colourPullback (deRhamMap g)).obj R}
    (hη : (colourPullback (deRhamMap g)).IsUniversalArrowTo η) :
    ∃ η' : (colourPullback (deRhamMap f)).obj A ⟶
        (colourPullback (deRhamMap a)).obj ((colourPullback (deRhamMap θ)).obj R),
      (colourPullback (deRhamMap a)).IsUniversalArrowTo η' := by
  have := quasicategory_dgAlgebra k
  have hi : IsPointwiseEquivalence (deRhamMap (toImagePoints θ)) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => isEquivalence_fiber_toImagePoints θ R
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w.symm
  exact ⟨_, isUniversalArrowTo_colourPullback_push w.symm
    (fun η hη => isKeptUniversal_of_isPointwiseEquivalence hi (deRhamMap_comp_eq _ _)
      (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints θ))
      (hasPointwisePushforward_imagePoints hθ) (leftFibrations_points_deRhamMap _ hg)
      (isPullback_points_deRhamMap sq w) w.symm hη) hη he⟩

section Products

variable {O T Z Q : ClassicalPrestack k} {c : O.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {a : (T.prod Z).toBasedCategory ⥤ᵇ Q.toBasedCategory}

variable (c a) in
/-- The product of a map with `Z` is a base change of that with `Q`. -/
theorem isPullback_prodLift_timesMap : IsPullback (pointsMap (timesMap c Z))
    (pointsMap (prodLift (prodFst O Z) ((timesMap c Z).comp a)))
    (pointsMap (prodLift (prodFst T Z) a)) (pointsMap (timesMap c Q)) := by
  refine (IsPullback.of_right (h₁₂ := pointsMap (prodFst O Q)) (h₂₂ := pointsMap (prodFst T Q))
    ?_ ?_ (isPullback_timesMap c Q)).flip
  · exact isPullback_timesMap c Z
  · exact (LanglandsTheory.isPullback_pointsMap_prod T Q).hom_ext rfl rfl

variable [CharZero k]

/-- Exterior products of universal arrows, for prestacks in groupoids. -/
theorem exists_isUniversalArrowTo_exterior (hc : SSet.leftFibrations (pointsMap c))
    {M : sheafColours O.deRham} {W : sheafColours T.deRham}
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) (F : sheafColours Q.deRham) :
    ∃ ε : (colourPullback (deRhamMap (prodFst O Q))).obj M ⊗
          (colourPullback (deRhamMap (timesMap c Q))).obj
            ((colourPullback (deRhamMap (prodSnd T Q))).obj F) ⟶
        (colourPullback (deRhamMap (timesMap c Q))).obj
          ((colourPullback (deRhamMap (prodFst T Q))).obj W ⊗
            (colourPullback (deRhamMap (prodSnd T Q))).obj F),
      (colourPullback (deRhamMap (timesMap c Q))).IsUniversalArrowTo ε := by
  have hp := leftFibrations_points_deRhamMap _ hc
  have w := (deRhamMap_timesMap c Q).symm
  have := LanglandsTheory.isIso_deRhamProdComparison T Q
  have hi := isPointwiseEquivalence_of_isIso (LanglandsTheory.deRhamProdComparison T Q)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (prod.map_fst (deRhamMap c) (𝟙 Q.deRham)).symm
  have hu := isUniversalArrowTo_prodMap_tensor hp (fun A => ⟨_, he A⟩) hη F
  rw [he] at hu
  exact ⟨_, isUniversalArrowTo_tensor_of_product hp
    (isPullback_points_deRhamMap (isPullback_timesMap c Q) w) w hi hu⟩

variable (ha : HasSmoothFibres (prodLift (prodFst T Z) a))

include ha

/-- Tensored arrows, along left fibrations. -/
theorem exists_isUniversalArrowTo_tensor_of_leftFibrations (hc : SSet.leftFibrations (pointsMap c))
    {M : sheafColours O.deRham} {W : sheafColours T.deRham}
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) (F : sheafColours Q.deRham) :
    ∃ ε : (colourPullback (deRhamMap (prodFst O Z))).obj M ⊗
          (colourPullback (deRhamMap (timesMap c Z))).obj ((colourPullback (deRhamMap a)).obj F) ⟶
        (colourPullback (deRhamMap (timesMap c Z))).obj
          ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗
            (colourPullback (deRhamMap a)).obj F),
      (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ε := by
  obtain ⟨ε, hε⟩ := exists_isUniversalArrowTo_exterior hc hη F
  let f := prodLift (prodFst O Z) ((timesMap c Z).comp a)
  let θ := prodLift (prodFst T Z) a
  obtain ⟨ε', hε'⟩ := exists_isUniversalArrowTo_of_hasSmoothFibres ha (leftFibrations_timesMap hc Q)
    (isPullback_prodLift_timesMap c a)
    ((deRhamMap_comp_eq (timesMap c Z) θ).trans (deRhamMap_comp_eq f (timesMap c Q)).symm) hε
  have h₁ : (colourPullback (deRhamMap (prodFst O Z))).obj M =
      (colourPullback (deRhamMap f)).obj ((colourPullback (deRhamMap (prodFst O Q))).obj M) :=
    (colourPullback_obj_comp (deRhamMap_comp_eq f (prodFst O Q)) M).symm
  have h₂ : (colourPullback (deRhamMap (timesMap c Z))).obj ((colourPullback (deRhamMap a)).obj F) =
      (colourPullback (deRhamMap f)).obj ((colourPullback (deRhamMap (timesMap c Q))).obj
        ((colourPullback (deRhamMap (prodSnd T Q))).obj F)) := by
    rw [colourPullback_obj_comp (deRhamMap_timesMap_snd c Q) F,
      colourPullback_obj_comp (deRhamMap_comp_eq f (prodSnd O Q)) F]
    exact colourPullback_obj_comp (deRhamMap_comp_eq (timesMap c Z) a) F
  have h₃ : (colourPullback (deRhamMap θ)).obj ((colourPullback (deRhamMap (prodFst T Q))).obj W) =
      (colourPullback (deRhamMap (prodFst T Z))).obj W :=
    colourPullback_obj_comp (deRhamMap_comp_eq θ (prodFst T Q)) W
  have h₄ : (colourPullback (deRhamMap θ)).obj ((colourPullback (deRhamMap (prodSnd T Q))).obj F) =
      (colourPullback (deRhamMap a)).obj F :=
    colourPullback_obj_comp (deRhamMap_comp_eq θ (prodSnd T Q)) F
  rw [h₁, h₂, ← h₃, ← h₄]
  exact ⟨Functor.LaxMonoidal.μ (colourPullback (deRhamMap f)) _ _ ≫ ε' ≫
    (colourPullback _).map (Functor.OplaxMonoidal.δ (colourPullback (deRhamMap θ)) _ _),
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hε')⟩

/-- **Tensored arrows.** Let `η` be universal to pullback along `c`. Pull its ends back to `O × Z`
and to `T × Z`, and tensor them with the pullback along `a` of a crystal on `Q`. Then they are the
ends of an arrow universal to pullback along `O × Z ⟶ T × Z`. -/
theorem exists_isUniversalArrowTo_tensor {M : sheafColours O.deRham} {W : sheafColours T.deRham}
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) (F : sheafColours Q.deRham) :
    ∃ ε : (colourPullback (deRhamMap (prodFst O Z))).obj M ⊗
          (colourPullback (deRhamMap (timesMap c Z))).obj ((colourPullback (deRhamMap a)).obj F) ⟶
        (colourPullback (deRhamMap (timesMap c Z))).obj
          ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗
            (colourPullback (deRhamMap a)).obj F),
      (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ε := by
  obtain ⟨E, ι, π, hι, hπ, rfl⟩ : ∃ (E : ClassicalPrestack k)
      (ι : O.toBasedCategory ⥤ᵇ E.toBasedCategory) (π : E.toBasedCategory ⥤ᵇ T.toBasedCategory),
      IsPointwiseEquivalence (deRhamMap ι) ∧ SSet.leftFibrations (pointsMap π) ∧ ι.comp π = c :=
    ⟨_, toImagePoints c, fiberProductSnd c (BasedFunctor.id _),
      ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
        fun R _ => isEquivalence_fiber_toImagePoints c R, leftFibrations_pointsMap_imagePoints c,
      rfl⟩
  have := Tori.isEquivalence_colourPullback hι
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_baseChange hι
    (leftFibrations_points_deRhamMap _ (leftFibrations_prodFst E Z))
    (isPullback_points_deRhamMap (isPullback_timesMap ι Z) (deRhamMap_timesMap ι Z).symm))
  have e : colourPullback (deRhamMap π) ⋙ colourPullback (deRhamMap ι) =
      𝟭 _ ⋙ colourPullback (deRhamMap (ι.comp π)) :=
    (colourPullback_comp rfl).symm.trans (congrArg _ (deRhamMap_comp_eq ι π))
  have e' : colourPullback (deRhamMap (timesMap π Z)) ⋙ colourPullback (deRhamMap (timesMap ι Z)) =
      𝟭 _ ⋙ colourPullback (deRhamMap (timesMap (ι.comp π) Z)) :=
    (colourPullback_comp rfl).symm.trans (congrArg _ (deRhamMap_timesMap_comp ι π Z))
  let i := (colourPullback (deRhamMap ι)).objObjPreimageIso M
  obtain ⟨η', hη'⟩ := (colourPullback (deRhamMap ι)).map_surjective
    (i.hom ≫ η ≫ eqToHom (CategoryTheory.Functor.congr_obj e W).symm)
  have hu : (colourPullback (deRhamMap π)).IsUniversalArrowTo η' := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_congr_iff e η').1 ?_
    rw [hη', Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 hη
  obtain ⟨ε, hε⟩ := exists_isUniversalArrowTo_tensor_of_leftFibrations ha hπ hu F
  have key := (Functor.IsUniversalArrowTo.map_equivalence_congr_iff e' ε).2 hε
  have h₁ := colourPullback_obj_eq (deRhamMap_timesMap ι Z)
    ((colourPullback (deRhamMap ι)).objPreimage M)
  have h₂ := CategoryTheory.Functor.congr_obj e' ((colourPullback (deRhamMap a)).obj F)
  exact ⟨(((colourPullback (deRhamMap (prodFst O Z))).map i.inv ≫ eqToHom h₁.symm) ⊗ₘ
    eqToHom h₂.symm) ≫ Functor.LaxMonoidal.μ (colourPullback (deRhamMap (timesMap ι Z))) _ _ ≫
      (colourPullback _).map ε ≫ eqToHom (CategoryTheory.Functor.congr_obj e' _),
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 key)⟩

end Products

end SatakeTheory.MainEquivalence

end
