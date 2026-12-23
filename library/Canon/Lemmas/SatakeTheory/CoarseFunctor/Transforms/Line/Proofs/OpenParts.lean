import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunctionUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush
import Canon.Lemmas.SatakeTheory.Existence.Gluing.LocalObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals

/-!
# Maps to crystals that vanish on a closed part

Maps to a crystal that vanishes on a closed part are the maps over the complement.

## Main results

* `SatakeTheory.Transforms.exists_rightAdjoint_pull`: extension from an affine open part.
* `SatakeTheory.Transforms.Crystals.bijective_map_pull_of_isZero`: maps over the complement.
* `SatakeTheory.Transforms.Crystals.isIso_of_isClosedImmersion`: direct images from the closed part.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack SSet InfinityCat
open DerivedGeometry.Prestack (dgPointsMap isDiscreteLeftFibration_functorDeRham
  isPullback_dgPointsMap isPullback_dgPointsMap_of_points isStableCategory_qcoh
  leftFibrations_dgPointsMap quasicategory_dgPoints sheafPullback)
open AlgebraicGeometry (Spec Scheme IsOpenImmersion IsClosedImmersion IsSeparated
  LocallyOfFiniteType QuasiCompact IsAffineHom IsAffine IsAffineOpen algSpec)
open LanglandsTheory (pointElements)
open LanglandsSpectral (elementsFibre)
open ReducedPoints (reducedAlgebras)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {Y U : Over (Spec (.of k))} (j : U ⟶ Y) [IsOpenImmersion j.left]

/-- The part of a point in an open subscheme with affine inclusion is an initial étale lift. -/
theorem exists_isInitial_elementsFibre [IsAffineHom j.left] (a : CommAlgCat.{u} k)
    (ξ : ((Scheme.schemePoints (.of k)).obj Y).obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι
        ((Scheme.schemePoints (.of k)).map j)) (pointElements ξ)).Elements,
      Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale := by
  let S := (algSpec (.of k)).obj (.op ((CommAlgCat.nilradicalReduction k).obj a))
  let x : S ⟶ Y := ξ
  have : IsSeparated S.hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec _))
  have := AlgebraicGeometry.isAffine_of_isAffineHom (pullback.snd j.left x.left)
  let V : S.left.Opens := (pullback.snd j.left x.left).opensRange
  have hV : IsAffineOpen V := AlgebraicGeometry.isAffineOpen_opensRange _
  obtain ⟨E, f, hf, hfV, huniv⟩ := LanglandsTheory.CrystalPoint.exists_etale_openLift hV a (𝟙 S)
  have key {C : CommAlgCat.{u} k} (φ : (CommAlgCat.nilradicalReduction k).obj a ⟶ C) :
      ((Scheme.schemePoints (.of k)).obj S).map φ (𝟙 S) ∈ (Scheme.pointsIn S V).obj C ↔
        ∃ y, ((Scheme.schemePoints (.of k)).map j).app C y =
          ((Scheme.schemePoints (.of k)).obj Y).map φ ξ := by
    have h₁ := Set.ext_iff.1 (range_ofFunctorMap_obj j)
      ⟨C, ((Scheme.schemePoints (.of k)).obj Y).map φ ξ⟩
    have h₂ : (V : Set S.left) = x.left ⁻¹' Set.range j.left :=
      IsOpenImmersion.range_pullbackSnd j.left x.left
    refine (Scheme.map_mem_pointsIn_iff (X := S) (𝟙 S) φ).trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨⟨C', y⟩, e⟩ := h₁.2 (by
        rintro _ ⟨q, rfl⟩
        exact (h₂.subset (h ⟨q, rfl⟩) :))
      obtain rfl : C' = C := congrArg Sigma.fst e
      exact ⟨y, eq_of_heq (Sigma.mk.inj e).2⟩
    · rintro ⟨y, hy⟩ _ ⟨q, rfl⟩
      exact h₂.superset (h₁.1 ⟨⟨C, y⟩, congrArg (Sigma.mk C) hy⟩ ⟨q, rfl⟩)
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι
    ((Scheme.schemePoints (.of k)).map j)) (pointElements ξ)
  obtain ⟨y, hy⟩ := (key _).1 hfV
  let p := Functor.elementsMk F (Under.mk f) ⟨y, hy⟩
  refine ⟨p, ⟨@IsInitial.ofUnique _ _ _ fun q => ?_⟩, hf⟩
  obtain ⟨Z, w, hw⟩ := q
  have hZ := huniv Z.hom ((key _).2 ⟨w, hw⟩)
  let m : Under.mk f ⟶ Z := Under.homMk hZ.choose hZ.choose_spec.1
  have : Mono j := Over.mono_of_mono_left _
  exact {
    default := CategoryOfElements.homMk _ _ m (Subtype.ext ((cancel_mono j).1
      ((F.map m ⟨y, hy⟩).2.trans hw.symm)))
    uniq := fun n => CategoryOfElements.ext _ _ _
      (Under.UnderMorphism.ext (hZ.choose_spec.2 _ (Under.w n.1))) }

variable [CharZero k] {j} {W WU WZ : ClassicalPrestack k}
  {f : W.toBasedCategory ⥤ᵇ (schemePoints Y).toBasedCategory}
  {jW : WU.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {fU : WU.toBasedCategory ⥤ᵇ (schemePoints U).toBasedCategory}

/-- The part of a prestack over an open subscheme with affine inclusion is affine. -/
theorem isAffineMorphism_dgPointsMap_deRhamMap [IsAffineHom j.left]
    (hU : IsCartesian jW fU f (schemeMap j)) :
    SSet.leftFibrations (dgPointsMap (deRhamMap jW)) ∧
      IsAffineMorphism (dgPointsMap (deRhamMap jW)) ∧ Mono (dgPointsMap (deRhamMap jW)) := by
  have haff : IsAffineMorphism (dgPointsMap (deRhamMap (schemeMap j))) :=
    LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham _ (isEquivalence_toAnimated k)
      (exists_isInitial_elementsFibre j)
  have w := hU.deRhamMap_comp
  have sq := isPullback_points_deRhamMap hU w
  have hj := leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_ofFunctorMap
    ((Scheme.schemePoints (.of k)).map j))
  have hf := leftFibrations_dgPointsMap (deRhamMap f)
    ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
      (Prestack.Hom.points_proj (deRhamMap f)) W.deRham.property)
  have := quasicategory_dgPoints W.deRham
  have := quasicategory_dgPoints (schemePoints Y).deRham
  have : Mono j := Over.mono_of_mono_left _
  have hm : Mono (Prestack.Hom.points (deRhamMap (schemeMap j))) :=
    mono_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map j)
  exact ⟨leftFibrations_dgPointsMap _ (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) sq.flip hj),
    haff.of_isPullback (isPullback_dgPointsMap_of_points sq w).flip hf,
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
      (isPullback_dgPointsMap _) (MorphismProperty.of_isPullback
        (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq.flip hm)⟩

open Crystals

/-- **Extension from an affine open part**: pullback to it has a fully faithful right adjoint. -/
theorem exists_rightAdjoint_pull [IsAffineHom j.left] (hU : IsCartesian jW fU f (schemeMap j)) :
    ∃ (R : Crystals WU ⥤ Crystals W) (_ : pull jW ⊣ R), R.Full ∧ R.Faithful := by
  obtain ⟨hj, haff, hm⟩ := isAffineMorphism_dgPointsMap_deRhamMap hU
  obtain ⟨G, adj, hinv, -⟩ := Prestack.exists_affinePushforward _ hj haff
    (isStableCategory_qcoh W.deRham).quasicategory (isStableCategory_qcoh WU.deRham).quasicategory
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1 (hinv hm)
  let e := (ofStable W).asEquivalence
  let e' := (ofStable WU).asEquivalence
  let adj' := (e.symm.toAdjunction.comp adj.homotopyCategoryAdjunction).comp e'.toAdjunction
  let i : (e.symm.functor ⋙ sheafPullback (deRhamMap jW)) ⋙ e'.functor ≅ pull jW :=
    Functor.isoWhiskerLeft e.symm.functor (pullIso jW).symm ≪≫
      Functor.isoWhiskerRight e.counitIso (pull jW)
  have hR := e'.fullyFaithfulInverse.comp (ff.comp e.symm.fullyFaithfulInverse)
  exact ⟨_, adj'.ofNatIsoLeft i, hR.full, hR.faithful⟩

namespace Crystals

/-- A crystal pulls back to zero exactly when it is zero over the points of the image. -/
theorem isZero_pull_iff {q : WU.toBasedCategory ⥤ᵇ W.toBasedCategory} {N : Crystals W} :
    IsZero ((pull q).obj N) ↔ OneLabel.ZeroOver (Set.range q.obj) ((toStable W).obj N) := by
  let i : (pull q).obj N ≅ (ofStable WU).obj ((OneLabel.crystalPullback q).obj
      ((toStable W).obj N)) :=
    (pull q).mapIso ((ofStable W).asEquivalence.counitIso.app N).symm ≪≫ (pullIso q).app _
  refine ⟨fun h => OneLabel.zeroOver_of_isZero_crystalPullback
    (IsZero.of_full_of_faithful_of_isZero (ofStable WU) _ (h.of_iso i.symm)), fun hN =>
      ((ofStable WU).map_isZero ?_).of_iso i⟩
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun z n =>
    (OneLabel.homologyVanishes_crystalPullback_iff q _ z n).2 (hN _ ?_ n)
  rw [LanglandsTheory.classicalPointAt_dgPointsMap]
  exact ⟨_, rfl⟩

variable {Z : Over (Spec (.of k))} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] (j) (i : Z ⟶ Y) [IsClosedImmersion i.left]
  (h : Set.range i.left = (Set.range j.left)ᶜ) {iW : WZ.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {fZ : WZ.toBasedCategory ⥤ᵇ (schemePoints Z).toBasedCategory}
  (hU : IsCartesian jW fU f (schemeMap j)) (hZ : IsCartesian iW fZ f (schemeMap i))

include h hU hZ

omit [CharZero k] in
/-- The part over a closed subscheme is cut out. -/
theorem isLocusCover_of_isClosedImmersion : IsLocusCover iW (Set.range jW.obj) where
  exists_coversLocus := ⟨_, (LanglandsTheory.Kashiwara.cutOut_pointsLandingIn f
    j.left.isOpenEmbedding.isOpen_range).congr (fun b hb => h ▸ (hZ.mem_range_iff b hb).symm)
      fun b hb => (hU.mem_range_iff b hb).symm, coversLocus_range iW⟩
  bijective_map :=
    have : Mono i := Over.mono_of_mono_left _
    hZ.bijective_map (LanglandsTheory.bijective_map_ofFunctorMap _ fun _ _ _ => (cancel_mono i).1)

/-- **Direct images from a closed part**: the unit is invertible, and they vanish over the
complement. -/
theorem isIso_of_isClosedImmersion {M : Crystals WZ} {D : Crystals W} {d : M ⟶ (pull iW).obj D}
    (hd : (pull iW).IsUniversalArrowTo d) : IsIso d ∧ IsZero ((pull jW).obj D) := by
  obtain ⟨N, e, hN, he⟩ :=
    exists_iso_of_isLocusCover (isLocusCover_of_isClosedImmersion j i h hU hZ) M
  obtain ⟨t, rfl⟩ := he.exists_iso hd
  exact ⟨inferInstance, (isZero_pull_iff.2 hN).of_iso ((pull jW).mapIso t.symm)⟩

/-- **Maps to a crystal that vanishes on a closed part** are the maps over the complement. -/
theorem bijective_map_pull_of_isZero [IsAffineHom j.left] {N : Crystals W}
    (hN : IsZero ((pull iW).obj N)) (M : Crystals W) :
    Function.Bijective ((pull jW).map : (M ⟶ N) → _) := by
  have hc := isLocusCover_of_isClosedImmersion j i h hU hZ
  obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_pull hU
  have : (pull iW).IsRightAdjoint := Functor.IsUniversalArrowTo.isRightAdjoint fun K =>
    have ⟨L, e, _, he⟩ := exists_iso_of_isLocusCover hc K
    ⟨L, e.hom, he⟩
  let adj' := Adjunction.ofIsRightAdjoint (pull iW)
  have := isIso_unit_app_of_isZero (i := pull iW) adj (isZero_obj_right adj adj' fun X =>
    (isIso_of_isClosedImmersion j i h hU hZ (adj'.isUniversalArrowTo_unit X)).2)
      (fun K h₁ h₂ => (IsZero.iff_id_eq_zero _).2 ((bijective_pull_map
        (hc.bijective_crystalPullback_map (isZero_pull_iff.1 h₂)) K).1 (h₁.eq_of_tgt _ _))) hN
  exact adj.bijective_map_of_isIso_unit_app M N

end Crystals

end SatakeTheory.Transforms

end
