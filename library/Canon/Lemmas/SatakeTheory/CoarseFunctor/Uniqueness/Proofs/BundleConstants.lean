import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ExteriorModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CrystalValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.FamilyConstants
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValueFunctors
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.RelabelledColimits

/-!
# Constants of half-twisted crystals

In the family over the sources of a Satake map, the pullback of a module without labels to new
labels is a half-twisted crystal on the bundles with a tuple of points.  It is the value of each
shift of the unit, as a crystal on the tuples, at a module without labels, and the arrows to it from
values at this shift are given by arrows of modules.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_shift_halfTwisted`: shifts of half-twisted crystals.
* `SatakeTheory.CoarseFunctor.carries_bundleModules`: modules with new labels.
* `SatakeTheory.CoarseFunctor.exists_constants_halfTwisted`: the constants.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.Tori InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

section Shifts

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {X : ClassicalPrestack k} {L : StackLine X}

attribute [local instance] preadditiveColours hasShiftColours commShiftRightColours
  commShiftPullback

/-- **Half-twisted crystals have shifts.** -/
theorem exists_shift_halfTwisted
    (B : ((truncation 2).obj (halfTwisted L : SSet.{u + 1})).HomotopyCategory) (n : ℤ) :
    ∃ B' : ((truncation 2).obj (halfTwisted L : SSet.{u + 1})).HomotopyCategory,
      Nonempty ((hoToColours hq _).obj ((mapHo (halfTwisted L).ι).obj B') ≅
        ((hoToColours hq _).obj ((mapHo (halfTwisted L).ι).obj B))⟦n⟧) := by
  obtain ⟨B, rfl⟩ : ∃ B' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj B' = B :=
    HomotopyCategory.mk_surjective B
  let f := ClassicalPrestack.deRhamMap (squareRootGerbeProj L)
  let F := pullbackColourMap hq f
  let U : ((truncation 2).obj (QCoh X.deRham : SSet.{u + 1})).HomotopyCategory ⥤
    ColoursQCoh hq X.deRham := hoToColours hq X.deRham
  have : U.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq X.deRham)
  obtain ⟨E, hE⟩ : ∃ E : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌, hoObj E = U.objPreimage ((𝟙_ _)⟦n⟧) :=
    HomotopyCategory.mk_surjective (U.objPreimage ((𝟙_ _)⟦n⟧))
  let e : U.obj (hoObj E) ≅ (𝟙_ _)⟦n⟧ := U.mapIso (eqToIso hE) ≪≫ U.objObjPreimageIso _
  -- tensor with the pullback of a shift of the structure sheaf
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (sheafClass B.1 * pullbackClass f (sheafClass E))
  refine ⟨hoObj ⟨M, Tori.mem_halfTwisted_of_sheafClass_eq_mul B.2 _ hM⟩, ?_⟩
  rw [pullbackClass_sheafClass, mul_comm] at hM
  obtain ⟨m⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (hM.trans (Skeleton.toSkeleton_tensorObj _ _).symm)
  exact ⟨m ≪≫ whiskerRightIso ((Tori.hoToColoursSquare hq f).app (hoObj E) ≪≫ F.mapIso e ≪≫
    (F.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso F).symm) _ ≪≫
    ((MonoidalCategory.tensorRight _).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (λ_ _)⟩

end Shifts

section Modules

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) {m : ℕ}

include hS hL hA hi

/-- **New labels on half-twisted crystals**: a module without labels is carried to its pullback to
bundles with a tuple of points. -/
theorem carries_bundleModules
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject (m + 1)))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι) :
    Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
      (y := PlainOperator.moduleObject (m + 1))
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
        (Fin.elim0 : Fin 0 → Fin (m + 1))) i (halfTwistedFst L _ ≫ M) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hQ.1
  have sq := IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)
  obtain ⟨e, he, hie⟩ := exists_moduleIso hG hi
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} (m + 1)))
    (v := nerveEquiv.symm (moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  let f : moduleObject.{u + 1} 0 ⟶ moduleObject (m + 1) :=
    relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
      (Fin.elim0 : Fin 0 → Fin (m + 1))
  refine Carries.of_isPullback_of_heq sq hQ (x := PlainOperator.moduleObject 0)
    (y := PlainOperator.moduleObject (m + 1)) (x' := moduleObject 0) (y' := moduleObject (m + 1))
    (g := f) rfl rfl HEq.rfl (v' := i ≫ e.hom)
    (w' := halfTwistedFst L _ ≫ M ≫ e'.hom) (by rw [Category.assoc, he]) ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, he']
  · obtain ⟨b, hb⟩ := exists_carries hQ f (i ≫ e.hom)
    refine hb.of_target (areNaturallyEquivalent_of_comp_isIso
      (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ?_)
    have h := hb.map (q := globalAutomorphicFamily.proj χ hχ) rfl
      (isCoCartesianEdge_fst_satakeFamily hS hG hL hA)
    have hM' : M ≫ e'.hom ≫ forgetSource hχ S _ = crystalsToFibre hG (m + 1) :=
      (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans (congrArg (M ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (e'.hom ≫ ·) (forgetSource_ι _)).trans
          ((reassoc_of% he') _))))).trans hM)
    exact (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).trans (congrArg
      (halfTwistedFst L _ ≫ ·) ((Category.assoc _ _ _).trans hM'))).symm).mp (h.unique hA
        ((congrArg (Carries _ f · _) (hie.symm.trans (Category.assoc _ _ _).symm)).mp
          (carries_halfTwistedFst hG hA f)))

/-- The pullback of a module without labels to new labels is the pullback of a half-twisted crystal
to bundles with a tuple of points. -/
theorem exists_bundleModule_iso (hiE : InfinityCat.IsEquivalence i)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι)
    {y : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
    {x' : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
    (hx' : Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
      (y := PlainOperator.moduleObject (m + 1))
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
        (Fin.elim0 : Fin 0 → Fin (m + 1))) y x')
    {x : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι) :
    ∃ B : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, Nonempty
      (hoObj (M.app _ ((halfTwistedFst L _).app _ B)) ≅ hoObj x) := by
  have hQ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
  have := hQ.1
  have := (hQ.of_isPullback (.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  obtain ⟨-, _, G, -, hGi⟩ := hiE
  have hy := ((carries_bundleModules hS hG hL hA hi (M := M ≫ e.hom) (by
    rw [Category.assoc, reassoc_of% he, hM])).precomp (y ≫ G)).of_source (a' := y) (by
      rw [Category.assoc]
      exact (hGi.comp_left y).symm)
  have hx'' : x' = SSet.const x ≫ e.hom :=
    (cancel_mono (fibre _ _).ι).1 (hx.symm.trans
      ((congrArg (SSet.const x ≫ ·) he).symm.trans (Category.assoc _ _ _).symm))
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := ChainColimit.quasicategory_stdSimplex 0
  have := quasicategory_fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap relabel)) (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
  obtain ⟨j⟩ := (areNaturallyEquivalent_of_comp_isIso (f := e.hom) inferInstance
    (g := (y ≫ G) ≫ halfTwistedFst L _ ≫ M) (h := SSet.const x) (by
      rw [← hx'']
      simpa only [Category.assoc] using hy.unique hQ hx')).nonempty_iso_hoFunctor
  exact ⟨(y ≫ G).app _ (stdSimplex.obj₀Equiv.symm 0), ⟨j.app (HomotopyCategory.mk
    (stdSimplex.obj₀Equiv.symm 0)) ≪≫ eqToIso (congrArg hoObj (const_app_zero x _))⟩⟩

end Modules

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The pullback `x` of a module without labels has constants**: it is the value of each shift of
the unit at a module without labels, and the arrows from values at this shift are given by arrows of
modules. -/
theorem exists_constants_halfTwisted (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S) {m : ℕ}
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hiE : InfinityCat.IsEquivalence i)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    {V : newColours (representationFamily.proj X BG) ⊗ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶
        relabelled (plainProj (satakeFamily.proj hχ S))}
    (h : ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (fst _ _) (snd _ _ ≫ (fibre _ _).ι) V)
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {U : ColoursQCoh hq (tuplesDeRham X (Labels.{u} m)) ⥤
      ((truncation 2).obj (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})).HomotopyCategory}
    (hU : U ⋙ hoToColours hq _ ≅ 𝟭 _)
    {y : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
    {x' : Δ[0] ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
    (hx' : Carries (plainProj (satakeFamily.proj hχ S)) (x := PlainOperator.moduleObject 0)
      (y := PlainOperator.moduleObject (m + 1))
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
        (Fin.elim0 : Fin 0 → Fin (m + 1))) y x')
    {x : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι) (n : ℤ) :
    ∃ y, Nonempty ((U.prod (𝟭 _) ⋙ (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫
          J)).prod (𝟭 _) ⋙ hoValues V h.comp_eq _).obj ((pullbackColourMap hq (toPoint _)).obj
            ((𝟙_ (ColoursQCoh hq (point k)))⟦n⟧), y) ≅ HomotopyCategory.mk x) ∧
      HasConstants (pullbackColourMap hq (toPoint _))
        (U.prod (𝟭 _) ⋙ (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫
          J)).prod (𝟭 _) ⋙ hoValues V h.comp_eq _) (HomotopyCategory.mk (i.app _ A))
            ((𝟙_ _)⟦n⟧) y := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hunit := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hG' L χ hχ) hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hG' L χ hχ) hL hA)
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
  have := hQ.1
  have hQC (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨_, _⟩ : (mapHo (halfTwisted L).ι).Full ∧ (mapHo (halfTwisted L).ι).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : (mapHo (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι).Full ∧
      (mapHo (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨b, hb, -⟩ := exists_exteriorPairs hT
  -- half-twisted crystals on bundles with a tuple of points
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq
    (isIso_fibreMap_of_card_eq_zero (hχ := hχ) hS.1.choose (Y := moduleObject.{u + 1} (m + 1)) rfl)
    (isEquivalence_crystalsToFibre (hG' L χ hχ) (m + 1))
  obtain ⟨M, hM, hMD⟩ := exists_relabelled (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hD
  have hM' : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre (hG' L χ hχ) (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) hD')))
  have : (mapHo i).IsEquivalence := isEquivalence_hoFunctor_map hiE
  have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM
  obtain ⟨γ⟩ := nonempty_hoValues_iso (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS.1))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hG' L χ hχ) hL hA))
    (fun P => exists_value_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
      (PlainOperator.forgetColours.app P) (fun _ => rfl) Function.bijective_id _) h
    (C := underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J) (i := i) (b := b) (M := M)
    (actsWithValues_crystals hS.1 hS.2.1 hunit (hG' L χ hχ) hL hA hi hJ hM' hT (V := fst _ _)
      (N := snd _ _) (N' := b) hb)
  obtain ⟨B, ⟨β⟩⟩ := exists_bundleModule_iso hS.1 (hG' L χ hχ) hL hA hi hiE hM' hx' hx
  obtain ⟨B', ⟨e⟩⟩ := exists_shift_halfTwisted (hq := hq) (hoObj B) (-n)
  obtain ⟨s⟩ := nonempty_shiftedValue_iso hT hb hU γ (J := halfTwistedFst L _)
    (Subcomplex.lift_ι _ _) e
  obtain ⟨Ψ, _, ⟨ψ⟩⟩ := exists_isLeftAdjoint_halfTwisted (hm := hq) hG A
  refine ⟨(mapHo i).obj B', ⟨s ≪≫ β⟩, hasConstants_exteriorProducts hT hb hU γ (K := hoObj A)
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      _) (isIso_lift_bundlePart X (squareRootGerbe L) (Labels.{u} m)) (fun F => ?_) n _⟩
  have hE (Z : Prestack k) : (hoToColours hq Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hq Z)
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwisted L).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwisted L).ι).toFunctor.Faithful := ⟨‹_›, ‹_›⟩
  let I := (hoFunctor.map (halfTwisted L).ι).toFunctor ⋙ hoToColours hq (squareRootGerbe L).deRham
  exact ⟨_, _, bijective_map_comp_counit (Adjunction.ofIsLeftAdjoint Ψ) (I := I)
    (U := hoToColours hq (point k))
    (G := pullbackColourMap hq (toPoint _) ⋙ MonoidalCategory.tensorRight (I.obj (hoObj A))) ψ F⟩

end SatakeTheory.CoarseFunctor

end
