import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleSpaces
import Canon.Lemmas.MainEquivalence.Families.Proofs.ColoursOnTuples
import Canon.Lemmas.MainEquivalence.Families.Proofs.LabelledSheaves
import Canon.Lemmas.MainEquivalence.Families.Proofs.LevelFamilies
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralReading

/-!
# Readings of colours on bundles with points

Sheaves on local Hecke spaces over colours with `n + 1` labels are restricted to the trivial
modifications and pulled back to the bundles with a root and `n + 1` points of the curve.  The
readings of a family of sheaves on automorphic spaces select the readings of their colours.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readBundleColours`: the readings of colours.
* `SatakeTheory.MainEquivalence.localTuples`: sheaves on tuples of points, on local Hecke spaces.
* `SatakeTheory.MainEquivalence.familyColours`: the colours of a family are read as those of crystals.
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory SSet InfinityCat
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsTheory SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre LanglandsSpectral LanglandsTheory.Sections InfinityCat.Operators
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraPart)

noncomputable section

namespace SatakeTheory.MainEquivalence

open BaseSlots

private theorem lift_eq_id {D S 𝒳 : Type*} [Category* D] [Category* S] [Category* 𝒳] {κ : D ⥤ S}
    {P : 𝒳 ⥤ S} {F : 𝒳 ⥤ 𝒳} (h : F = 𝟭 _)
    (hF : ∀ {x y : BaseChange κ P} (f : x ⟶ y), P.IsHomLift (κ.map f.base) (F.map f.total)) :
    BaseChange.lift κ P (BaseChange.toBase κ P) (BaseChange.toTotal κ P ⋙ F) hF = 𝟭 _ := by
  subst h
  rfl

private theorem comp_comp_of_eq_id {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ C} (h : F ⋙ G = 𝟭 C) (K : C ⥤ E) : F ⋙ G ⋙ K = K :=
  congrArg (· ⋙ K) h

theorem mapObjects_comp_eq_id {D S : Type w} [Category.{0} D] [Category.{0} S] {E E' : SSet.{w}}
    {p : E ⟶ nerve S} {p' : E' ⟶ nerve S} (κ : D ⥤ S) {g : E ⟶ E'} (hg : g ≫ p' = p) {g' : E' ⟶ E}
    (hg' : g' ≫ p = p') (h : g ≫ g' = 𝟙 _) : mapObjects κ hg ⋙ mapObjects κ hg' = 𝟭 _ :=
  lift_eq_id ((mapHo_comp _ _).symm.trans ((congrArg mapHo h).trans (FreeSections.mapHo_id _)))
    fun f => ((mapObjects κ hg ⋙ mapObjects κ hg').map f).isHomLift

private theorem comp_of_comp_eq {C₁ C₂ C₃ C₄ C₅ C₆ C₇ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* C₄] [Category* C₅] [Category* C₆] [Category* C₇] {B : C₁ ⥤ C₂}
    {M : C₂ ⥤ C₃} {K : C₃ ⥤ C₄} {K' : C₁ ⥤ C₅} {M' : C₅ ⥤ C₄} (h : B ⋙ M ⋙ K = K' ⋙ M')
    {N : C₄ ⥤ C₆} {N' : C₅ ⥤ C₆} (h' : N' = M' ⋙ N) (P : C₆ ⥤ C₇) :
    (K' ⋙ N') ⋙ P = B ⋙ M ⋙ (K ⋙ N) ⋙ P := by
  subst h'
  exact congrArg (· ⋙ N ⋙ P) h.symm

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable (k H X) in
/-- **Sheaves on tuples of points**, on the local Hecke spaces. -/
def localTuples : tupleFamily X ⟶ localHeckeSheaves k H X :=
  sheafFamily.pullback (automorphicPoints.toTuples k H X)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X)))

variable (k H X) in
theorem localTuples_proj : localTuples k H X ≫ sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
      tupleFamily.proj X :=
  sheafFamily.pullback_proj _ _ _

variable [IsAlgClosed k] {L : StackLine (bunStack X (hopfGroup k H))}
  [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)

section Colours

variable (n : ℕ) [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The reading of colours** on bundles with points. -/
def readBundleColours : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) ⥤
    ((truncation 2).obj (valueTuples hm (rootedTuples L (n + 1)).deRham).total).HomotopyCategory :=
  mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙ crystalRead X n hm ⋙
    (pullPointTuples hm (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n))).functor

variable {n} in
/-- Readings of colours keep the positions. -/
theorem readBundleColours_comp : readBundleColours (L := L) hH n hm ⋙
    homotopyIndex (valueTuples hm (rootedTuples L (n + 1)).deRham).proj =
      BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd := by
  refine (congrArg (fun G => mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙
    crystalRead X n hm ⋙ G) (pullPointTuples hm _).over_eq).trans ?_
  exact congrArg (mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙ ·)
    (crystalRead_comp hm)

variable {n} in
/-- Isomorphic colours have universal readings. -/
theorem isUniversalArrow_readBundleColours {x y : BaseChange (CommonLabels.forget.{u + 1}
      (Fin (n + 1))) (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))} {γ : x ⟶ y} (h : IsIso γ.total) :
    IsUniversalArrow (homotopyIndex (valueTuples hm (rootedTuples L (n + 1)).deRham).proj)
      ((readBundleColours hH n hm).map γ) := by
  let γ' := (mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH)).map γ
  have h' : IsIso γ'.total := inferInstanceAs (IsIso ((mapHo _).map γ.total))
  refine (pullPointTuples hm _).preservesUniversal _ ?_
  refine isUniversalArrow_of_isStronglyCocartesian
    (isStronglyCocartesian_crystalReading hm (f := γ') ?_)
  have : (indexFunctor (tupleFamily.proj X)).IsHomLift γ'.base.1 γ'.total := γ'.isHomLift
  exact .of_isIso _ _ _

variable {n} {m : ℕ} in
/-- Readings of colours are natural in the labels. -/
theorem relabelObjects_readBundleColours (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects φ ⋙ readBundleColours (L := L) hH n hm = readBundleColours hH m hm ⋙
      (pullPointTuples hm ((prodSpaces X (squareRootGerbe L)).relabel φ)).functor := by
  refine (congrArg (fun G => mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙
    G ⋙ (pullPointTuples hm _).functor) (relabelObjects_crystalReading X hm φ)).trans ?_
  exact congrArg (fun G => mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙
    crystalRead X m hm ⋙ G) (pullPointTuples_comp hm
      ((prodSpaces X (squareRootGerbe L)).relabel_tuple φ).symm)

/-- The colour of a crystal is read as its pullback. -/
theorem mapObjects_readBundleColours (h : automorphicPoints.toTuples k H X ≫
      operationTuples.toOperation X = automorphicPoints.toOperation k H X)
    (h' : automorphicPoints.toTuples k H X ≫ operationTuples.toAlgebras X =
      automorphicPoints.toAlgebras k H X) :
    mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) (sheafFamily.pullback_proj
        (automorphicPoints.toTuples k H X) h h') ⋙ readBundleColours (L := L) hH n hm =
      crystalRead X n hm ⋙ (pullPointTuples hm (Tori.tuplePart (squareRootGerbe L)
        (Labels.{u} n))).functor :=
  comp_comp_of_eq_id (mapObjects_comp_eq_id _ _ _ (pullback_atTrivialModifications X hH h h')) _

end Colours

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {Q : SSet.{u + 1}}
  {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {F : Q ⟶ globalHeckeSheaves χ hχ} (hF : F ≫ globalProjection χ hχ = q) (n : ℕ)

/-- Readings of sheaves on automorphic spaces at both levels. -/
def readBundleLevels : BaseChange (CategoryTheory.Prod.snd (Fin 2) _ ⋙ BaseSlots.forget.{u} (Fin n))
      (indexFunctor q) ⥤ ((truncation 2).obj (constantFamily (Prestack.dgPoints.algebra
        (rootedTuples L n).deRham) (moduleFamilyProj k))).HomotopyCategory :=
  readLevels (p := moduleFamilyProj k) (BaseSlots.positions (Fin n))
    (chainPoints_operation (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ n))
      (chainPoints_algebra (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ n)) hq hF

variable {n} in
/-- Readings at both levels are natural in the labels. -/
theorem moveBase_readBundleLevels {m : ℕ} (φ : Fin m → Fin n) :
    moveBase (indexFunctor q) (κ := CategoryTheory.Prod.snd (Fin 2) _ ⋙
        BaseSlots.forget.{u} (Fin n)) ((𝟭 (Fin 2)).prod (BaseSlots.relabel φ)) rfl ⋙
          readBundleLevels hH hq hF n =
      readBundleLevels hH hq hF m ⋙ mapHo (constantFamily.pullback _ (moduleFamilyProj k)
        (relabelPoints L φ) (relabelPoints_algebra L φ)) :=
  moveBase_readLevels (BaseSlots.positions (Fin n)) _ _ hq hF (BaseSlots.relabel φ)
    (BaseSlots.positions (Fin m))
    (chainPoints_operation (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ m))
    (chainPoints_algebra (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ m))
    (BaseSlots.relabel_levels φ) (fun _ => HEq.rfl) (relabelPoints L φ)
      (relabelPoints_algebra L φ) (BaseSlots.relabel_points hH χ hχ φ)

/-- At the first level all positions are read. -/
theorem levelBase_zero_readBundleLevels :
    levelBase (BaseSlots.forget.{u} (Fin n)) (indexFunctor q) 0 ⋙ readBundleLevels hH hq hF n =
      readBundles hH hq hF n :=
  levelBase_zero_readLevels (p := moduleFamilyProj k) (BaseSlots.positions (Fin n))
    (chainPoints_operation (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ n))
    (chainPoints_algebra (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ n)) hq hF

variable (hc : KeepsLifts (indexFunctor q) (indexFunctor (sheafFamily.proj
  (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    algebraPart (mapHo (F ≫ globalHeckeSheaves.keepColours χ hχ)))

/-- The colours of objects, restricted to trivial modifications. -/
theorem baseColours_comp : baseColours hc (n + 1) ⋙
      mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH) ⋙
        baseChangeHo _ (isCoCartesianFibration_tupleFamily X) =
    baseChangeHo _ hq ⋙ mapHo (ontoSections hF _ ≫ coloursOnTuples hH χ hχ n) := by
  have ht := isCoCartesianFibration_tupleFamily X
  have h₁ : (ontoSections hF (BaseSlots.forget.{u} (Fin (n + 1))) ≫ coloursOnTuples hH χ hχ n) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (colours.{u} (Fin (n + 1))) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst_assoc _ _ _ _))
  have h₂ : (ontoSections hF (BaseSlots.forget.{u} (Fin (n + 1))) ≫ coloursOnTuples hH χ hχ n) ≫
      pullback.snd _ _ = pullback.snd _ _ ≫ (F ≫ globalHeckeSheaves.keepColours χ hχ) ≫
        atTrivialModifications X hH :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))))
  refine comp_baseChangeHo (F := baseColours hc (n + 1) ⋙
    mapObjects (CommonLabels.forget _) (atTrivialModifications_proj X hH)) _ ht ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hq ⋙ ·) ((mapHo_comp_indexFunctor _ _).trans
      ((congrArg indexFunctor h₁).trans (indexFunctor_comp_nerveMap _ _)))).symm
    exact congrArg (· ⋙ colours.{u} (Fin (n + 1))) (baseChangeHo_comp_index _ hq).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hq ⋙ ·) ((mapHo_comp _ _).symm.trans
      ((congrArg mapHo h₂).trans ((mapHo_comp _ _).trans
        (congrArg (_ ⋙ ·) (mapHo_comp _ _)))))).symm
    exact congrArg (· ⋙ mapHo (F ≫ globalHeckeSheaves.keepColours χ hχ) ⋙
      mapHo (atTrivialModifications X hH)) (baseChangeHo_comp_mapHo _ hq).symm

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The colours are read at the second level. -/
theorem levelBase_one_readBundleLevels :
    levelBase (BaseSlots.forget.{u} (Fin (n + 1))) (indexFunctor q) 1 ⋙
      readBundleLevels hH hq hF (n + 1) = baseColours hc (n + 1) ⋙ readBundleColours hH n hm := by
  refine (moveBase_ontoSections hq hF
    (κ := CategoryTheory.Prod.snd (Fin 2) _ ⋙ BaseSlots.forget.{u} (Fin (n + 1)))
      (F := Prod.sectR 1 _) (R := bundleLevels hH χ hχ (n + 1))
        (R' := coloursOnTuples hH χ hχ n ≫ readCrystals X n)
          ((atLevel_one_bundleLevels hH χ hχ n).trans (Category.assoc _ _ _).symm)).trans ?_
  exact comp_of_comp_eq (baseColours_comp hH hq hF n hc) ((congrArg mapHo
    (Category.assoc _ _ _).symm).trans (mapHo_comp _ _)) (mapHo (constantFamily.pullback _ _ _ _))

/-- **The colours of sheaves on automorphic spaces are read on bundles with points.** -/
def familyColours {ℳ : ℕ → Type*} [∀ n, Category* (ℳ n)]
    {I : ∀ n, ℳ n ⥤ sheafColours ((prodSpaces X (squareRootGerbe L)).space n)}
    (T : BundleRead (prodSpaces X (squareRootGerbe L)) (indexFunctor q)
      (fun n => homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj) I)
    (hr : ∀ n, T.read n = readBundles hH hq hF n)
    (hp : ∀ {m n : ℕ} (φ : Fin m → Fin n), T.pull φ =
      pullPointTuples hm ((prodSpaces X (squareRootGerbe L)).relabel φ))
    (hs : ∀ n, T.sheaf n = homotopyMap (C := Prestack.qcohMonoidal hm (rootedTuples L n).deRham)
      (D := valueTuples hm (rootedTuples L n).deRham) (isSymMonFunctor_toPointwise hm _)) :
    ColourRead T (localTuples_proj k H X) hm hc :=
  .ofLevels _ _ (fun n => readBundleColours hH n hm) (fun _ => readBundleColours_comp hH hm)
    (fun h => isUniversalArrow_readBundleColours hH hm h)
    (fun φ => (relabelObjects_readBundleColours hH hm φ).trans
      (congrArg (fun V => _ ⋙ V.functor) (hp φ).symm))
    (fun n => pullPointTuples hm (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
    (fun n => by
      rw [hs]
      exact congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples hm _))
    (fun n => mapObjects_readBundleColours hH n hm _ _)
    (fun n => readBundleLevels hH hq hF n)
    (fun _ => readLevels_comp _ _ _ _ _)
    (fun x => isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_nextLevel _ _ _ _ _
      (Prestack.leftFibrations_dgPointsAlgebra _) hm.1
        (hasPartitionExtensions_moduleFamilyProj k) x))
    (fun φ => (moveBase_readBundleLevels hH hq hF φ).trans
      (congrArg (fun V => _ ⋙ V.functor) (hp φ).symm))
    (fun n => (levelBase_zero_readBundleLevels hH hq hF n).trans (hr n).symm)
    (fun n => levelBase_one_readBundleLevels hH hq hF n hc hm)

end SatakeTheory.MainEquivalence
