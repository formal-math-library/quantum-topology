import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover

/-!
# Pushforward to the spread prestack

Let `B` be the classifying stack of a connected reductive group.  Pushforwards to the tuples of
points of tensor products with dualisable sheaves detect zero sheaves on the spread prestack
`B_{X^J}`.  So these sheaves have compact generators, and pushforward from a prestack over `B_{X^J}`
to `B_{X^J}` preserves coproducts, if pushforward to the tuples of points does.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.hasCompactGenerators_tuplesDeRham`,
  `SatakeTheory.CoarseFunctor.hasCompactGenerators_spread`: compact generators.
* `SatakeTheory.CoarseFunctor.exists_dualisable_spread`: detection of zero sheaves.
* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.of_comp_spreadProj`: pushforward to `B_{X^J}`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory LanglandsStatement AlgebraicGeometry
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The monoidal homotopy category of sheaves is locally small if sheaves are presentable. -/
theorem locallySmallColours_of_isPresentable {T : Prestack k}
    [Quasicategory (QCoh T : SSet.{u + 1})]
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) :
    LocallySmall.{u} (ColoursQCoh hm T) := by
  have := quasicategory_underlyingSSet_qcohMonoidal hm T
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm T))) :=
    locallySmall_hoFunctor hT.2.1
  have : (hoToColours hm T).IsEquivalence := isEquivalence_underlyingToColours _
  exact locallySmall_of_faithful (hoToColours hm T).inv

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  isTriangulatedRightColours isTriangulatedColours commShiftPullback hasCoproductsColours
  isTriangulated_pullbackColourMap preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B)) {J : Type u} [Fintype J] [Nonempty J]

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] in
/-- Crystals on the tuples of points have compact generators. -/
theorem hasCompactGenerators_tuplesDeRham [Smooth X.hom] (J : Type u) [Fintype J] [Nonempty J] :
    HasCompactGenerators.{u} (ColoursQCoh hm (tuplesDeRham X J)) := by
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X J
  obtain ⟨L', z, hz, hzdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
  let Q := pullbackColourMap hm q
  have : Q.IsRightAdjoint := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let adj := Adjunction.ofIsRightAdjoint Q
  refine ⟨locallySmallColours_of_isPresentable hm hT, L', fun i => Q.leftAdjoint.obj (z i),
    fun i => factorsFiniteSums_obj adj ?_, fun M hM => isZero_of_conservative (A := PUnit.{u + 1})
      (fun _ => adj) (fun M hM => hq.isZero hm (hM PUnit.unit)) (fun _ => hzdet) fun _ => hM⟩
  obtain ⟨P, ⟨_⟩⟩ := hz i 0
  exact (factorsFiniteSums _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack ((z i)⟦(0 : ℤ)⟧) P)

include hη hH

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Nonempty J] in
/-- Pushforwards of tensor products with dualisable sheaves detect zero objects. -/
theorem exists_dualisable_spread
    {S : ColoursQCoh hm (spreadPrestack X B J) ⥤ ColoursQCoh hm (tuplesDeRham X J)}
    (adj : pullbackColourMap hm (spreadProj X B J) ⊣ S) :
    ∃ (L : Type u) (O O' : L → ColoursQCoh hm (spreadPrestack X B J)),
      (∀ l, Nonempty (ExactPairing (O l) (O' l))) ∧
        ∀ M, (∀ l, IsZero (S.obj (M ⊗ O' l))) → IsZero M := by
  have : Algebra.Smooth k H := hH.1
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨L, x, l₀, h₀, hx, hdet⟩ := exists_dualisable_family hB
  let p := pullbackColourMap hm (spreadProj X B J)
  obtain ⟨O, hO⟩ : ∃ O : (J → L) → ColoursQCoh hm (spreadPrestack X B J), ∀ l, toSkeleton (O l) =
    spreadClass X fun i => toSkeleton (x (l i)) := exists_toSkeleton_eq _
  have hd (l) : ∃ A, Nonempty (ExactPairing (O l) A) := by
    let P : ObjectProperty (sheafColours (spreadPrestack X B J)) := fun Z =>
      ∃ A, Nonempty (ExactPairing Z A)
    have : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨A, ⟨_⟩⟩ => ⟨A, ⟨exactPairingCongrLeft e.symm⟩⟩⟩
    refine prop_of_spreadClass X (P := P) (fun Z j V ⟨A, ⟨_⟩⟩ ⟨Z', ⟨_⟩⟩ => ?_) (fun j => hx (l j))
      (Z := 𝟙_ _) ⟨𝟙_ _, ⟨exactPairingUnit⟩⟩ ((hO l).trans (one_mul _).symm)
    let E := LanglandsSpectral.colourPullback (entryValue X B j)
    let _ := Functor.Monoidal.mapExactPairing E V A
    exact ⟨E.obj A ⊗ Z', ⟨ExactPairing.tensor⟩⟩
  choose O' hO' using hd
  refine ⟨J → L, O, O', hO', fun M hM => ?_⟩
  let K := hoToColours hm (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  refine (isZero_obj_of_isEquivalence K (isZero_of_spreadFunctor X hB hη.2.1 hx hdet h₀
    (Z := K.objPreimage M) fun l N => ⟨fun f g => K.map_injective ?_⟩)).of_iso
      (K.objObjPreimageIso M).symm
  obtain ⟨_⟩ := hO' l
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (O l)
  rw [hO] at i
  let e : (p ⋙ tensorRight (O l)).obj ((hoToColours hm _).obj N) ≅
      K.obj ((spreadFunctor X fun i => toSkeleton (x (l i))).obj N) :=
    whiskerRightIso ((Tori.hoToColoursSquare hm (spreadProj X B J)).app N).symm (O l) ≪≫ i.app _
  exact (cancel_epi e.hom).1 ((cancel_mono (K.objObjPreimageIso M).hom).1
    (((adj.comp (tensorRightAdjunction (O l) (O' l))).homEquiv _ _).injective
      ((hM l).eq_of_tgt _ _)))

include hL

/-- **Sheaves on the spread prestack have compact generators.** -/
theorem hasCompactGenerators_spread :
    HasCompactGenerators.{u} (ColoursQCoh hm (spreadPrestack X B J)) := by
  obtain ⟨S, ⟨a⟩, hS⟩ := exists_pushforward_spread (hm := hm) (X := X) (J := J) hη hH hL
  obtain ⟨L, O, O', hO, hdet⟩ := exists_dualisable_spread hm hη hH a
  have hO (i) := (hO i).some
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let _ := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have : S.IsTriangulated := a.isTriangulated_rightAdjoint
  exact .of_conservative (R := fun i : L => tensorRight (O' i) ⋙ S)
    (fun i => a.comp (tensorRightAdjunction (O i) (O' i))) hdet
    fun _ => hasCompactGenerators_tuplesDeRham hm J

variable {hm} in
/-- **Pushforward to the spread prestack** preserves coproducts if pushforward to the tuples of
points does. -/
theorem HasCocontinuousPush.of_comp_spreadProj {Y : Prestack k} {u : Y ⟶ spreadPrestack X B J}
    (h : HasCocontinuousPush hm (u ≫ spreadProj X B J)) : HasCocontinuousPush hm u := by
  obtain ⟨S', ⟨a'⟩, hS'⟩ := h
  obtain ⟨S, ⟨a⟩, hS⟩ := exists_pushforward_spread (hm := hm) (X := X) (J := J) hη hH hL
  obtain ⟨L, O, O', hO, hdet⟩ := exists_dualisable_spread hm hη hH a
  have hO (i) := (hO i).some
  let Φ := pullbackColourMap hm u
  let p := pullbackColourMap hm (spreadProj X B J)
  let _ (i : L) := Functor.Monoidal.mapExactPairing Φ (O i) (O' i)
  let e (i : L) : pullbackColourMap hm (u ≫ spreadProj X B J) ⋙ tensorRight (Φ.obj (O i)) ≅
      (p ⋙ tensorRight (O i)) ⋙ Φ :=
    Functor.isoWhiskerRight (pullbackColourMapComp hm u (spreadProj X B J)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft p
        (Functor.Monoidal.commTensorRight Φ (O i)) ≪≫ (Functor.associator _ _ _).symm
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let _ := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have : S.IsTriangulated := a.isTriangulated_rightAdjoint
  exact exists_rightAdjoint_of_conservative (Φ := Φ) (R := fun i : L => tensorRight (O' i) ⋙ S)
    (fun i => a.comp (tensorRightAdjunction (O i) (O' i))) hdet
    (fun _ => hasCompactGenerators_tuplesDeRham hm J)
    (T := fun i => tensorRight (Φ.obj (O' i)) ⋙ S') fun i =>
      (a'.comp (tensorRightAdjunction (Φ.obj (O i)) (Φ.obj (O' i)))).ofNatIsoLeft (e i)

end SatakeTheory.CoarseFunctor
