import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FunctorTimes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CompactExterior
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedIndex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.ReachedIndices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TuplesPushforward

/-!
# Compact sheaves on framed bundles near finite subsets

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Consider `B`-bundles near finite subsets that contain `x`, with a frame at `x`.  For the sets of `x`
and the entries of a tuple their sheaves are built from crystals on the tuples and dualisable
sheaves, and exterior products of compact sheaves are compact.  These families reach all subsets, so
that there are compact generators for all subsets that contain `x`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.generatesAlong_toBase_tuples`,
  `SatakeTheory.CoarseFunctor.factorsFiniteSums_tuples`: bundles without a frame.
* `SatakeTheory.CoarseFunctor.generatesAlong_framedTuples`: sheaves for the tuples.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_framedTuples`: exterior products.
* `SatakeTheory.CoarseFunctor.hasCompactGenerators_framedSpreads_all`: all subsets.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  LanglandsStatement FurtherNotions LanglandsSpectral.RankOne LanglandsTheory MonoidalCategory
  CategoryTheory.Triangulated.CompactThick
open DerivedGeometry.Prestack (IsPerfectArtinStack algebraPoints pullbackColourMap)
open CategoryTheory.CartesianMonoidalCategory (fst snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  hasCoproductsColours isTriangulated_pullbackColourMap isTriangulatedColours
  Tori.preservesCoproducts_pullbackColourMap

variable (x : (algebraPoints X).sections) (ι κ : Type u) [Finite ι] [Nonempty ι] [Finite κ]
  [Nonempty κ]

/-- Crystals on the tuples have compact generators. -/
theorem hasCompactGenerators_index [Smooth X.hom] : HasCompactGenerators.{u}
    (ColoursQCoh hm ((functorDeRham k).obj (tuples x ι).obj.index)) :=
  have := Fintype.ofFinite ι
  (hasCompactGenerators_tuplesDeRham hm ι).of_iso (indexIso x ι)

omit [Quasicategory (DGAlgebra k)] in
/-- The tuples with first entry `x` are an adjointable family of tuples. -/
theorem isAdjointableMap_consPoint : IsAdjointableMap (consPoint x ι) where
  subset := consPoint_subset x ι
  index := isUniversallyLeftAdjointable_functorDeRham_of_isPullback (isAdjointable_point x)
    (isPullback_consPoint x ι)

variable {ι κ} in
/-- Exterior products of compact sheaves on prestacks over two families of tuples are compact. -/
theorem factorsFiniteSums_overTuples [Smooth X.hom] {Y Y₁ Y₂ : Prestack k}
    {q₁ : Y₁ ⟶ (functorDeRham k).obj (tuples x ι).obj.index} (h₁ : GeneratesAlong hm q₁)
    {q₂ : Y₂ ⟶ (functorDeRham k).obj (tuples x κ).obj.index} (h₂ : GeneratesAlong hm q₂)
    {q : Y ⟶ (functorDeRham k).obj (tuples x ι ⊗ tuples x κ).obj.index}
    (hq : HasCocontinuousPush hm q) {p₁ : Y ⟶ Y₁} {p₂ : Y ⟶ Y₂}
    (w₁ : p₁ ≫ q₁ = q ≫ (functorDeRham k).map (fst (tuples x ι) (tuples x κ)).hom.index)
    (w₂ : p₂ ≫ q₂ = q ≫ (functorDeRham k).map (snd (tuples x ι) (tuples x κ)).hom.index)
    {K : ColoursQCoh hm Y₁} {K' : ColoursQCoh hm Y₂} (hK : factorsFiniteSums.{u} _ K)
    (hK' : factorsFiniteSums.{u} _ K') : factorsFiniteSums.{u} (ColoursQCoh hm Y)
      ((pullbackColourMap hm p₁).obj K ⊗ (pullbackColourMap hm p₂).obj K') := by
  obtain ⟨Z, c, hc⟩ := exists_isPerfectCover_tuplesDeRham X κ
  exact h₁.factorsFiniteSums_exterior (hasCompactGenerators_index x ι) h₂
    (hasCompactGenerators_index x κ) hq w₁ w₂
    (isIso_prodLift_of_isPullback (isPullback_functorDeRham_prod _ _))
    (hc.comp_isIso (indexIso x κ).inv) hK hK'

omit [IsProper X.hom] in
/-- **The sets of `x` and the entries of tuples detect zero** among sheaves for all subsets. -/
theorem isZero_of_framedTuples {W E : Prestack k} (e : E ⟶ W)
    (he : leftFibrations (Prestack.Hom.points e))
    {M : ColoursQCoh hm ((framedSpreads x e he).obj (all x))} (hM : ∀ n : ULift.{u} ℕ,
      IsZero ((pullbackColourMap hm ((framedSpreads x e he).map
        (toAll (tuples x (ULift.{u} (Fin (n.down + 1))))))).obj M)) : IsZero M := by
  refine isZero_of_pullbackColourMap_reached (fun n : ULift.{u} ℕ => isPullback_toIndex e he
    (toAll (tuples x (ULift.{u} (Fin (n.down + 1))))) rfl) (fun R S => ?_) hm hM
  obtain ⟨n, y, hy⟩ := SubsetFamily.exists_tuples_subset X R S.1
  refine ⟨n, (PUnit.unit, y), Subtype.ext (Subtype.ext ?_)⟩
  exact (congrArg (fun T : (finiteSubsets (algebraPoints X)).obj R => {x.1 R} ∪ T.1) hy).trans
    (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 S.2))

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] {W : Prestack k} {H : Type u}
  [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X W))

section Bundles

include hη hH hL

/-- **Sheaves on bundles near a point and a tuple** are built from crystals on the tuples and
dualisable sheaves. -/
theorem generatesAlong_toBase_tuples : GeneratesAlong hm
    (spreadOver.toBase X W (familyMap X (tuples x ι).obj.subset)) := by
  have := Fintype.ofFinite ι
  let r := (spreads X W).map (consPoint x ι)
  let i := tuplesSpreadIso X W (Option ι)
  let m := tuplesMarks X (Option ι)
  have : ∀ R, Mono ((consPoint x ι).index.app R) := fun R => (mono_iff_injective _).2
    fun p q h => Prod.ext rfl (funext fun i => congrFun h (some i))
  have : Mono (consPoint x ι).index := NatTrans.mono_of_mono_app _
  have : Mono (Prestack.Hom.points r) := MorphismProperty.of_isPullback (P := .monomorphisms _)
    (spreadOver.isPullback_shrink_toBase W (consPoint x ι).index (consPoint_subset x ι)
      (consPoint x ι).subset_le).flip (Prestack.mono_points_functorDeRham _)
  have hr : PullbackDetects hm r := .of_mono ((isAdjointableMap_consPoint x ι).spreads W)
    (leftFibrations_spreads_map W _)
  obtain ⟨S, ⟨a⟩, hS⟩ := exists_pushforward_spread (hm := hm) (X := X) (J := Option ι) hη hH hL
  refine GeneratesAlong.of_square (f := r ≫ i.hom)
    ⟨S, ⟨a⟩, hS, exists_dualisable_spread hm hη hH a⟩ (.of_comp (f := i.inv) (by simpa using hr))
    (hasCocontinuousPush_toBase_withPoint x ι hη hH hL)
    (s := (functorDeRham k).map (consPoint x ι).index ≫ m.inv) ?_
  have e₀ : i.hom ≫ spreadProj X W (Option ι) = spreadOver.toBase X W _ ≫ m.inv :=
    (Iso.eq_comp_inv m).2 ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      (tuplesSpreadIso_inv_toBase X W (Option ι)).symm).trans (Iso.hom_inv_id_assoc _ _)))
  have e₁ : r ≫ spreadOver.toBase X W _ =
      spreadOver.toBase X W _ ≫ (functorDeRham k).map (consPoint x ι).index :=
    spreadOver.shrink_toBase W _ _
  exact (Category.assoc r i.hom _).trans ((congrArg (r ≫ ·) e₀).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.inv) e₁).trans (Category.assoc _ _ _))))

/-- Pushforward from bundles near a point and two tuples to these tuples preserves coproducts. -/
theorem hasCocontinuousPush_toBase_tensor : HasCocontinuousPush hm
    (spreadOver.toBase X W (familyMap X (tuples x ι ⊗ tuples x κ).obj.subset)) := by
  let j := (joinTuples x ι κ).hom
  let s := (functorDeRham k).map j.index
  let f := (spreads X W).map j
  have : IsIso (Prestack.Hom.points s) := inferInstanceAs
    (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map s))
  have : IsIso f := isIso_of_isIso_points (spreadOver.isPullback_shrink_toBase W j.index
    (joinTuples_subset x ι κ) j.subset_le).isIso_fst_of_isIso
  have h : f ≫ spreadOver.toBase X W _ ≫ inv s = spreadOver.toBase X W _ :=
    (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq s).2 (spreadOver.shrink_toBase W _ _))
  exact h ▸ (HasCocontinuousPush.of_iso (asIso f)).comp
    ((hasCocontinuousPush_toBase_withPoint x _ hη hH hL).comp (.of_iso (asIso s).symm))

/-- **Exterior products of compact sheaves on bundles near a point and tuples** are compact. -/
theorem factorsFiniteSums_tuples {K : ColoursQCoh hm ((spreads X W).obj (tuples x ι).obj)}
    {K' : ColoursQCoh hm ((spreads X W).obj (tuples x κ).obj)} (hK : factorsFiniteSums.{u} _ K)
    (hK' : factorsFiniteSums.{u} _ K') :
    factorsFiniteSums.{u} (ColoursQCoh hm ((spreads X W).obj (tuples x ι ⊗ tuples x κ).obj))
      ((pullbackColourMap hm ((spreads X W).map (fst (tuples x ι) (tuples x κ)).hom)).obj K ⊗
        (pullbackColourMap hm ((spreads X W).map (snd (tuples x ι) (tuples x κ)).hom)).obj K') :=
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  factorsFiniteSums_overTuples x (generatesAlong_toBase_tuples x ι hη hH hL)
    (generatesAlong_toBase_tuples x κ hη hH hL) (hasCocontinuousPush_toBase_tensor x ι κ hη hH hL)
    (spreadOver.shrink_toBase W _ _) (spreadOver.shrink_toBase W _ _) hK hK'

end Bundles

variable {E : Prestack k} (e : E ⟶ W) (he : leftFibrations (Prestack.Hom.points e))
  (hea : IsAffineMorphism (Prestack.Hom.points e))

include hea in
omit [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Pushforward from framed bundles to bundles preserves coproducts. -/
theorem hasCocontinuousPush_forgetFrame (A : FramedFamily x) :
    HasCocontinuousPush hm ((forgetFrame _ (pointValue x W) e he).app A) :=
  .of_isAffineMorphism he hea (Prestack.strictPullback.isPullback_points _ e he).flip

include hη hH hL hea

/-- **Sheaves on framed bundles near tuples** are built from crystals on the tuples and dualisable
sheaves. -/
theorem generatesAlong_framedTuples : GeneratesAlong hm (toIndex e he (tuples x ι)) :=
  (generatesAlong_toBase_tuples x ι hη hH hL).of_square (.of_isAffineMorphism he hea
    (Prestack.strictPullback.isPullback_points ((pointValue x W).app (tuples x ι)) e he).flip)
    ((hasCocontinuousPush_forgetFrame x e he hea _).comp
      (hasCocontinuousPush_toBase_withPoint x ι hη hH hL)) (s := 𝟙 _) (Category.comp_id _).symm

/-- Pushforward from framed bundles near two tuples to these tuples preserves coproducts. -/
theorem hasCocontinuousPush_toIndex_tensor :
    HasCocontinuousPush hm (toIndex e he (tuples x ι ⊗ tuples x κ)) :=
  (hasCocontinuousPush_forgetFrame x e he hea _).comp
    (hasCocontinuousPush_toBase_tensor x ι κ hη hH hL)

/-- **Exterior products of compact sheaves on framed bundles near tuples** are compact. -/
theorem factorsFiniteSums_framedTuples
    {K : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x ι))}
    {K' : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x κ))}
    (hK : factorsFiniteSums.{u} _ K) (hK' : factorsFiniteSums.{u} _ K') :
    factorsFiniteSums.{u} (ColoursQCoh hm ((framedSpreads x e he).obj (tuples x ι ⊗ tuples x κ)))
      ((pullbackColourMap hm ((framedSpreads x e he).map (fst (tuples x ι) (tuples x κ)))).obj K ⊗
        (pullbackColourMap hm ((framedSpreads x e he).map
          (snd (tuples x ι) (tuples x κ)))).obj K') := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have w₁ := map_toIndex e he (fst (tuples x ι) (tuples x κ))
  have w₂ := map_toIndex e he (snd (tuples x ι) (tuples x κ))
  exact factorsFiniteSums_overTuples x (generatesAlong_framedTuples x ι hη hH hL e he hea)
    (generatesAlong_framedTuples x κ hη hH hL e he hea)
    (hasCocontinuousPush_toIndex_tensor x ι κ hη hH hL e he hea) w₁ w₂ hK hK'

/-- **Sheaves on framed bundles near finite subsets have compact generators.** -/
theorem hasCompactGenerators_framedSpreads_all :
    HasCompactGenerators.{u} (ColoursQCoh hm ((framedSpreads x e he).obj (all x))) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let A (n : ULift.{u} ℕ) := tuples x (ULift.{u} (Fin (n.down + 1)))
  let f (n) := (framedSpreads x e he).map (toAll (A n))
  have hA (n) : IsAdjointableMap (toAll (A n)).hom :=
    .toKind ((isAdjointable_point x).union (SubsetFamily.isAdjointable_tuples X _)) _
  have h (n) : (pullbackColourMap hm (f n)).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm ((hA n).framedSpreads e he)
  exact .of_conservative (fun n => Adjunction.ofIsRightAdjoint (pullbackColourMap hm (f n)))
    (fun M hM => isZero_of_framedTuples x e he hM)
    fun n => (generatesAlong_framedTuples x _ hη hH hL e he hea).hasCompactGenerators
      (hasCompactGenerators_index x _)

end SatakeTheory.CoarseFunctor
