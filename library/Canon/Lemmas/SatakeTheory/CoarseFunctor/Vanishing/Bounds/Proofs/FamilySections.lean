import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.PolarMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.PointFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SplitUnit

/-!
# Symmetric powers of coordinates of framed bundles

Let `x` be a point of a curve.  Over the subset `{x}` there is one framed bundle, so every non-zero
map from the unit to a framed sheaf splits there.  If the products of a family of coordinates have
no maps of negative degree, then its coefficients are not zero.  So the sheaves with sections for a
coefficient detect zero, and the triangles of symmetric powers exist.

## Main results

* `SatakeTheory.CoarseFunctor.isSplitMono_unitArrow_comp`: maps from the unit split at the point.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.isZero_of_hasSection`: detection of zero.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.isSymExact_coeff`: the triangles of symmetric powers.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry Limits
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral.RankOne BraidRep Pretriangulated

namespace SatakeTheory.CoarseFunctor

/-- A family whose products have no maps of negative degree has no coefficient that vanishes. -/
theorem CoordinateFamily.isZero_unit {D : Type*} [Category* D] [HasShift D ℤ]
    [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [MonoidalCategory D] [BraidedCategory D] [∀ M : D, (tensorRight M).CommShift ℤ]
    [∀ M : D, (tensorRight M).IsTriangulated] {ι : Type*} [DecidableEq ι] [Fintype ι]
    {F : CoordinateFamily D ι}
    (hN : ∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b))
    {i : ι} {I : Finset ι} (hi : i ∉ I) (h : F.coeff (Finset.mem_insert_self i I) = 0) :
    IsZero (𝟙_ D) := by
  obtain ⟨δ, hT⟩ := F.exists_distinguished hi
  have : Epi δ := (Triangle.mor₁_eq_zero_iff_epi₃ _ hT).1 h
  have : IsSplitEpi δ := isSplitEpi_of_epi δ
  refine IsZero.of_full_of_faithful_of_isZero (shiftFunctor D (1 : ℤ)) _
    ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← IsSplitEpi.id δ, F.eq_zero_of_noNegativeMaps hN I (section_ δ), zero_comp]

open FramedFamily FramedConvolution

attribute [local instance] preadditiveColours Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : (algebraPoints X).sections} {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)

include hη

/-- **Non-zero maps from the unit split at the point.** -/
theorem isSplitMono_unitArrow_comp [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {C : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    {φ : 𝟙_ _ ⟶ C} (hφ : φ ≠ 0) :
    IsSplitMono (HasPush.unitArrow (bundlePullbacks x η hm) (toColours hm _) ≫
      ((bundlePullbacks x η hm).map 1).map ((toColours hm _).map φ)) := by
  refine isSplitMono_of_isPointwiseEquivalence (isPointwiseEquivalence_toPoint_bundles x hη)
    fun h => hφ ((toColours hm _).map_injective ?_)
  refine (HasPush.isUniversalArrowTo_unitArrow (F := bundlePullbacks x η hm) _).1 (h.trans ?_)
  rw [Functor.map_zero]
  exact ((congrArg (_ ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero).symm

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B)) {ι : Type*} [DecidableEq ι] [Fintype ι]
  {F : CoordinateFamily
    (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))) ι}
  (hN : ∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b))
  {i : ι} {I : Finset ι} (hi : i ∉ I)

include hH hL hN hi

/-- **The sheaves with sections** for a coefficient detect zero. -/
theorem CoordinateFamily.isZero_of_hasSection
    {K : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (hK : ∀ Y, HasSection (F.coeff (Finset.mem_insert_self i I)) Y → ∀ f : K ⟶ Y, f = 0) :
    IsZero K := by
  have := quasicategory_dgAlgebra k
  by_cases h : F.coeff (Finset.mem_insert_self i I) = 0
  · exact ((tensorRight K).map_isZero (F.isZero_unit hN hi h)).of_iso (λ_ K).symm
  · exact FramedConvolution.isZero_of_hasSection (hm := isCoCartesianFamily_moduleFamilyProj k)
      (hasCompactGenerators hη hH hL (isAffineMorphism_trivialTorsor hη).1)
      (isSplitMono_unitArrow_comp hη h) hK

variable [MonoidalClosed
    (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x))))]

/-- **The triangles of symmetric powers** of the coordinates. -/
theorem CoordinateFamily.isSymExact_coeff :
    IsSymExact (F.coeff (Finset.mem_insert_self i I)) (F.res (Finset.subset_insert i I)) :=
  let ⟨_, hT⟩ := F.exists_distinguished hi
  isSymExact_of_detect hT fun _ => F.isZero_of_hasSection hη hH hL hN hi

end SatakeTheory.CoarseFunctor
