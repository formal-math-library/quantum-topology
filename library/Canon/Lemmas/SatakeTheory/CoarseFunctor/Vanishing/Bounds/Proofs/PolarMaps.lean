import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushMembers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.LatticeMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure

/-!
# No maps of negative degree between products of coordinates

Let `x` be a point of a curve.  The coefficients of the sections of a bundle with poles at `x` are
coordinates of framed sheaves.  The largest and the smallest member of the family are pushforwards
of colours, for the bounds `n` and `-n` for the poles.  So their products have no maps of negative
degree.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.CoordinateFamily.eq_zero_of_noNegativeMaps`: maps from shifts of the
  unit to the members of a family.
* `SatakeTheory.CoarseFunctor.bundlePullbacks`: pullbacks of sheaves on framed bundles.
* `SatakeTheory.CoarseFunctor.noNegativeMaps_coordinates`: maps between products of coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry Opposite
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.Tori
  LanglandsSpectral.RankOne FurtherNotions BraidRep CartesianMonoidalCategory Limits Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours Hom.commMonoid commShiftToColours
  isTriangulated_toColours linearColours commShiftLeftColours isTriangulatedLeftColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} {J : Type u} [Fintype J] [Nonempty J]

variable (x η) in
/-- Pullbacks of sheaves on framed bundles. -/
abbrev bundlePullbacks [SSet.Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) :=
  framedPullbacks hm _ (pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H)))
    (x := x)

/-- A family whose products have no maps of negative degree has no maps from shifts of the unit. -/
theorem CoordinateFamily.eq_zero_of_noNegativeMaps {D : Type*} [Category* D] [HasShift D ℤ]
    [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [MonoidalCategory D] [BraidedCategory D] [∀ M : D, (tensorRight M).CommShift ℤ]
    [∀ M : D, (tensorRight M).IsTriangulated] {ι : Type*} [DecidableEq ι] [Fintype ι]
    {F : CoordinateFamily D ι}
    (hN : ∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b))
    (I : Finset ι) (f : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ F.obj I) : f = 0 :=
  BuiltFrom.noNegativeMaps (fun _ _ hi => ⟨_, _, F.exists_distinguished hi⟩) hN .unit
    (.retract (.ofIso (ρ_ _).symm) (.tensor I .unit)) 1 one_pos f

/-- **No maps of negative degree between the products of coordinates.** -/
theorem noNegativeMaps_coordinates (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
    [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (hE : ∀ c : ColoursQCoh hm ((framedBundles x η).obj (tuples x J)),
      HasPush (bundlePullbacks x η hm) (toAll _) c (toColours hm _))
    {p : 𝟙_ (FramedFamily x) ⟶ tuples x J} (w : p ≫ toAll (tuples x J) = 1)
    (hd : toAll (tuples x J) * toAll (tuples x J) = toAll (tuples x J))
    {R : RepresentationVectors ((bundlePullbacks x η hm).map p) k H}
    {P : PoleVectors ((bundlePullbacks x η hm).map p)}
    {s : ColoursQCoh hm ((framedBundles x η).obj (tuples x J))}
    {e : 𝟙_ _ ⟶ ((bundlePullbacks x η hm).map p).obj s} (hP : P.HasSteps e) {r : ℕ}
    {V : FDComod.{u, u} k H} (b : Module.Basis (Fin r) k V) (hu : ∀ N, Function.Bijective
      fun (φ : R.obj V ⊗ s ⟶ ((bundlePullbacks x η hm).map (toAll _)).obj
        ((toColours hm _).obj N)) i =>
          vectorMul ((bundlePullbacks x η hm).map p) (R.vector V (b.coord i)) e ≫
            ((bundlePullbacks x η hm).map p).map φ)
    {v : J → SheafClasses B} (hv : ∀ i, v i ∈ bundleClasses B)
    {κ : ℤ → SheafClasses (tuplesDeRham X J)} (hκ : ∀ n, κ n ∈ connectiveClasses _)
    (hκ' : ∀ n, κ n ∈ boundedClasses _)
    (hRP : ∀ n, toSkeleton (R.obj V ⊗ P.obj n) = latticeClass x η v (κ n)) {n : ℕ}
    {M M' : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (i : (PolarColours.ofPush hE w hd R P).obj V n ≅ M)
    {q : (PolarColours.ofPush hE w hd R P).obj V n ⟶ M'}
    (hq : ∃ δ, Triangle.mk (biproduct.desc fun i :
      {i : Fin r × Set.Ico (-n : ℤ) n // i ∉ (∅ : Finset _)} =>
        (PolarColours.ofPush hE w hd R P).coef V n i.1.2 (b.coord i.1.1)) q δ ∈ distTriang _)
    (a c : ℕ) : NoNegativeMaps (tensorPow M a) (tensorPow M' c) := by
  obtain ⟨δ, hδ⟩ := hq
  obtain ⟨j, -⟩ := PolarColours.exists_iso_push_empty hE w hd hP b hu hδ
  exact noNegativeMaps_lattices hη hH hL hv hv (hκ n) (hκ' (-n)) (hRP n) (hRP (-n)) _ _ i.symm
    j.symm a c

end SatakeTheory.CoarseFunctor

end
