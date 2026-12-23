import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.NegativePowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedTuples

/-!
# No maps of negative degree between products of lattices

Over the finite subsets that consist of a point `x` and of further points there are the colours of
vector bundles on the classifying stack and a crystal on the tuples of further points.  If the
crystals are connective and have no positive homology at field points, the products of the
pushforwards of such colours have no maps of negative degree.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.latticeClass`: the classes of the colours.
* `SatakeTheory.CoarseFunctor.noNegativeMaps_lattices`: maps between products of pushforwards.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry Opposite
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.Tori
  LanglandsSpectral.RankOne FurtherNotions BraidRep

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

/-- Vector bundles are bounded at field points. -/
theorem mem_boundedClasses_of_mem_bundleClasses {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {c : SheafClasses Y} (hc : c ∈ bundleClasses Y) : c ∈ boundedClasses Y := by
  obtain ⟨-, o, o', ⟨_⟩, rfl, h⟩ := hc
  let _ : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
  exact mem_boundedClasses_of_exactPairing h

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} {J : Type u} [Fintype J] [Nonempty J]

variable (x η) in
/-- The class of the colour of sheaves on the classifying stack, one for each further point, and a
crystal on the tuples of further points. -/
abbrev latticeClass (v : J → SheafClasses B) (κ : SheafClasses (tuplesDeRham X J)) :
    SheafClasses ((framedBundles x η).obj (tuples x J)) :=
  pullbackClass (forgetPoint x _ _ (.tuples X J) ≫ (tuplesSpreadIso X B J).hom)
    (spreadClass X v * pullbackClass (spreadProj X B J) κ)

/-- **There are no maps of negative degree between products of lattices.** -/
theorem noNegativeMaps_lattices (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
    (hL : IsPerfectArtinStack (localSystems X B)) [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {v v' : J → SheafClasses B}
    (hv : ∀ i, v i ∈ bundleClasses B) (hv' : ∀ i, v' i ∈ bundleClasses B)
    {κ κ' : SheafClasses (tuplesDeRham X J)} (hκ : κ ∈ connectiveClasses _)
    (hκ' : κ' ∈ boundedClasses _) {c c' : ColoursQCoh hm ((framedBundles x η).obj (tuples x J))}
    (hc : toSkeleton c = latticeClass x η v κ) (hc' : toSkeleton c' = latticeClass x η v' κ')
    (h : HasPush (framedPullbacks hm _ _) (toAll _) c (toColours hm _))
    (h' : HasPush (framedPullbacks hm _ _) (toAll _) c' (toColours hm _))
    {C C' : StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
    (i : C ≅ h.push) (i' : C' ≅ h'.push) (a b : ℕ) :
    NoNegativeMaps (tensorPow C a) (tensorPow C' b) := by
  have h₁ : toSkeleton c' ∈ boundedClasses _ := by
    rw [hc']
    exact pullbackClass_mem_boundedClasses _ (mul_mem_boundedClasses
      (mem_boundedClasses_of_mem_bundleClasses (spreadClass_mem_bundleClasses X hv'))
        (pullbackClass_mem_boundedClasses _ hκ'))
  have h₂ : connectiveColours _ _ (tuples x J) c := connectiveColours_spread
    (fun i => bundleClasses_le B (hv i)) (fun i => (hv i).1) hκ hc
  have h₃ : (tuples x J).obj.IsAdjointable :=
    (isAdjointable_point x).union (SubsetFamily.isAdjointable_tuples X J)
  have h₄ : HasFiniteFieldFibres (tuples x J).obj.subset :=
    SubsetFamily.hasFiniteFieldFibres_union (hasFiniteFieldFibres_point x)
      (SubsetFamily.hasFiniteFieldFibres_tuples J)
  have h₅ := fieldBound_push (F := framedPullbacks hm _ (pointSlice.leftFibrations_points B
    (η.left.app _ (trivialTorsor k H))) (x := x)) (fun _ => ⟨Iso.refl _⟩) h₃ h₄ h₁ rfl h'
  exact noNegativeMaps_tensorPow hη hH hL (hm := hm) ⟨_, _, c, h,
    ⟨(isTuples_point x).union (SubsetFamily.isTuples_tuples J), h₂⟩, ⟨i.symm⟩⟩
      ((fieldBound _ 0).prop_of_iso i'.symm h₅) a b

end SatakeTheory.CoarseFunctor

end
