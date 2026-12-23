import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CompactSpread
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TrivialRepresentation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.PolarMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedProducts

/-!
# Coordinates of framed sheaves at a point of a curve

Let `x` be a point of a complete curve and `V` a representation of a reductive group.  The
coefficients of the sections of the bundle of `V` with poles at `x` are coordinates of the sheaves
on bundles with a frame at `x`.  The largest and the smallest member of the family are framed
sheaves of products of a bundle with crystals, and there are no maps of negative degree between
their tensor powers.

## Main results

* `SatakeTheory.CoarseFunctor.exists_framedCoordinates`: the family of coordinates.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_framedProducts`: products with compact crystals.
* `SatakeTheory.CoarseFunctor.isCofibre_framedColours`: coefficients of the trivial representation.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open InfinityCat LanglandsSpectral.RankOne LanglandsStatement Limits SatakeTheory.Tori
open Pretriangulated BraidRep
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {ι : Type u} [Fintype ι] [Nonempty ι] {Y : Prestack k}
  {r : tuplesDeRham X ι ⟶ Y} {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}

variable (η) in
omit [CharZero k] in
/-- Maps from the point to the classifying stack that are trivialised form a left fibration. -/
theorem leftFibrations_frame : SSet.leftFibrations (Prestack.Hom.points (frame η)) :=
  pointSlice.leftFibrations_points B _

section Compact

variable [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Products of a bundle with compact crystals** are compact framed sheaves. -/
theorem factorsFiniteSums_framedProducts (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B)) [IsIso r]
    {c : SheafClasses B} (hc : c ∈ dualisableClasses B)
    {A : StableHomotopy (isStableCategory_qcoh Y)} (hA : factorsFiniteSums.{u} _ A) :
    factorsFiniteSums.{u} _ ((framedProducts x _ (leftFibrations_frame η) r c).obj A) := by
  have := quasicategory_dgAlgebra k
  exact FramedConvolution.factorsFiniteSums_framedColours hη hH hL
    (isAffineMorphism_trivialTorsor hη).1 ι (factorsFiniteSums_spreadFunctor hη hH hL (fun _ => hc)
      ((HasCocontinuousPush.of_iso (hm := isCoCartesianFamily_moduleFamilyProj k)
        (asIso r)).factorsFiniteSums_hoPull hA))

end Compact

variable [Subsingleton ι] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} (i : ι)

/-- The class of the product of a bundle with a crystal, for framed bundles. -/
theorem toSkeleton_freeValue_tensor (K : ColoursQCoh hm B) (N : ColoursQCoh hm Y) :
    toSkeleton ((pullbackColourMap hm (freeValue (x := x) (frame η) (leftFibrations_frame η)
      i)).obj K ⊗ (pullbackColourMap hm (freePoint (x := x) (frame η)
        (leftFibrations_frame η) r)).obj N) =
      latticeClass x η (fun _ => toSkeleton K) (pullbackClass r (toSkeleton N)) := by
  refine (Skeleton.toSkeleton_tensorObj _ _).trans ?_
  rw [toSkeleton_colourPullback, toSkeleton_colourPullback, latticeClass, map_mul, spreadClass,
    Fintype.prod_subsingleton _ i, pullbackClass_pullbackClass (spreadProj X B ι) r]
  exact congrArg₂ (· * ·) (pullbackClass_pullbackClass (forgetTuples ι _ _) _ _).symm
    (pullbackClass_pullbackClass (forgetTuples ι _ _) _ _).symm

variable [IsProper X.hom] {z : Prestack.point k ⟶ Y} (hz : constantPoint ι x ≫ r = z) [IsIso r]
  {R : RepresentationVectors (pullbackColourMap hm (frame η)) k H}
  {D : PoleVectors (pullbackColourMap hm z)} {s : ColoursQCoh hm Y}
  {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s}
  (hu : (pullbackColourMap hm z).IsUniversalArrowTo u)

include hu in
/-- **The cofibre of coefficients of the trivial representation** is the framed sheaf of the
cofibre of the coefficients of crystals. -/
theorem isCofibre_framedColours (hη : IsClassifyingStack k H η)
    (hR : ∀ (V : FDComod.{u, u} k H) {d : ℕ} (b : Module.Basis (Fin d) k V) M, Function.Bijective
      fun (g : (pullbackColourMap hm (frame η)).obj (R.obj V) ⟶ M) j => R.vector V (b.coord j) ≫ g)
    (hR' : ∀ V : FDComod.{u, u} k H, ∃ V' : FDComod.{u, u} k H, Nonempty (ExactPairing V V') ∧
      IsRepresentationClass η (degreeZero V') (toSkeleton (R.obj V))) {n : ℕ}
    {J : Finset (Set.Ico (-n : ℤ) n)} {I : Finset (Fin 1 × Set.Ico (-n : ℤ) n)}
    (hI : ∀ i, i ∈ I ↔ i.2 ∈ J) {f : {j // j ∉ J} → (s ⟶ D.obj n)}
    (hf : ∀ j, u ≫ (pullbackColourMap hm z).map (f j) = D.coef n j.1) {K : ColoursQCoh hm Y}
    {q : D.obj n ⟶ K} {δ : _} (hT : Triangle.mk (biproduct.desc f) q δ ∈ distTriang _)
    {A : StableHomotopy (isStableCategory_qcoh Y)} (a : (toColours hm Y).obj A ≅ K) :
    (framedPolar _ (leftFibrations_frame η) hz i R D).IsCofibre (PolarFunctors.unitBasis k H) I
      ((framedColours _ (leftFibrations_frame η) ι).obj ((hoPull (spreadProj X B ι)).obj
        ((hoPull r).obj A))) := by
  obtain ⟨V, ⟨e⟩, hV⟩ := hR' (𝟙_ _)
  have h := isCofibre_framedProducts _ (leftFibrations_frame η) i hz (PolarFunctors.unitBasis k H)
    hu (hR _ _) hI hf hT a
  rw [eq_one_of_isRepresentationClass hη e hV] at h
  obtain ⟨t⟩ := nonempty_framedProducts_one_iso x _ (leftFibrations_frame η) r
  exact h.of_iso (t.app A)

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace (PrimeSpectrum H)]
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B)) (hD : D.HasSteps u)
  (hD₁ : ∀ n, toSkeleton (D.obj n) ∈ connectiveClasses Y)
  (hD₂ : ∀ n, toSkeleton (D.obj n) ∈ boundedClasses Y) {V : FDComod.{u, u} k H} {d : ℕ}
  (b : Module.Basis (Fin d) k V) (hR : ∀ M, Function.Bijective
    fun (g : (pullbackColourMap hm (frame η)).obj (R.obj V) ⟶ M) j => R.vector V (b.coord j) ≫ g)
  (hV : toSkeleton (R.obj V) ∈ bundleClasses B) (n : ℕ)

include hη hH hL hu hD hD₁ hD₂ hR hV in
/-- **Coordinates of framed sheaves**: the coefficients of the sections of a bundle with poles. -/
theorem exists_framedCoordinates :
    ∃ F : CoordinateFamily
        (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x))))
        (Fin d × Set.Ico (-n : ℤ) n),
      (∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b)) ∧
      (∀ I, F.res (Finset.Subset.refl I) = 𝟙 _ ∧ ∀ J K (h : I ⊆ J) (h' : J ⊆ K),
        F.res h' ≫ F.res h = F.res (h.trans h')) ∧
      (∀ I, (framedPolar _ (leftFibrations_frame η) hz i R D).IsCofibre b I (F.obj I)) ∧
      ∀ {A A' : StableHomotopy (isStableCategory_qcoh Y)} {f : A ⟶ A'}
        (a : (toColours hm Y).obj A ≅ D.obj n) (a' : (toColours hm Y).obj A' ≅ D.obj (-n))
        (_ : (toColours hm Y).map f ≫ a'.hom = a.hom ≫ D.incl (neg_le_self n.cast_nonneg)),
        ∃ (j : (framedProducts x _ (leftFibrations_frame η) r (toSkeleton (R.obj V))).obj A ≅
            F.obj Finset.univ)
          (j' : (framedProducts x _ (leftFibrations_frame η) r (toSkeleton (R.obj V))).obj A' ≅
            F.obj ∅),
          (framedProducts x _ (leftFibrations_frame η) r (toSkeleton (R.obj V))).map f ≫ j'.hom =
            j.hom ≫ F.res (Finset.empty_subset _) := by
  obtain ⟨F, p, hp, hp₁, -, hp₂, hp₃⟩ :=
    (framedPolar _ (leftFibrations_frame η) hz i R D).exists_coordinateFamily b n
  let q := asIso (p Finset.univ)
  have hN (a c) : NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) c) :=
    noNegativeMaps_coordinates hη hH hL (hasPush_tuples _ (leftFibrations_frame η) ι hm)
      (constantTuple_comp_toAll x ι) (toAll_mul_self _)
      (hD.pull (toPoint_comp_eq _ (leftFibrations_frame η) hz)) b
      (fun N => bijective_comp_freePoint _ (leftFibrations_frame η) hz hu i hR _)
      (v := fun _ => toSkeleton (R.obj V)) (fun _ => hV)
      (κ := fun n => pullbackClass r (toSkeleton (D.obj n)))
      (fun n => pullbackClass_mem_connectiveClasses r (hD₁ n))
      (fun n => pullbackClass_mem_boundedClasses r (hD₂ n))
      (fun n => toSkeleton_freeValue_tensor i _ _) q (hp₂ ∅) a c
  exact ⟨F, hN, fun I => hp₃ I (CoordinateFamily.eq_zero_of_noNegativeMaps hN I),
    fun I => ⟨p I, hp₂ I⟩, fun a a' ha => exists_iso_framedProducts _ (leftFibrations_frame η) i hz
      b hu hR hD (hp₁ _ _ _) (hp₂ _) a a' ha⟩

end SatakeTheory.CoarseFunctor

end
