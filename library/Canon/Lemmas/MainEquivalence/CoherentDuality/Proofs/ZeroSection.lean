import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.PoleIdeal

/-!
# The zero section of the stack of polar parts

The stack of bundles is closed in the stack of bundles with a polar part of a connection, both
smooth over the same open part of the stack of bundles.  So its structure sheaf, pushed forward, has
a dual.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_openZero`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry LanglandsStatement
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {BG : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack BG).points _⦋0⦌}

/-- The zero section is affine if polar parts are affine over bundles. -/
theorem isAffineMorphism_openZero (h : IsAffineMorphism (Hom.points (P.openForget BG u))) :
    IsAffineMorphism (Hom.points (P.openZero BG u)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (P.openBundles BG u)
  refine (isAffineMorphism_pathReplacement_iff _).1 (isAffineMorphism_dgPointsMap _
    (pathReplacement.leftFibrations_points _) (isEquivalence_toAnimated k)
    (isAffineMorphism_pathReplacement_proj (P.openZero BG u) _ h ?_))
  rw [P.openZero_openForget]
  exact isAffineMorphism_of_isEquivalence
    (isEquivalence_of_isIso (𝟙 (P.openBundles BG u).points))

/-- **The structure sheaf of the zero section**, pushed forward to the stack of polar parts, has a
dual. -/
theorem exists_exactPairing_openZero [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (hB : IsSmoothStack (P.openBundles BG u)) (hV : IsArtinStack (P.openPolar BG u))
    (hVs : IsSmoothStack (P.openPolar BG u))
    (hz : IsAffineMorphism (Hom.points (P.openZero BG u)))
    {R : ColoursQCoh hm (P.openBundles BG u) ⥤ ColoursQCoh hm (P.openPolar BG u)}
    (adj : pullbackColourMap hm (P.openZero BG u) ⊣ R) :
    ∃ P₀, Nonempty (ExactPairing (R.obj (𝟙_ _)) P₀) :=
  exists_exactPairing_of_liftsInjections hV hVs hB hz (liftsInjections_openZero hη) adj

end SatakeTheory.MainEquivalence

end
