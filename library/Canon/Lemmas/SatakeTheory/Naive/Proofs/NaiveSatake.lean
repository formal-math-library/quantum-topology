import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.Existence.Scalars.SectionScalars
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChartAtlas
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons

/-!
# The naive Satake functor

The geometric Satake equivalence at a point takes a representation of the dual group to a D-module
on the affine Grassmannian.  This D-module is equivariant for the changes of the formal coordinate,
so it spreads along a curve: over a moving point with a formal coordinate, and with a square root of
its differential for the half twist, it is always the same.  The naive Satake functor has these
values over one moving point, and it is a map of families for all tuples of points.

## Main definitions

* `SatakeTheory.IsSatakeEquivalence`: the geometric Satake equivalence at a point.
* `SatakeTheory.IsLoopCrystal`: the crystal on the loop group of an object of the Satake category.
* `SatakeTheory.IsSpread`: the half-twisted sheaf over one moving point that a crystal on the loop
  group spreads to.
* `SatakeTheory.IsNaiveSatake`: **the naive Satake functor**.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsSatake LanglandsTheory SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory HasDerivedCategory.standard

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [HopfAlgebra k A]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The geometric Satake equivalence at a point**: an equivalence of the representations of the
dual group with the Satake category, monoidal for the convolution, that takes the irreducible
representation of highest weight `l` to the intersection cohomology of the orbit of `l`.

See more: zhu-intro-affine-grassmannians p.69 -/
structure IsSatakeEquivalence (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)
    (Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)) [MonoidalCategory (ρ.SatakeCategory P)]
    (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) [C.Monoidal] : Prop where
  /-- The tensor product is the convolution. -/
  isConvolutionProduct : ρ.IsConvolutionProduct P fun M N => M ⊗ N
  /-- It is an equivalence of categories. -/
  isEquivalence : C.IsEquivalence
  /-- It takes irreducible representations to the intersection cohomology of the orbits. -/
  isIntersectionCohomologySystem (l : Module.Dual ℤ Λ) (V : FDComod.{u, u} k A) : Simple V →
    Pd.IsHighestWeight V l → ρ.IsIntersectionCohomologySystem P l.toAddMonoidHom (C.obj V)

/-- Comparisons of the derived categories of D-modules with crystals on all smooth schemes, which
are compatible with inverse images, external products and scalars. -/
structure AreMonoidalComparisons (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (CrystalPoint.schemePrestack Y.obj)) : Prop
    extends HeckeSlices.AreComparisons.{u + 1, u} E where
  keepsExternalProducts : KeepsExternalProducts.{u + 1, u} E
  map_smul (Y : (smoothSeparatedFiniteType k).FullSubcategory) (K : DerivedCategory (DModule Y.obj))
    (c : k) : (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)

/-- `N` is the crystal on pairs of bundles on a formal disc with an isomorphism off its centre, that
the object `M` of the Satake category gives.  The disc has no preferred coordinate: `N` is
equivariant for the changes of the coordinate. -/
def IsLoopCrystal {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H Λ}
    (M : ρ.SatakeCategory P) (N : Crystals (loopPrestack k H (Fin 2))) : Prop :=
  ∃ (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (CrystalPoint.schemePrestack Y.obj))
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      fun _ _ => isSatakeModule_pushforward ρ hH),
    AreMonoidalComparisons E ∧ L.crystal = levelCrystal ρ P E ∧
      Nonempty (N ≅ (L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj M)

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (θ : CanonicalSquareRoot X.hom)

/-- `G` is the half-twisted sheaf over one moving point of the curve that the crystal `N` on pairs
of bundles on a formal disc spreads to: where the disc of the point has a coordinate and a generator
of the square root `θ` of the canonical bundle, it is the pullback of `N`. -/
def IsSpread (N : Crystals (loopPrestack k H (Fin 2)))
    (G : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))) : Prop :=
  haveI := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  ∃ (ι : Type) (C : ι → HalfFormChart θ) (hC : ∀ x, ∃ i, x ∈ (C i).domain) (F : AdjointForm k H)
    (i : (stepSheaf hH (.ofCharts C hC) F (leftFibrations_chains hH).1).obj N ≅ G),
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom

/-- **The naive Satake functor** on a smooth projective curve, for a square root `θ` of its
canonical bundle: the predicate that a map of families over the operators of the factorisation
operad, from the sheaves on the spaces of bundles of `pt/Ǧ` to the half-twisted crystals on the
local Hecke spaces, is the one that the geometric Satake equivalence gives.

It is the identity on the crystals on tuples, carries the values of the operations to their values
and preserves colimits.  Over one moving point it takes a representation of `Ǧ` to the sheaf that
spreads its image under the geometric Satake equivalence at a point along the curve.  The affine
Grassmannian is there the space of lattices in a faithful self-dual representation `ρ` of the group.

The source fixes the square root `θ`, and the half twist needs it: over the orbit of a cocharacter
`l` on which the sum of the positive roots is odd, the square roots of the relative determinant are
those of the canonical line of the point.  Nothing else is a choice: the functor is unique up to
natural equivalence over the operators (`SatakeTheory.existsUnique_isNaiveSatake`).

See more: gaitsgory-outline-gl2 p.35 ; gaitsgory-outline-gl2 p.37 ; zhu-intro-affine-grassmannians p.81
-/
def IsNaiveSatake (P : HopfAlgebra.BorelTorus k H Λ)
    (Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)) {W : Prestack k}
    (η : classifyingPoints k A ⟶ W.obj)
    (S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})) : Prop :=
  PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X) S ∧
    IsIdentityOnTuples S ∧
    ∃ (ρ : MatrixRealisation k H) (_ : MonoidalCategory (ρ.SatakeCategory P))
      (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) (_ : C.Monoidal),
      IsSelfDual ρ ∧ (∃ j : Fin ρ.count, ∀ i, i = j) ∧ IsSatakeEquivalence ρ P Pd C ∧
      ∀ V v, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
        ∃ N, IsLoopCrystal hH (C.obj V) N ∧
          IsSpread hH θ N ((mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v))

end SatakeTheory

end
