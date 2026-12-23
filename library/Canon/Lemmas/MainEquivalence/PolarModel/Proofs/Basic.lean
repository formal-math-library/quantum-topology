import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel

/-!
# Local systems as a zero locus over smooth perfect stacks

The stacks of bundles, of bundles with a polar part and of bundles with a connection with poles, all
over the bundles met by the framed families of one twist, are smooth perfect Artin stacks, and local
systems for a connected reductive group are affine over the last one.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.MainEquivalence.exists_polarModel`: the three stacks.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet InfinityCat
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The stacks of bundles, with a polar part and with a connection with poles** are smooth and
perfect, and local systems are affine over the last one. -/
theorem exists_polarModel [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (P : PoleChart X) (_ : P.IsAdapted) (ι : Type (u + 1))
      (u : ι → (P.bundleStack BG).points _⦋0⦌) (h : P.MeetsLocalSystems BG u),
      (IsPerfectArtinStack (P.openBundles BG u) ∧ IsSmoothStack (P.openBundles BG u)) ∧
      (IsPerfectArtinStack (P.openPolar BG u) ∧ IsSmoothStack (P.openPolar BG u) ∧
        IsAffineMorphism (Hom.points (P.openForget BG u))) ∧
      IsPerfectArtinStack (P.openPole BG u) ∧ IsSmoothStack (P.openPole BG u) ∧
        IsAffineMorphism (Hom.points (toOpenPole h)) ∧
        ∃ y : DiscretePoint (P.openPole BG u).proj, Algebra.Smooth k y.R ∧
          IsSmoothAtlas (P.openPole BG u) (fun _ : PUnit.{u + 2} => y.pt) ∧
          ∀ z : (P.openPole BG u).points _⦋0⦌,
            ∃ (z' : (P.openPole BG u).points _⦋0⦌) (c : SSet.Edge z z'),
              (P.openPole BG u).proj.app _ c.edge ∈ etaleCoverings k ∧
                Nonempty (SSet.Edge y.pt z') := by
  obtain ⟨P, hP, ι, u, h, hB, ⟨hU, hUs⟩, ⟨hV, hVs⟩, hpolar, hpole, hy⟩ :=
    exists_poleModel (X := X) hG hη
  exact ⟨P, hP, ι, u, h, hB, ⟨hV, hVs, hpolar⟩, hU, hUs,
    isAffineMorphism_toOpenPole h (PoleChart.isEquivalence_toZeroLocus hη hP) hpolar hpole, hy⟩

end SatakeTheory.MainEquivalence

end
