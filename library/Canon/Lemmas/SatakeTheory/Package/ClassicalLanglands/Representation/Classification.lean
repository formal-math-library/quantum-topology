import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine

/-!
# Representations by highest weights

For a connected reductive group in characteristic zero with a Borel subgroup and a maximal torus
that has a root decomposition, irreducible representations correspond to dominant characters
through their highest weights, and the matrix coefficients of one representation for each
dominant character decompose the functions.

## Main results

* `HopfAlgebra.BorelTorus.exists_simple_isHighestWeight`: every dominant character occurs.
-/

noncomputable section

open CategoryTheory RootPairing Set

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type v}
  [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  (F : RootDecomposition P.torus R)

include F

/-- Every dominant character is the highest weight of an irreducible representation. -/
theorem exists_simple_isHighestWeight {μ : X} (hμ : P.IsDominantWeight μ) :
    ∃ V : FDComod k H, Simple V ∧ P.IsHighestWeight V μ := by
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, hpos, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨V, hV, v, hv, hv0⟩ :=
    TriangularFrame.exists_simple_of_dominant (F := T) ((isDominantWeight_iff hb hpos).1 hμ)
  exact ⟨V, hV, (isHighestWeight_iff hT).2 ⟨v, hv, hv0⟩⟩

end SatakePackage.HopfAlgebra.BorelTorus
