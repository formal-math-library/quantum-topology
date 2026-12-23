import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Levi subgroups are reductive

The centraliser of a cocharacter of a maximal torus of a connected reductive group is reductive.

## Main results

* `MainEquivalence.isReductive_levi`
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Levi subgroups are reductive.** -/
theorem isReductive_levi (hH : IsReductive k H) (P : BorelTorus k H X) (l : X →+ ℤ) :
    IsReductive k (H ⧸ fixedIdeal (innerAction P.torus) l) := by
  obtain ⟨_, _, _, _, F, -⟩ := exists_leviDecomposition hH P l
  exact isReductive_fixed F l

end MainEquivalence
