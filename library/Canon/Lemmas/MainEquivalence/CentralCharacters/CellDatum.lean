import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.MainEquivalence.LocalSystemType

/-!
# Cell data for the types of local systems

## Main results

* `SatakeTheory.MainEquivalence.exists_isCellDatumOf`: a Borel subgroup with a maximal torus in a
  connected reductive group has a cell datum.
-/

universe u

open HopfAlgebra

namespace SatakeTheory.MainEquivalence

/-- A Borel subgroup with a maximal torus in a connected reductive group has a cell datum. -/
theorem exists_isCellDatumOf {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H) (P : BorelTorus k H Λ) :
    ∃ (J : Type u) (_ : Finite J) (C : CellDatum k H J Λ (Λ →+ ℤ)) (b : C.P.Base),
      IsCellDatumOf P C b := by
  obtain ⟨J, hJ, C, b, -, h₁, -, -, h₂, h₃, h₄, -, -, h₅, h₆⟩ := P.exists_cellDatum hH
  exact ⟨J, hJ, C, b, h₁, h₂, h₃, h₄, h₅, h₆⟩

end SatakeTheory.MainEquivalence
