import Canon.Lemmas.StableHomotopy.StabilisationEquivalence
import Canon.Lemmas.StableHomotopy.ThomSphere

/-!
# The Madsen–Tillmann spectra of a trivial group are sphere spectra

A trivial group fixes every vector, so that adding a fixed vector to the frames takes the spectrum
`Σᵏ MTH` of a trivial group `H` over `O(k)` to that over `O(k + 1)` by a weak equivalence.  From
`k = 0`, where it is the suspension spectrum of a contractible space with a base point added, all
of them are isomorphic to the sphere spectrum in the homotopy category of spectra.
-/

open CategoryTheory Matrix

namespace Supplements.TheorySpaces

/-- The Thom spectrum of the complements of frames of `k` vectors over a contractible space with an
action of a trivial group is isomorphic to the sphere spectrum in the homotopy category. -/
theorem nonempty_spectrum_iso_sphereSpectrum {H P : Type} [Group H] [Subsingleton H]
    [TopologicalSpace P] [ContractibleSpace P] [MulAction H P] {k : ℕ}
    (ρ : H →* orthogonalGroup (Fin k) ℝ) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj (StiefelThom.spectrum ρ P true k) ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  induction k with
  | zero => exact StiefelThom.nonempty_iso_sphereSpectrum ρ true
  | succ k ih =>
    have hρ : ∀ γ, (ρ γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) =
        StiefelThom.succDiag ((1 : H →* orthogonalGroup (Fin k) ℝ) γ) := fun γ => by
      rw [Subsingleton.elim γ 1, map_one, map_one]
      exact StiefelThom.succDiag_one.symm
    have h := (SequentialSpectrum.weakEquivalences_iff_isIso _).1
      (StiefelThom.weakEquivalences_spectrumStab_id (P := P) hρ)
    exact (ih 1).map fun e => (@asIso _ _ _ _ _ h).symm ≪≫ e

/-- The Madsen–Tillmann spectrum `Σᵏ MTH` of a trivial group `H`, with its homomorphism to `O(k)`,
is isomorphic to the sphere spectrum in the homotopy category of spectra. -/
theorem nonempty_madsenTillmannSuspension_iso_sphereSpectrum {H : Type} [Group H] [Subsingleton H]
    [TopologicalSpace H] {k : ℕ} (ρ : H →ₜ* orthogonalGroup (Fin k) ℝ) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannSuspension ρ) ≅
        SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) :=
  nonempty_spectrum_iso_sphereSpectrum _

end Supplements.TheorySpaces
