import Canon.Lemmas.StableHomotopy.LevelBack
import Canon.Lemmas.StableHomotopy.StabilisationInverse

/-!
# Adding a fixed vector to the frames is a weak equivalence

When `Γ` acts on `ℝ^{n+1}` through `diag(1, ρ)`, the stabilisation of the Thom spectra of the
complements of frames of `n` vectors to those of frames of `n + 1` vectors over the same space is
a weak equivalence: one level up it has the inverse `StiefelThom.absorbFirst`.

## Main statements

* `StiefelThom.weakEquivalences_spectrumStab_id`.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

variable {Γ : Type} [Group Γ] {n : ℕ} {P : Type} [TopologicalSpace P] [MulAction Γ P]
  {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ}

/-- The stabilisation over the identity of a space, for a group fixing the new vector, is a weak
equivalence. -/
theorem weakEquivalences_spectrumStab_id
    (hρ : ∀ γ, (ρ₁ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) :
    SequentialSpectrum.weakEquivalences
      (spectrumStab (φ := MonoidHom.id Γ) hρ (f := (id : P → P)) (fun _ _ => rfl) continuous_id
        true) := by
  refine SequentialSpectrum.weakEquivalences_of_levelBack (fun _ => absorbFirst hρ)
    (fun q => ?_) (fun q t x => absorbFirst_stab hρ t x) fun q => ?_
  · rintro ⟨t, z⟩ (h | h | h)
    · exact absorbFirst_end hρ (Or.inl h) z
    · exact absorbFirst_end hρ (Or.inr h) z
    · obtain rfl : z = Space.base ρ₁ := h
      exact absorbFirst_base hρ t
  · refine ⟨{
      toFun := fun p => absorbHomotopy hρ ((p.1, p.2.1), p.2.2)
      continuous_toFun := (absorbHomotopy hρ).continuous.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      map_zero_left := fun p => absorbHomotopy_zero hρ p.1 p.2
      map_one_left := fun p => absorbHomotopy_one hρ p.1 p.2
      prop' := ?_ }⟩
    rintro s ⟨t, z⟩ hz
    exact (absorbHomotopy_fix hρ s t z hz).trans
      ((absorbHomotopy_zero hρ t z).symm.trans (absorbHomotopy_fix hρ 0 t z hz)).symm

end StiefelThom
