/-
Functions of a vacuum.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Functions of a vacuum

Smooth functions of a spinor without zeros and with bounded derivatives, such as its length or the
complex structure given by its field, have bounded derivatives.

## Main result

* `SeibergWitten.MovingField.exists_norm_iteratedFDeriv_le`
-/

open Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {D : ℝ} {U : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ}

/-- A vacuum has no zeros. -/
theorem IsVacuumOn.ne_zero (h : IsVacuumOn D U s t) {p : ℂ × ℂ} (hp : p ∈ U) :
    (s p, t p) ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  have h3 := h.one_le p hp
  simp only [show s p = 0 from h1, show t p = 0 from h2] at h3
  norm_num at h3

/-- **Functions of a vacuum** have bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℂ × ℂ → E} (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) (D : ℝ) : ∃ C : ℝ, ∀ {U : Set (ℂ × ℂ)}
      {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → ContDiffOn ℝ ∞ (fun q => ψ (s q, t q)) U ∧
        ∀ p ∈ U, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (fun q => ψ (s q, t q)) p‖ ≤ C := by
  have hO : IsOpen ({0}ᶜ : Set (ℂ × ℂ)) := isOpen_compl_singleton
  let K : Set (ℂ × ℂ) := closedBall 0 D ∩ {z | 1 ≤ D * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)}
  have hK : IsCompact K := (isCompact_closedBall 0 D).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hK0 : K ⊆ {0}ᶜ := by
    rintro z ⟨-, hz⟩ rfl
    norm_num at hz
  have h1 (i : ℕ) : ∃ C, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i ψ {0}ᶜ z‖ ≤ C :=
    hK.exists_bound_of_continuousOn ((hψ.continuousOn_iteratedFDerivWithin (by
      exact_mod_cast le_top) hO.uniqueDiffOn).mono hK0)
  choose C hC using h1
  refine ⟨6 * (∑ i ∈ Finset.range 4, |C i|) * (max D 1) ^ 3, fun {U s t} h => ?_⟩
  have hs : ContDiffOn ℝ ∞ (fun q => (s q, t q)) U := h.contDiffOn_fst.prodMk h.contDiffOn_snd
  have hm : MapsTo (fun q => (s q, t q)) U {0}ᶜ := fun p hp => h.ne_zero hp
  have hf (n : ℕ) (hn : n ≤ 3) (p : ℂ × ℂ) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ n (fun q => (s q, t q)) p‖ ≤ D := by
    rw [iteratedFDeriv_prodMk (h.contDiffOn_fst.contDiffAt (h.isOpen.mem_nhds hp))
      (h.contDiffOn_snd.contDiffAt (h.isOpen.mem_nhds hp)) (by exact_mod_cast le_top),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le (h.norm_iteratedFDeriv_le p hp n hn).1 (h.norm_iteratedFDeriv_le p hp n hn).2
  refine ⟨hψ.comp hs hm, fun p hp n hn => ?_⟩
  have hpK : (s p, t p) ∈ K := ⟨by simpa using hf 0 (by norm_num) p hp, h.one_le p hp⟩
  have h2 := norm_iteratedFDerivWithin_comp_le (N := ∞) (n := n) hψ hs (by exact_mod_cast le_top)
    hO.uniqueDiffOn h.isOpen.uniqueDiffOn hm hp (C := ∑ i ∈ Finset.range 4, |C i|) (D := max D 1)
    (fun i hi => ?_) fun i hi hin => ?_
  · rw [iteratedFDerivWithin_of_isOpen n h.isOpen hp] at h2
    refine h2.trans ?_
    have h3 : n.factorial ≤ 6 := (Nat.factorial_le hn).trans (by decide)
    have h4 : (1 : ℝ) ≤ max D 1 := le_max_right _ _
    gcongr
    exact_mod_cast h3
  · exact (hC i _ hpK).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by lia))))
  · rw [iteratedFDerivWithin_of_isOpen i h.isOpen hp]
    exact (hf i (hin.trans hn) p hp).trans ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _)
      (by lia)))

end SeibergWitten.MovingField
