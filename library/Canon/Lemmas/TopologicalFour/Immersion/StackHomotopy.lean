/-
Small supported homotopies follow one another.
-/
import Canon.Lemmas.TopologicalFour.Immersion.SupportedHomotopy

/-!
# Composing small supported homotopies

A small homotopy of `f` followed by a small homotopy of its end is a small homotopy of `f`: both
are stationary outside `[0, 1]`, so running them at triple speed, one after the other, gives a
smooth homotopy.

## Main results

* `TopologicalFour.IsSupportedHomotopy.exists_trans`: the composition.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A small homotopy of `f` followed by one of its end. -/
theorem IsSupportedHomotopy.exists_trans {O : Set (A × M)} {S : Set A} {f : A → M}
    {H H' : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H)
    (hH' : IsSupportedHomotopy IA IM O S (fun x => H (1, x)) H') :
    ∃ G : ℝ × A → M, IsSupportedHomotopy IA IM O S f G ∧ ∀ x, G (1, x) = H' (1, x) := by
  classical
  set G : ℝ × A → M := fun q => if q.1 < 1 / 2 then H (3 * q.1, q.2) else H' (3 * q.1 - 2, q.2)
  have hl : ∀ q : ℝ × A, q.1 < 2 / 3 → G q = H (3 * q.1, q.2) := by
    intro q hq
    by_cases h : q.1 < 1 / 2
    · exact if_pos h
    · rw [show G q = H' (3 * q.1 - 2, q.2) from if_neg h, hH'.eq_start _ (by linarith),
        hH.eq_end (3 * q.1) (by linarith)]
  have hr : ∀ q : ℝ × A, 1 / 3 < q.1 → G q = H' (3 * q.1 - 2, q.2) := by
    intro q hq
    by_cases h : q.1 < 1 / 2
    · rw [show G q = H (3 * q.1, q.2) from if_pos h, hH'.eq_start _ (by linarith),
        hH.eq_end (3 * q.1) (by linarith)]
    · exact if_neg h
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 3 * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have h32 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 3 * t - 2 :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  refine ⟨G, ⟨fun q => ?_, fun t ht x => ?_, fun t ht x => ?_, fun t x hx => ?_, fun t x => ?_⟩,
    fun x => ?_⟩
  · by_cases h : q.1 < 2 / 3
    · exact (hH.contMDiff.comp ((h3.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
        |>.congr_of_eventuallyEq
          (((isOpen_Iio (a := (2 / 3 : ℝ))).preimage continuous_fst).mem_nhds h |>
            Filter.eventually_of_mem <| hl)
    · exact (hH'.contMDiff.comp ((h32.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
        |>.congr_of_eventuallyEq
          (((isOpen_Ioi (a := (1 / 3 : ℝ))).preimage continuous_fst).mem_nhds
              (show q.1 ∈ Ioi (1 / 3 : ℝ) from mem_Ioi.2 (by linarith)) |>
            Filter.eventually_of_mem <| hr)
  · rw [hl (t, x) (show t < 2 / 3 by linarith), hH.eq_start _ (by linarith)]
  · rw [hr (t, x) (show 1 / 3 < t by linarith), hr (1, x) (show (1 : ℝ) / 3 < 1 by norm_num),
      hH'.eq_end _ (show (1 : ℝ) ≤ 3 * t - 2 by linarith),
      hH'.eq_end (3 * 1 - 2) (by norm_num)]
  · simp only [G]
    split_ifs
    · exact hH.eq_off _ x hx
    · exact (hH'.eq_off _ x hx).trans (hH.eq_off 1 x hx)
  · simp only [G]
    split_ifs
    exacts [hH.graph_mem _ x, hH'.graph_mem _ x]
  · rw [hr (1, x) (show (1 : ℝ) / 3 < 1 by norm_num)]
    norm_num

end TopologicalFour
