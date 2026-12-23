/-
Montel's theorem on a disc, for sequences.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Bounded sequences of holomorphic functions on a disc

Finitely many bounded sequences of holomorphic functions on a disc have, on each smaller closed
disc, uniformly convergent subsequences with common indices and holomorphic limits: their limits
along an ultrafilter are reached by a subsequence.

## Main results

* `StableMappingClass.Moduli.exists_common_subseq`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

/-- **Montel's theorem on a disc**, for finitely many sequences. -/
theorem exists_common_subseq {ι : Type*} [Finite ι] {c : ℂ} {ρ r M : ℝ} {f : ℕ → ι → ℂ → ℂ}
    (hr : r < ρ) (hf : ∀ n i, DifferentiableOn ℂ (f n i) (ball c ρ))
    (hM : ∀ n i, ∀ z ∈ ball c ρ, ‖f n i z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ι → ℂ → ℂ), StrictMono σ ∧
      ∀ i, DifferentiableOn ℂ (g i) (ball c r) ∧ ContinuousOn (g i) (closedBall c r) ∧
        TendstoUniformlyOn (fun n => f (σ n) i) (g i) atTop (closedBall c r) := by
  let u : Ultrafilter ℕ := hyperfilter ℕ
  choose g hgd hg using fun i => exists_limit_of_bounded u (G := fun n => f n i)
    (Eventually.of_forall fun n => ⟨hf n i, hM n i⟩)
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hev : ∀ n : ℕ, ∃ᶠ a in atTop, ∀ i, ∀ z ∈ closedBall c r,
      dist (g i z) (f a i z) < 1 / (n + 1 : ℝ) := fun n =>
    (eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1
      (hg i r hr (fun _ => id) (Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun a z _ => by simpa using hε)) _
      Nat.one_div_pos_of_nat).frequently.filter_mono hu
  obtain ⟨σ, hσ, hclose⟩ := extraction_forall_of_frequently hev
  refine ⟨σ, g, hσ, fun i => ⟨(hgd i).mono (ball_subset_ball hr.le),
    (hgd i).continuousOn.mono (closedBall_subset_ball hr),
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  exact fun z hz => (hclose n i z hz).trans hn

end StableMappingClass.Moduli
