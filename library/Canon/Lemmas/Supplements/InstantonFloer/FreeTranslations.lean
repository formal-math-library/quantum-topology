/-
The translations in time act freely on the trajectories of a marked bifold which are not constant.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlow

/-!
# Translations act freely on trajectories

A trajectory of the perturbed Chern-Simons functional converges to its ends.  So a translation in
time which is not trivial fixes only the constant ones.

## Main result

* `Supplements.InstantonFloer.injective_comp_add`: **the translations act freely**.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace Supplements.InstantonFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {π : Perturbation A U w}
  {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A}
  {B : ℝ → FrameOneForm A}

/-- A trajectory with a period is constant. -/
theorem eq_const_of_periodic (hα : P.IsConnection α) (h : IsFlowLine g π L α β B) {s : ℝ}
    (hs : 0 < s) (hB : Function.Periodic B s) : B = fun _ => α := by
  funext t i p
  by_cases hp : p ∈ A.domain i
  · funext μ
    have h1 : Tendsto (fun n : ℕ => t - n * s) atTop atBot :=
      tendsto_atBot_add_const_left _ t (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hs))
    have h2 := (tendsto_of_isExpSmall h.2.2.2.1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hp μ).comp
      h1
    refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h2)
    show B t i p μ - α i p μ = B (t - n * s) i p μ - α i p μ
    rw [hB.sub_nat_mul_eq]
  · rw [(h.1 t).2.1 i p hp, hα.2.1 i p hp]

/-- **The translations in time act freely** on the trajectories which are not constant. -/
theorem injective_comp_add (hα : P.IsConnection α) (h : IsFlowLine g π L α β B)
    (hB : B ≠ fun _ => α) : Function.Injective fun s : ℝ => fun t => B (t + s) := by
  have key {r s : ℝ} (hrs : r < s) : (fun t => B (t + r)) ≠ fun t => B (t + s) := fun e =>
    hB (eq_const_of_periodic hα h (sub_pos.2 hrs) fun t => by
      have := congrFun e (t - r)
      simp only [sub_add_cancel] at this
      rw [this]
      congr 1
      ring)
  intro r s e
  rcases lt_trichotomy r s with hrs | hrs | hrs
  exacts [(key hrs e).elim, hrs, (key hrs e.symm).elim]

end Supplements.InstantonFloer

end
