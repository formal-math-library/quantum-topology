import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Families of closed curves near a link

A smooth family of periodic curves which at one time is a link is a link at all nearby times.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A function of period one takes at the fractional part the value at the number. -/
lemma periodic_one_fract {α : Type*} {f : ℝ → α} (hf : Periodic f 1) (s : ℝ) :
    f (Int.fract s) = f s := by
  have h := hf.sub_int_mul_eq ⌊s⌋ (x := s)
  rwa [mul_one] at h

/-- The velocity of a periodic curve is periodic. -/
lemma periodic_one_deriv {f : ℝ → Space} (hf : Periodic f 1) : Periodic (deriv f) 1 := fun s => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · s) (funext hf)

/-- Curves of a smooth periodic family that form a link at time `u₀` are embedded and disjoint
at all nearby times. -/
theorem Link.eventually_eq_imp_of_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : Link) {H : Fin L.numComponents → P → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hper : ∀ i u, Periodic (H i u) 1) {u₀ : P}
    (hH0 : ∀ i, H i u₀ = L.curve i) :
    ∀ᶠ u in 𝓝 u₀, ∀ i j s t, H i u s = H j u t → i = j ∧ ∃ k : ℤ, t = s + k := by
  have key : ∀ᶠ u in 𝓝 u₀, ∀ i j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      H i u w.1 = H j u w.2 → i = j ∧ ∃ k : ℤ, w.2 = w.1 + k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w _ => ?_
    by_cases heq : L.curve i w.1 = L.curve j w.2
    · obtain ⟨rfl, k, hk⟩ := L.eq_imp i j w.1 w.2 heq
      have hp : ∀ᶠ z : P × ℝ in 𝓝 (u₀, w.1),
          0 < ⟪deriv (L.curve i) w.1, deriv (H i z.1) z.2⟫ :=
        (continuous_const.inner (continuous_deriv_family (hH i))).continuousAt.eventually
          (lt_mem_nhds (by
            simp only [hH0]
            exact real_inner_self_pos.2 (L.deriv_ne_zero i w.1)))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hp
      have hnear : ∀ᶠ a : P × ℝ × ℝ in 𝓝 (u₀, w),
          dist a.1 u₀ < ε ∧ dist a.2.1 w.1 < ε ∧ dist (a.2.2 - k) w.1 < ε := by
        have e : ∀ f : P × ℝ × ℝ → ℝ, Continuous f → ∀ b, f (u₀, w) = b →
            ∀ᶠ a in 𝓝 (u₀, w), dist (f a) b < ε :=
          fun f hf b hb => (hf.tendsto' _ _ hb) (Metric.ball_mem_nhds b hε)
        have eu : ∀ᶠ a : P × ℝ × ℝ in 𝓝 (u₀, w), dist a.1 u₀ < ε :=
          Continuous.tendsto' continuous_fst (u₀, w) u₀ rfl (Metric.ball_mem_nhds u₀ hε)
        exact eu.and ((e _ continuous_snd.fst _ rfl).and
          (e (fun a => a.2.2 - k) (continuous_snd.snd.sub continuous_const) _
            (by simp only; rw [hk]; ring)))
      filter_upwards [hnear] with a ha heq'
      refine ⟨rfl, k, ?_⟩
      have hd : ∀ t, HasDerivAt (H i a.1) (deriv (H i a.1) t) t := fun t =>
        (((hH i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
      have hm : StrictMonoOn (fun t => ⟪deriv (L.curve i) w.1, H i a.1 t⟫)
          (Metric.ball w.1 ε) := by
        refine strictMonoOn_of_deriv_pos (convex_ball _ _) (continuous_const.inner
          ((hH i).continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
          fun t ht => ?_
        have := (innerSL ℝ (deriv (L.curve i) w.1)).hasFDerivAt.comp_hasDerivAt t (hd t)
        rw [show deriv (fun t => ⟪deriv (L.curve i) w.1, H i a.1 t⟫) t = _ from this.deriv]
        exact hball (y := (a.1, t)) (max_lt ha.1 (Metric.mem_ball.1 (interior_subset ht)))
      have := hm.injOn (x₁ := a.2.1) ha.2.1 (x₂ := a.2.2 - k) ha.2.2 (by
        rw [heq']
        have := (hper i a.1).sub_int_mul_eq k (x := a.2.2)
        rw [mul_one] at this
        rw [this])
      rw [this]; ring
    · have hne : ∀ᶠ a : P × ℝ × ℝ in 𝓝 (u₀, w), H i a.1 a.2.1 ≠ H j a.1 a.2.2 := by
        have hcont : ∀ l, Continuous (uncurry (H l)) := fun l => (hH l).continuous
        exact (isOpen_ne_fun ((hcont i).comp (continuous_fst.prodMk continuous_snd.fst))
          ((hcont j).comp (continuous_fst.prodMk continuous_snd.snd))).mem_nhds
          (show H i u₀ w.1 ≠ H j u₀ w.2 by rw [hH0, hH0]; exact heq)
      filter_upwards [hne] with a ha h' using absurd h' ha
  filter_upwards [key] with u hu i j s t hst
  obtain ⟨rfl, k, hk⟩ := hu i j (Int.fract s, Int.fract t)
    ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩
    (by rw [periodic_one_fract (hper i u), periodic_one_fract (hper j u)]; exact hst)
  refine ⟨rfl, k + ⌊t⌋ - ⌊s⌋, ?_⟩
  simp only [Int.fract] at hk
  push_cast
  linarith

end Canon
