/-
A small perturbation of periodic functions in general position does not add maxima.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact

/-!
# Maxima of a family of periodic functions

Let the functions `f i u : ℝ → ℝ` be periodic of period one with second derivatives depending
continuously on the time `u`, and let `f i 0` have only nondegenerate critical points. For small `u`
there are no more nondegenerate maxima in a period than at `u = 0`.

* `QuiverSeries.maxParams`: the parameters of the maxima in one period.
* `QuiverSeries.eventually_encard_maxParams_le`: the bound.
-/

open Set Filter Topology
open scoped ContDiff

namespace QuiverSeries

variable {ι : Type*} [Finite ι]

/-- The parameters in `[0, 1)` of the nondegenerate maxima of a family of functions. -/
def maxParams (g : ι → ℝ → ℝ) : Set (ι × ℝ) :=
  {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ deriv (g p.1) p.2 = 0 ∧ deriv (deriv (g p.1)) p.2 < 0}

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {g : ℝ → ℝ} {c : ℝ} (h : Function.Periodic g c) :
    Function.Periodic (deriv g) c := fun t => by
  rw [← deriv_comp_add_const g c t, show (fun s => g (s + c)) = g from funext h]

omit [Finite ι] in
/-- A derivative in the second variable of a smooth function of two variables is smooth. -/
theorem contDiff_deriv_snd {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (fun t => f (q.1, t)) q.2 := by
  have e : (fun q : ℝ × ℝ => deriv (fun t => f (q.1, t)) q.2) =
      fun q => fderiv ℝ f q (0, 1) := funext fun q => by
    have h2 : HasDerivAt (fun t => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (((h.differentiable (by simp)) (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  rw [e]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **Small perturbations do not add maxima.** -/
theorem eventually_encard_maxParams_le {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hper : ∀ i u t, f i (u, t + 1) = f i (u, t))
    (hmorse : ∀ i t, deriv (fun s => f i (0, s)) t = 0 →
      deriv (deriv fun s => f i (0, s)) t ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (maxParams fun i t => f i (u, t)).encard ≤
      (maxParams fun i t => f i (0, t)).encard := by
  classical
  let D₁ : ι → ℝ × ℝ → ℝ := fun i q => deriv (fun t => f i (q.1, t)) q.2
  let D₂ : ι → ℝ × ℝ → ℝ := fun i q => deriv (fun t => D₁ i (q.1, t)) q.2
  have hD₁ : ∀ i, ContDiff ℝ ∞ (D₁ i) := fun i => contDiff_deriv_snd (hf i)
  have hD₂ : ∀ i, ContDiff ℝ ∞ (D₂ i) := fun i => contDiff_deriv_snd (hD₁ i)
  have hp₁ : ∀ i u, Function.Periodic (fun t => D₁ i (u, t)) 1 := fun i u =>
    periodic_deriv (g := fun t => f i (u, t)) fun t => hper i u t
  have hp₂ : ∀ i u, Function.Periodic (fun t => D₂ i (u, t)) 1 := fun i u =>
    periodic_deriv (g := fun t => D₁ i (u, t)) (hp₁ i u)
  -- a ball around every maximum at the time zero, the same for all translates
  have hr : ∀ i t, ∃ r > (0 : ℝ), D₂ i (0, t) < 0 → ∀ q ∈ Metric.ball ((0 : ℝ), t) r,
      D₂ i q < 0 := by
    intro i t
    by_cases ht : D₂ i (0, t) < 0
    · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
        ((hD₂ i).continuous.continuousAt.eventually_lt_const ht :
          ∀ᶠ q in 𝓝 ((0 : ℝ), t), D₂ i q < 0)
      exact ⟨r, hr, fun _ => hb⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose r hr0 hr using hr
  let O : ι → Set (ℝ × ℝ) := fun i =>
    {q | D₁ i q ≠ 0} ∪ {q | 0 < D₂ i q} ∪
      ⋃ (t : ℝ) (_ : D₁ i (0, t) = 0 ∧ D₂ i (0, t) < 0),
        Metric.ball ((0 : ℝ), t) (r i (Int.fract t))
  have hO : ∀ i, IsOpen (O i) := fun i =>
    ((isOpen_ne_fun (hD₁ i).continuous continuous_const).union
      (isOpen_lt continuous_const (hD₂ i).continuous)).union
      (isOpen_iUnion fun t => isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hcov : ∀ i, ∀ t, ((0 : ℝ), t) ∈ O i := by
    intro i t
    rcases eq_or_ne (D₁ i (0, t)) 0 with h1 | h1
    · rcases (hmorse i t h1).lt_or_gt with h2 | h2
      · exact Or.inr (mem_iUnion₂.2 ⟨t, ⟨h1, h2⟩, Metric.mem_ball_self (hr0 _ _)⟩)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have hsmall : ∀ i, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (u, t) ∈ O i := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => (hO i).mem_nhds (hcov i t)
  filter_upwards [eventually_all.2 hsmall] with u hu
  have hex : ∀ p ∈ maxParams fun i t => f i (u, t), ∃ t, (D₁ p.1 (0, t) = 0 ∧ D₂ p.1 (0, t) < 0) ∧
      (u, p.2) ∈ Metric.ball ((0 : ℝ), t) (r p.1 (Int.fract t)) := by
    rintro ⟨i, s⟩ ⟨hs, h1, h2⟩
    rcases hu i s (Ico_subset_Icc_self hs) with (h | h) | h
    · exact absurd h1 h
    · exact absurd (h.trans h2) (lt_irrefl _)
    · obtain ⟨t, ht, hb⟩ := mem_iUnion₂.1 h
      exact ⟨t, ht, hb⟩
  choose τ hτ hball using hex
  refine Set.encard_le_encard_of_injOn
    (f := fun p => if h : p ∈ maxParams fun i t => f i (u, t) then (p.1, Int.fract (τ p h)) else p)
    (fun p hp => ?_) fun p hp p' hp' e => ?_
  · dsimp only
    rw [dif_pos hp]
    have e : Int.fract (τ p hp) = τ p hp - (⌊τ p hp⌋ : ℤ) * 1 := by rw [mul_one, Int.fract]
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · show D₁ p.1 (0, Int.fract (τ p hp)) = 0
      rw [e]
      exact ((hp₁ p.1 0).sub_int_mul_eq _).trans (hτ p hp).1
    · show D₂ p.1 (0, Int.fract (τ p hp)) < 0
      rw [e]
      exact ((hp₂ p.1 0).sub_int_mul_eq _).trans_lt (hτ p hp).2
  · dsimp only at e
    rw [dif_pos hp, dif_pos hp'] at e
    obtain ⟨i, s⟩ := p
    obtain ⟨i', s'⟩ := p'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hfr⟩ := e
    set t := τ (i, s) hp
    set t' := τ (i, s') hp'
    set ρ := r i (Int.fract t)
    -- carry both parameters into the ball around the representative in the period
    have hmem : ∀ x t₀ : ℝ, (u, x) ∈ Metric.ball ((0 : ℝ), t₀) ρ →
        (u, x - ⌊t₀⌋) ∈ Metric.ball ((0 : ℝ), Int.fract t₀) ρ := by
      intro x t₀ hx
      simp only [Metric.mem_ball, Prod.dist_eq, Int.fract, dist_sub_right] at hx ⊢
      exact hx
    have hb : (u, s - ⌊t⌋) ∈ Metric.ball ((0 : ℝ), Int.fract t) ρ := hmem _ _ (hball (i, s) hp)
    have hb' : (u, s' - ⌊t'⌋) ∈ Metric.ball ((0 : ℝ), Int.fract t) ρ := by
      have h := hmem s' t' (by rw [show ρ = r i (Int.fract t') by rw [← hfr]]; exact hball _ hp')
      rwa [← hfr] at h
    have hneg : D₂ i (0, Int.fract t) < 0 := by
      rw [show Int.fract t = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one, Int.fract]]
      exact ((hp₂ i 0).sub_int_mul_eq _).trans_lt (hτ (i, s) hp).2
    have hconv : Convex ℝ {x : ℝ | (u, x) ∈ Metric.ball ((0 : ℝ), Int.fract t) ρ} := by
      intro x hx y hy a b ha hb hab
      have := convex_ball ((0 : ℝ), Int.fract t) ρ hx hy ha hb hab
      simpa [← add_mul, hab] using this
    have hanti : StrictAntiOn (fun x => D₁ i (u, x))
        {x : ℝ | (u, x) ∈ Metric.ball ((0 : ℝ), Int.fract t) ρ} :=
      strictAntiOn_of_deriv_neg hconv
        ((hD₁ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun x hx => hr i (Int.fract t) hneg (u, x)
          (interior_subset (s := {x : ℝ | (u, x) ∈ Metric.ball ((0 : ℝ), Int.fract t) ρ}) hx)
    have e0 : D₁ i (u, s - ⌊t⌋) = D₁ i (u, s' - ⌊t'⌋) := by
      have h1 := (hp₁ i u).sub_int_mul_eq (x := s) ⌊t⌋
      have h2 := (hp₁ i u).sub_int_mul_eq (x := s') ⌊t'⌋
      simp only [mul_one] at h1 h2
      exact h1.trans (hp.2.1.trans (hp'.2.1.symm.trans h2.symm))
    have hx : s - ⌊t⌋ = s' - ⌊t'⌋ := hanti.injOn hb hb' e0
    have hss : Int.fract s = Int.fract s' := by
      rw [← Int.fract_sub_intCast s ⌊t⌋, hx, Int.fract_sub_intCast]
    rw [Int.fract_eq_self.2 hp.1, Int.fract_eq_self.2 hp'.1] at hss
    exact Prod.ext rfl hss

end QuiverSeries
