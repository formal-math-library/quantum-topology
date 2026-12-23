/-
A bordered equation whose operator moves keeps the solutions of the datum it moves from.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier

/-!
# Bordered equations near a datum

Let operators `A x` tend to `A₀` as maps from the order one to the order zero, uniformly in the
time, and the terms, columns and rows of a border tend to those of `A₀`, whose bordered equation
has a solution operator.  The operators are far apart on order zero, but a solution with data in
the order one lies in it.  So where this gain has one constant, the difference is a small right
hand side and the solutions of nearby bordered equations are near those at `A₀`, relative to the
data in the order one: in particular only zero solves for zero data.

* `FarTopology.InstantonClosed.Cylinder.eventually_norm_bordered_sub_le`: the estimate.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {X S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H} {R : H →L[ℝ] H} {l : Filter X}
  {A : X → ℝ → S →ₗ[ℝ] H} {B : X → ℝ →ᵇ (H →L[ℝ] H)} {A₀ : ℝ → S →ₗ[ℝ] H}
  {B₀ : ℝ →ᵇ (H →L[ℝ] H)} {Ψ : X → P →L[ℝ] ℝ →ᵇ H} {Ψ₀ : P →L[ℝ] ℝ →ᵇ H}
  {Q : X → (ℝ →ᵇ H) →L[ℝ] Y} {Q₀ : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}

/-- A change bounded by a small multiple of itself and of the data is small against the data. -/
private theorem le_mul_of_le_small {r a b c d s u f η ε : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hη : 0 ≤ η) (hf : f ≤ s) (hs : 0 ≤ s)
    (hu : u ≤ d + b * s) (hle : d ≤ r * (η * (a * u + c * f)))
    (h₁ : η * (r * (a * (1 + b) + c) + 1) ≤ 1 / 2)
    (h₂ : η * (r * (a * (1 + b) + c) + 1) ≤ ε / 2) : d ≤ ε * s := by
  have h3 : a * u + c * f ≤ (a * (1 + b) + c) * (d + s) := by
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hf hc, mul_nonneg ha hs,
      mul_nonneg hc hd, mul_nonneg (mul_nonneg ha hb) hd]
  have h4 : d ≤ η * (r * (a * (1 + b) + c) + 1) * (d + s) :=
    hle.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hη) hr).trans
      (by nlinarith [mul_nonneg hη (add_nonneg hd hs)]))
  nlinarith [mul_le_mul_of_nonneg_right h₁ hd, mul_le_mul_of_nonneg_right h₂ hs]

/-- **Solutions of nearby bordered equations** are near those of the datum, relative to the data in
the order one. -/
theorem eventually_norm_bordered_sub_le {L₀ : ℝ → H →L[ℝ] H} (hL₀c : Continuous L₀)
    (hL₀ : ∀ t y φ, ⟪L₀ t y, i φ⟫ = ⟪R y, A₀ t φ⟫) {L : X → ℝ → H →L[ℝ] H}
    (hLc : ∀ x, Continuous (L x)) (hL : ∀ x t y φ, ⟪L x t y, i φ⟫ = ⟪R y, A x t φ⟫)
    (hclose : ∀ ε > 0, ∀ᶠ x in l, ∀ t, ‖L x t - L₀ t‖ ≤ ε) (hB : Tendsto B l (𝓝 B₀))
    (hΨ : Tendsto Ψ l (𝓝 Ψ₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    {G₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}
    (hG₀ : ∀ (g v : ℝ →ᵇ H) p y, IsWeakPath i A₀ B₀ ⇑(g - Ψ₀ p) v → Q₀ v + M p = y →
      (v, p) = G₀ (g, y))
    {C : ℝ} (hC : 0 ≤ C)
    (hlift : ∀ᶠ x in l, ∀ (f' v : ℝ →ᵇ H) p,
      IsWeakPath i (A x) (B x) ⇑(mulOp (BoundedContinuousFunction.const ℝ R) f' - Ψ x p) v →
      ∃ v' : ℝ →ᵇ H, (∀ t, R (v' t) = v t) ∧ ‖v'‖ ≤ C * (‖f'‖ + ‖v‖ + ‖p‖))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ (f' v : ℝ →ᵇ H) p y,
      IsWeakPath i (A x) (B x) ⇑(mulOp (BoundedContinuousFunction.const ℝ R) f' - Ψ x p) v →
      Q x v + M p = y →
      ‖(v, p) - G₀ (mulOp (BoundedContinuousFunction.const ℝ R) f', y)‖ ≤
        ε * (‖f'‖ + ‖y‖) := by
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 ≤ r ∧ ‖G₀‖ ≤ r := ⟨‖G₀‖, norm_nonneg _, le_rfl⟩
  set K := r * ((3 + 2 * C) * (1 + r * (‖R‖ + 1)) + C) + 1 with hK
  have hK0 : 0 < K := by positivity
  set η := min (1 / (2 * K)) (ε / (2 * K))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η * K ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * K)) (ε / (2 * K))) hK0.le
    rwa [show 1 / (2 * K) * K = 1 / 2 by field_simp] at this
  have hη₂ : η * K ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * K)) (ε / (2 * K))) hK0.le
    rwa [show ε / (2 * K) * K = ε / 2 by field_simp] at this
  filter_upwards [hlift, hclose η hη, hB.eventually (Metric.closedBall_mem_nhds B₀ hη),
    hΨ.eventually (Metric.closedBall_mem_nhds Ψ₀ hη),
    hQ.eventually (Metric.closedBall_mem_nhds Q₀ hη)] with x hx hLx hBx hΨx hQx f' v p y hv hy
  obtain ⟨v', hv', hv'C⟩ := hx f' v p hv
  obtain ⟨D, hDt, hD⟩ : ∃ D : ℝ →ᵇ (H →L[ℝ] H), (∀ t, D t = L₀ t - L x t) ∧ ‖D‖ ≤ η :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => L₀ t - L x t) (hL₀c.sub (hLc x)) η
        fun t => (norm_sub_rev _ _).trans_le (hLx t),
      fun t => rfl, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hη.le _⟩
  set g := mulOp (BoundedContinuousFunction.const ℝ R) f'
  set g₁ := (Ψ₀ - Ψ x) p + mulOp D v' + mulOp (B₀ - B x) v with hg₁
  set y₁ := (Q₀ - Q x) v with hy₁
  -- the solution solves the equation of the datum with a small change of the data
  have hweak : IsWeakPath i A₀ B₀ ⇑(g + g₁ - Ψ₀ p) v := fun φ t => by
    refine (hv φ t).congr_deriv ?_
    have h1 : (g + g₁ - Ψ₀ p) t = (g - Ψ x p) t + (L₀ t (v' t) - L x t (v' t)) +
        (B₀ t (v t) - B x t (v t)) := by
      simp [hg₁, hDt]
      abel
    rw [h1, inner_add_left, inner_add_left, inner_sub_left (L₀ t (v' t)),
      inner_sub_left (B₀ t (v t)), hL₀, hL, hv' t]
    ring
  have heq : (v, p) - G₀ (g, y) = G₀ (g₁, y₁) := by
    rw [hG₀ (g + g₁) v p (y + y₁) hweak (by rw [hy₁, ← hy, _root_.sub_apply]; abel), ← map_sub]
    simp
  have hu := norm_fst_le (v, p)
  have hu' := norm_snd_le (v, p)
  have hmul : ∀ (m : ℝ →ᵇ (H →L[ℝ] H)) (w : ℝ →ᵇ H), ‖mulOp m w‖ ≤ ‖m‖ * ‖w‖ := fun m w =>
    ((mulOp m).le_opNorm w).trans (mul_le_mul_of_nonneg_right (norm_mulOp_le m) (norm_nonneg w))
  have hg₁n : ‖g₁‖ ≤ η * ‖p‖ + η * ‖v'‖ + η * ‖v‖ :=
    norm_add_le_of_le (norm_add_le_of_le
      (((Ψ₀ - Ψ x).le_opNorm p).trans (mul_le_mul_of_nonneg_right
        ((dist_eq_norm' (Ψ x) Ψ₀).symm.trans_le hΨx) (norm_nonneg p)))
      ((hmul D v').trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v'))))
      ((hmul _ v).trans (mul_le_mul_of_nonneg_right
        ((dist_eq_norm' (B x) B₀).symm.trans_le hBx) (norm_nonneg v)))
  have hy₁n : ‖y₁‖ ≤ η * ‖v‖ := ((Q₀ - Q x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((dist_eq_norm' (Q x) Q₀).symm.trans_le hQx) (norm_nonneg v))
  have hdata : ‖(g₁, y₁)‖ ≤ η * ((3 + 2 * C) * ‖(v, p)‖ + C * ‖f'‖) := by
    refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hv'C hη.le, mul_nonneg hη.le hC]
  have hg : ‖(g, y)‖ ≤ (‖R‖ + 1) * (‖f'‖ + ‖y‖) := by
    refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans ?_
    nlinarith [(hmul _ f').trans (mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_const_le R) (norm_nonneg f')), norm_nonneg R, norm_nonneg y,
      norm_nonneg f', mul_nonneg (norm_nonneg R) (norm_nonneg y)]
  have hu₀ : ‖(v, p)‖ ≤ ‖(v, p) - G₀ (g, y)‖ + r * ((‖R‖ + 1) * (‖f'‖ + ‖y‖)) :=
    (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl ((G₀.le_opNorm _).trans
      (mul_le_mul hr hg (norm_nonneg _) hr0)))
  have hd : ‖(v, p) - G₀ (g, y)‖ ≤ r * (η * ((3 + 2 * C) * ‖(v, p)‖ + C * ‖f'‖)) :=
    heq ▸ (G₀.le_opNorm _).trans (mul_le_mul hr hdata (norm_nonneg _) hr0)
  refine le_mul_of_le_small hr0 (by linarith) (by positivity) hC (norm_nonneg _) hη.le
    (le_add_of_nonneg_right (norm_nonneg y)) (by positivity) ?_ hd hη₁ hη₂
  exact hu₀.trans_eq (by ring)

end FarTopology.InstantonClosed.Cylinder

end
