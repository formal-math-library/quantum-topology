/-
Pinched flows from nearly standard caps converge to standard solutions.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.HamiltonIvey.BlowUp
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Interpolation
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapDerivBounds
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapLimit

/-!
# Limits of pinched flows from nearly standard caps

A multiple `Q g` of a pinched metric whose scalar curvature is at most `C Q`, `Q ≥ 1`, has
curvature bounded by `C` alone and negative curvature tending to zero as `Q → ∞`. So flows on
exhausting balls from nearly standard caps, each made of such multiples, with bounds on the scalar
curvature alone, have a subsequence converging to a standard solution.

* `Riemannian.HamiltonIvey.IsPinchedIn.exists_derivSq_zero_smul_le`: the curvature bound.
* `Riemannian.HamiltonIvey.IsPinchedIn.neg_le_apply_curvature_smul`: the negative part.
* `Riemannian.IsPinchedScaled.exists_derivSq_le`, `IsPinchedScaled.eventually_neg_le_curvature`:
  what pinching gives for the rescaled flows.
* `Riemannian.exists_isStandardSolution_of_pinched`: the limit.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

namespace HamiltonIvey

variable {g : Space 3 → Form 3} {V : Set (Space 3)} {y : Space 3} {s Q : ℝ}

/-- **The curvature of a rescaled pinched metric** is bounded in terms of the bound `C` of the
rescaled scalar curvature alone. -/
theorem IsPinchedIn.exists_derivSq_zero_smul_le (C : ℝ) :
    ∃ B, ∀ (g : Space 3 → Form 3) (V : Set (Space 3)) (y : Space 3) (s Q : ℝ),
      IsPinchedIn g y s → IsMetricOn g V → y ∈ V → 0 ≤ s → 1 ≤ Q →
      Coord.scal g y ≤ C * Q → Coord.derivSq (fun z => Q • g z) 0 y ≤ B := by
  refine ⟨36 * (2 * |C| + 3 + Real.exp 4) ^ 2, fun g V y s Q hp hg hy hs hQ hR => ?_⟩
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  have hK : ∀ w, w ≠ 0 → defect g y w ≤ (|C| + Real.exp 4) * Q := fun w hw => by
    have h1 := le_of_bound_le (by linarith) one_pos (hp.2 w hw)
    rw [inv_one, one_mul, show (3 : ℝ) + 1 = 4 by norm_num] at h1
    have h2 : max (Coord.scal g y) 0 ≤ |C| * Q :=
      max_le (hR.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hQ0.le)) (by positivity)
    have h3 : Real.exp 4 / (1 + s) ≤ Real.exp 4 * Q :=
      (div_le_self (Real.exp_pos 4).le (by linarith)).trans
        (le_mul_of_one_le_right (Real.exp_pos 4).le hQ)
    linarith
  have hscal : |Coord.scal g y| ≤ (|C| + 3) * Q := by
    refine abs_le.2 ⟨?_, hR.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C]) hQ0.le)⟩
    have h1 : -3 ≤ -3 / (1 + s) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    nlinarith [hp.1, abs_nonneg C]
  have hN := curvatureNormSq_le_of_defect_le hg hy (by positivity) hK
  rw [Coord.curvatureNormSq_eq_derivSq_zero hg hy] at hN
  rw [Coord.derivSq_smul hQ0 hg hy, add_zero, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  refine hN.trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num)
  linarith

/-- **The negative curvature of a rescaled pinched metric** tends to zero with the inverse of the
scale. -/
theorem IsPinchedIn.neg_le_apply_curvature_smul (hp : IsPinchedIn g y s) (hg : IsMetricOn g V)
    (hy : y ∈ V) (hs : 0 ≤ s) (hQ : 0 < Q) {C ε : ℝ} (hR : Coord.scal g y ≤ C * Q) (hε : 0 < ε)
    (u v : Space 3) :
    -((ε * |C| / 2 + Real.exp (3 + ε⁻¹) / 2 / Q) * (Q • g y) u u * (Q • g y) v v) ≤
      (Q • g y) (curvature (fun z => Q • g z) y u v v) u := by
  rw [mul_assoc]
  refine (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg ((Q • g y) u v)))
    (by positivity))).trans
    ((hg.smul hQ).neg_mul_le_apply_curvature hy (by positivity) (fun a b hab => ?_) u v)
  rw [hg.sectionalCurvature_smul hy hQ]
  have hK := hp.neg_le_sectionalCurvature hs hg hy hε hab
  have h2 : max (Coord.scal g y) 0 ≤ |C| * Q :=
    max_le (hR.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hQ.le)) (by positivity)
  have h3 : Real.exp (3 + ε⁻¹) / (1 + s) ≤ Real.exp (3 + ε⁻¹) :=
    div_le_self (Real.exp_pos _).le (by linarith)
  have h4 : -(ε * |C| / 2 * Q + Real.exp (3 + ε⁻¹) / 2) ≤ sectionalCurvature g y a b := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
  rw [le_inv_mul_iff₀ hQ]
  have e : Q * (Real.exp (3 + ε⁻¹) / 2 / Q) = Real.exp (3 + ε⁻¹) / 2 := by field_simp
  linarith

end HamiltonIvey

/-- The hypothesis of pinched flows on the times `[0, L k]`: their metrics are multiples by `Q k` of
pinched metrics with scalar curvature at most `C Q k`. -/
def IsPinchedScaled (G : ℕ → ℝ → Space 3 → Form 3) (Q L : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
    ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ y ∈ V ∧ 0 ≤ s ∧
      HamiltonIvey.IsPinchedIn g y s ∧ Coord.scal g y ≤ C * Q k ∧ G k t = fun z => Q k • g z

variable {G : ℕ → ℝ → Space 3 → Form 3} {Q L : ℕ → ℝ} {C : ℝ}

/-- **Derivative bounds of pinched flows from nearly standard caps** on bounded intervals of
time. -/
theorem IsPinchedScaled.exists_derivSq_le (hp : IsPinchedScaled G Q L C) {τ : ℝ} (hτ : 0 < τ)
    (hL : ∀ k, 0 < L k ∧ L k ≤ τ)
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space 3))) atTop K)
    (hQ : Tendsto Q atTop atTop) (m : ℕ) :
    ∃ D, ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
      Coord.derivSq (G k t) m y ≤ D := by
  obtain ⟨B, hB⟩ := HamiltonIvey.IsPinchedIn.exists_derivSq_zero_smul_le C
  obtain ⟨D, hD⟩ := exists_derivSq_le_of_tendsto_capCoord 3 m B hτ
  refine ⟨D, hD G L hL hflow hinit fun r => ?_⟩
  filter_upwards [hp r, hQ.eventually_ge_atTop 1] with k hk hk1 t ht y hy
  obtain ⟨g, V, s, hg, hyV, hs, hp, hR, he⟩ := hk t ht y hy
  rw [he]
  exact hB g V y s (Q k) hp hg hyV hs hk1 hR

/-- **Pinched flows at large scales have asymptotically non-negative curvature.** -/
theorem IsPinchedScaled.eventually_neg_le_curvature (hp : IsPinchedScaled G Q L C)
    (hQ : Tendsto Q atTop atTop) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
      ∀ u v, -(ε * (G k t y u u * G k t y v v)) ≤ G k t y (curvature (G k t) y u v v) u := by
  set η : ℝ := ε / (|C| + 1) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hp r, hQ.eventually_ge_atTop (max 1 (Real.exp (3 + η⁻¹) / ε))]
    with k hk hkQ t ht y hy u v
  obtain ⟨g, V, s, hg, hyV, hs, hpi, hR, he⟩ := hk t ht y hy
  rw [max_le_iff] at hkQ
  have hQ0 : 0 < Q k := one_pos.trans_le hkQ.1
  rw [he]
  refine le_trans ?_ (hpi.neg_le_apply_curvature_smul hg hyV hs hQ0 hR hη0 u v)
  have hn : ∀ w, 0 ≤ (Q k • g y) w w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    exacts [by simp, ((hg.smul hQ0).pos y hyV w hw).le]
  have h1 : η * |C| / 2 + Real.exp (3 + η⁻¹) / 2 / Q k ≤ ε := by
    have a1 : η * |C| ≤ ε := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have a2 : Real.exp (3 + η⁻¹) / Q k ≤ ε := by
      have := hkQ.2
      rw [div_le_iff₀ hε] at this
      rw [div_le_iff₀ hQ0]
      linarith
    have a3 : Real.exp (3 + η⁻¹) / 2 / Q k = Real.exp (3 + η⁻¹) / Q k / 2 := by ring
    linarith
  rw [mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_right h1 (mul_nonneg (hn u) (hn v)))

/-- **A limit of pinched flows from nearly standard caps is a standard solution.** -/
theorem exists_isStandardSolution_of_pinched {T : ℝ} {G : ℕ → ℝ → Space 3 → Form 3} {Q : ℕ → ℝ}
    (hT : 0 < T)
    (hflow : ∀ τ ∈ Ioo 0 T, ∀ r : ℝ, ∀ᶠ k in atTop,
      Coord.IsFlowOn (G k) (Icc 0 τ) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space 3))) atTop K)
    (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ τ ∈ Ioo 0 T, ∃ C, ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 τ,
      ∀ y ∈ Metric.ball 0 r, ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ),
        IsMetricOn g V ∧ y ∈ V ∧ 0 ≤ s ∧ HamiltonIvey.IsPinchedIn g y s ∧
          Coord.scal g y ≤ C * Q k ∧ G k t = fun z => Q k • g z) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space 3 → Form 3), StrictMono φ ∧ IsStandardSolution H T ∧
      ∀ τ ∈ Ioo 0 T, ∀ K, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ K) := by
  refine exists_isStandardSolution_of_tendsto hT hflow hinit (fun τ hτ m => ?_)
    fun τ hτ r ε hε => ?_
  · obtain ⟨C, hC⟩ := hpinch τ hτ
    exact IsPinchedScaled.exists_derivSq_le (L := fun _ => τ) hC hτ.1 (fun _ => ⟨hτ.1, le_rfl⟩)
      (hflow τ hτ) hinit hQ m
  · obtain ⟨C, hC⟩ := hpinch τ hτ
    exact IsPinchedScaled.eventually_neg_le_curvature (L := fun _ => τ) hC hQ r hε

end Riemannian
