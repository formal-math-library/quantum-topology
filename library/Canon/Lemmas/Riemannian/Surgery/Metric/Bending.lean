/-
Bending a metric along a function, as in the surgery on a neck.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.ConformalChange
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bending a metric

The metric `e^{-2 F(s)} g` for a function `s` on space and a function `F` of one variable with
`F'' ≫ F' ≥ 0`. On the planes that contain much of the gradient of `s` the curvature grows by a
multiple of `F''`. The other planes have curvature above the lower bound `ν` by a fixed margin,
as the planes along the spheres of a neck do. Thus every lower bound of the sectional curvature
and every non-negative scalar curvature survive the bending: this is why metric surgery on a neck
preserves the pinching of Hamilton and Ivey.

* `Riemannian.Bending.tensor_neg_comp`: the tensor of the conformal change.
* `Riemannian.Bending.le_sectionalCurvature`: a lower bound of sectional curvature is preserved.
* `Riemannian.Bending.sum_sectionalCurvature_le`: the sum over the planes of a frame does not
  decrease.
-/

open scoped ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Bending

open ConformalChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E} {s : E → ℝ} {F : ℝ → ℝ}

/-- The metric `e^{-2 F(s)} g`. -/
noncomputable abbrev bent (g : E → E →L[ℝ] E →L[ℝ] ℝ) (s : E → ℝ) (F : ℝ → ℝ) :
    E → E →L[ℝ] E →L[ℝ] ℝ :=
  ConformalChange.metric g fun z => -F (s z)

/-- The exponent of a bending is smooth. -/
theorem contDiffOn_exponent (hs : ContDiffOn ℝ ∞ s U) (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (fun z => -F (s z)) U :=
  (hF.comp_contDiffOn hs).neg

/-- The differential of the exponent of a bending. -/
theorem fderiv_exponent (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (hF : ContDiff ℝ ∞ F)
    (hy : y ∈ U) : fderiv ℝ (fun z => -F (s z)) y = -(deriv F (s y) • fderiv ℝ s y) := by
  have h := ((hF.differentiable (by simp) (s y)).hasDerivAt.comp_hasFDerivAt y
    ((hs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).neg
  exact h.fderiv

/-- The second differential of the exponent of a bending. -/
theorem fderiv_fderiv_exponent (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (hF : ContDiff ℝ ∞ F)
    (hy : y ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ fun z => -F (s z)) y u v =
      -(deriv (deriv F) (s y) * fderiv ℝ s y u * fderiv ℝ s y v
        + deriv F (s y) * fderiv ℝ (fderiv ℝ s) y u v) := by
  have hd : HasDerivAt (deriv F) (deriv (deriv F) (s y)) (s y) :=
    ((contDiff_infty_iff_deriv.1 hF).2.differentiable (by simp) (s y)).hasDerivAt
  have hs1 := ((hs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hs2 : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) y) y :=
    (((hs.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have h := ((hd.comp_hasFDerivAt y hs1).smul hs2).neg
  have := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) (h.congr_of_eventuallyEq
    (eventually_of_mem (hU.mem_nhds hy) fun z hz => fderiv_exponent hU hs hF hz)).fderiv
  rw [this]
  simp
  ring

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The tensor of the conformal change by a bending. -/
theorem tensor_neg_comp (hg : IsMetricOn g U) (hs : ContDiffOn ℝ ∞ s U) (hF : ContDiff ℝ ∞ F)
    (hy : y ∈ U) (u v : E) :
    tensor g (fun z => -F (s z)) y u v =
      -(deriv (deriv F) (s y) + deriv F (s y) ^ 2) * (fderiv ℝ s y u * fderiv ℝ s y v)
        - deriv F (s y) * hessian g s y u v
        + deriv F (s y) ^ 2 * fderiv ℝ s y (grad g s y) / 2 * g y u v := by
  simp only [tensor, hessian, grad, fderiv_exponent hg.isOpen hs hF hy,
    fderiv_fderiv_exponent hg.isOpen hs hF hy, neg_apply, smul_apply, map_neg, map_smul,
    smul_eq_mul]
  ring

/-- The squared length of the gradient is the sum of the squares of the derivatives along an
orthonormal basis. -/
theorem sum_sq_fderiv (hg : IsMetricOn g U) (hy : y ∈ U) {ι : Type*} [Fintype ι] {e : ι → E}
    (he : ∀ i, g y (e i) (e i) = 1) (he' : ∀ i j, i ≠ j → g y (e i) (e j) = 0)
    (hspan : Submodule.span ℝ (Set.range e) = ⊤) :
    fderiv ℝ s y (grad g s y) = ∑ i, fderiv ℝ s y (e i) ^ 2 := by
  classical
  set w := grad g s y - ∑ i, fderiv ℝ s y (e i) • e i with hw
  have hwe : ∀ j, g y w (e j) = 0 := fun j => by
    simp only [hw, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply, smul_eq_mul,
      apply_grad hg hy]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [he' i j hi, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), he j, mul_one, sub_self]
  have hall : ∀ x ∈ Submodule.span ℝ (Set.range e), g y w x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hwe j
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  have h0 : w = 0 := by
    by_contra h
    exact (hg.pos y hy w h).ne' (hall w (hspan ▸ Submodule.mem_top))
  have h1 : fderiv ℝ s y (grad g s y) = fderiv ℝ s y (∑ i, fderiv ℝ s y (e i) • e i) :=
    congrArg (fderiv ℝ s y) (sub_eq_zero.1 h0)
  rw [h1]
  simp [sq]

/-- The sectional curvature of the bent metric on the plane of an orthonormal pair. -/
theorem sectionalCurvature_bent (hg : IsMetricOn g U) (hs : ContDiffOn ℝ ∞ s U)
    (hF : ContDiff ℝ ∞ F) (hy : y ∈ U) {u v : E} (hu : g y u u = 1) (hv : g y v v = 1)
    (huv : g y u v = 0) :
    sectionalCurvature (bent g s F) y u v = Real.exp (2 * F (s y)) *
      (sectionalCurvature g y u v
        + (deriv (deriv F) (s y) + deriv F (s y) ^ 2)
          * (fderiv ℝ s y u ^ 2 + fderiv ℝ s y v ^ 2)
        + deriv F (s y) * (hessian g s y u u + hessian g s y v v)
        - deriv F (s y) ^ 2 * fderiv ℝ s y (grad g s y)) := by
  rw [bent, sectionalCurvature_metric hg (contDiffOn_exponent hs hF) hy hu hv huv,
    tensor_neg_comp hg hs hF hy, tensor_neg_comp hg hs hF hy, hu, hv,
    show 2 * -F (s y) = -(2 * F (s y)) by ring, Real.exp_neg, div_inv_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- Scaling by `e^{2Φ} ≥ 1` keeps a lower bound `ν` if there is a reserve `μ ≥ -2Φν`. -/
theorem le_exp_mul_of_reserve {Φ ν μ x : ℝ} (hΦ : 0 ≤ Φ) (hμ : 0 ≤ μ) (hνμ : -(2 * Φ * ν) ≤ μ)
    (hx : ν + μ ≤ x) : ν ≤ Real.exp (2 * Φ) * x := by
  have h1 : 1 ≤ Real.exp (2 * Φ) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (2 * Φ) - 1 ≤ 2 * Φ * Real.exp (2 * Φ) := by
    have := Real.add_one_le_exp (-(2 * Φ))
    rw [Real.exp_neg] at this
    have h3 := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * Φ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h3
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (Real.exp_pos (2 * Φ)).le)
  rcases le_or_gt 0 ν with hν | hν
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hν.le),
      mul_le_mul_of_nonneg_left hνμ (Real.exp_pos (2 * Φ)).le]

/-- **Bending keeps a lower bound of sectional curvature.** Let `ν` bound the curvature of `g` on
the planes of orthonormal pairs, by a margin `m` on those planes on which `ds` has square norm
below `1/4`. If `0 ≤ F`, `0 ≤ F'`, the Hessian of `s` is bounded by `σ`, `|ds|² ≤ 2`, and `F''`
dominates, then `ν` bounds the curvature of `e^{-2F(s)} g` on these planes. -/
theorem le_sectionalCurvature (hg : IsMetricOn g U) (hs : ContDiffOn ℝ ∞ s U)
    (hF : ContDiff ℝ ∞ F) (hy : y ∈ U) {ν m σ : ℝ} (hF0 : 0 ≤ F (s y))
    (hF1 : 0 ≤ deriv F (s y)) (hσ : 0 ≤ σ) (hH : ∀ w, |hessian g s y w w| ≤ σ * g y w w)
    (hgrad : fderiv ℝ s y (grad g s y) ≤ 2)
    (hsmall : 2 * σ * deriv F (s y) + 2 * deriv F (s y) ^ 2 ≤
      min (deriv (deriv F) (s y) / 8) (m / 2))
    (hν : -(2 * F (s y) * ν) ≤ min (deriv (deriv F) (s y) / 8) (m / 2))
    (hK : ∀ u v, g y u u = 1 → g y v v = 1 → g y u v = 0 → ν ≤ sectionalCurvature g y u v ∧
      (fderiv ℝ s y u ^ 2 + fderiv ℝ s y v ^ 2 < 1 / 4 → ν + m ≤ sectionalCurvature g y u v))
    {u v : E} (hu : g y u u = 1) (hv : g y v v = 1) (huv : g y u v = 0) :
    ν ≤ sectionalCurvature (bent g s F) y u v := by
  rw [sectionalCurvature_bent hg hs hF hy hu hv huv]
  set b := deriv F (s y)
  set c := deriv (deriv F) (s y)
  set a := fderiv ℝ s y u ^ 2 + fderiv ℝ s y v ^ 2 with ha
  set μ := min (c / 8) (m / 2) with hμ
  have hμ1 : μ ≤ c / 8 := min_le_left _ _
  have hμ2 : μ ≤ m / 2 := min_le_right _ _
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hsmall
  refine le_exp_mul_of_reserve hF0 hμ0 hν ?_
  have hHu := abs_le.1 (hH u)
  have hHv := abs_le.1 (hH v)
  rw [hu] at hHu
  rw [hv] at hHv
  have hb2 := mul_le_mul_of_nonneg_left hgrad (sq_nonneg b)
  have hbH := mul_le_mul_of_nonneg_left (add_le_add hHu.1 hHv.1) hF1
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨k1, k2⟩ := hK u v hu hv huv
  rcases lt_or_ge a (1 / 4) with h | h
  · nlinarith [k2 h, mul_nonneg (show 0 ≤ c by linarith) ha0, mul_nonneg (sq_nonneg b) ha0]
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c by linarith), mul_nonneg (sq_nonneg b) ha0]

/-- **Bending does not decrease non-negative scalar curvature**: the sum of the sectional
curvatures over the three planes of an orthonormal basis does not decrease. -/
theorem sum_sectionalCurvature_le (hg : IsMetricOn g U) (hs : ContDiffOn ℝ ∞ s U)
    (hF : ContDiff ℝ ∞ F) (hy : y ∈ U) {σ : ℝ} (hF0 : 0 ≤ F (s y)) (hF1 : 0 ≤ deriv F (s y))
    (hσ : 0 ≤ σ) (hH : ∀ w, |hessian g s y w w| ≤ σ * g y w w)
    (hgrad : 1 / 2 ≤ fderiv ℝ s y (grad g s y)) (hgrad' : fderiv ℝ s y (grad g s y) ≤ 2)
    (hsmall : 2 * σ * deriv F (s y) + 2 * deriv F (s y) ^ 2 ≤ deriv (deriv F) (s y) / 8)
    {e : Fin 3 → E} (he : ∀ i, g y (e i) (e i) = 1) (he' : ∀ i j, i ≠ j → g y (e i) (e j) = 0)
    (hspan : Submodule.span ℝ (Set.range e) = ⊤)
    (hR : 0 ≤ sectionalCurvature g y (e 0) (e 1) + sectionalCurvature g y (e 0) (e 2)
      + sectionalCurvature g y (e 1) (e 2)) :
    sectionalCurvature g y (e 0) (e 1) + sectionalCurvature g y (e 0) (e 2)
        + sectionalCurvature g y (e 1) (e 2) ≤
      sectionalCurvature (bent g s F) y (e 0) (e 1) + sectionalCurvature (bent g s F) y (e 0) (e 2)
        + sectionalCurvature (bent g s F) y (e 1) (e 2) := by
  simp only [sectionalCurvature_bent hg hs hF hy (he _) (he _) (he' _ _ (by decide : (0 : Fin 3) ≠ 1)),
    sectionalCurvature_bent hg hs hF hy (he _) (he _) (he' _ _ (by decide : (0 : Fin 3) ≠ 2)),
    sectionalCurvature_bent hg hs hF hy (he _) (he _) (he' _ _ (by decide : (1 : Fin 3) ≠ 2))]
  have hsum := sum_sq_fderiv (s := s) hg hy he he' hspan
  rw [Fin.sum_univ_three] at hsum
  set L := fderiv ℝ s y (grad g s y)
  set b := deriv F (s y)
  set c := deriv (deriv F) (s y)
  set S := sectionalCurvature g y (e 0) (e 1) + sectionalCurvature g y (e 0) (e 2)
    + sectionalCurvature g y (e 1) (e 2) with hS
  set E₀ := Real.exp (2 * F (s y))
  have hE : 1 ≤ E₀ := Real.one_le_exp (by linarith)
  have hHi : ∀ i, -σ ≤ hessian g s y (e i) (e i) := fun i => by
    have := (abs_le.1 (hH (e i))).1
    rw [he i, mul_one] at this
    exact this
  have hbH := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hHi 0) (hHi 1)) (hHi 2)) hF1
  have hc : 0 ≤ c := by nlinarith
  have key : 0 ≤ 2 * (c + b ^ 2) * L
      + 2 * b * (hessian g s y (e 0) (e 0) + hessian g s y (e 1) (e 1) + hessian g s y (e 2) (e 2))
      - 3 * b ^ 2 * L := by
    nlinarith [mul_le_mul_of_nonneg_left hgrad hc, mul_le_mul_of_nonneg_left hgrad' (sq_nonneg b)]
  rw [hsum] at key ⊢
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ E₀ by linarith) key, mul_le_mul_of_nonneg_right hE hR]

end Bending

end Riemannian
