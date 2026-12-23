/-
The derivative estimates of a pinched Ricci flow at a point of a chart.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.DerivAlgebra
import Canon.Lemmas.Riemannian.PositiveRicci.DerivCombination
import Canon.Lemmas.Riemannian.ThreeDim.TracelessEvolution

/-!
# Bernstein estimates at a point

* `Riemannian.Coord.exists_bound_first_rate`: at a point where the Laplacian of
  `f + N (R + K) P - A R ^ (3 - d)` is nonpositive its rate of change is bounded by a constant,
  `f` standing for `|D Rm|²` and `P` for the traceless Ricci tensor squared.
* `Riemannian.Coord.exists_bound_succ_rate`: the same for `f + N R h - A R ^ p`.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian

namespace Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- In the notation of the evolution of `R` the reaction `2 |Ric|²` lies between two multiples of
`R²` when the curvature is pinched. -/
theorem two_mul_tensorInner_ric_bounds (hg : IsMetricOn g U) (hy : y ∈ U) {ρ d C : ℝ}
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hC : 0 ≤ C) (hR : ρ ≤ scal g y)
    (hP : tfSq g y ≤ C * scal g y ^ (2 - d)) :
    2 / 3 * scal g y ^ 2 ≤ 2 * tensorInner g (ric g) (ric g) y ∧
      2 * tensorInner g (ric g) (ric g) y ≤ (2 * C * ρ ^ (-d) + 2 / 3) * scal g y ^ 2 := by
  rw [show tensorInner g (ric g) (ric g) y = tfSq g y + scal g y ^ 2 / 3 by
    rw [tfSq_eq_sub hg hy]; norm_num]
  have h0 : 0 ≤ tfSq g y := compSq_nonneg hg hy _
  have hd2 : scal g y ^ (2 - d) ≤ ρ ^ (-d) * scal g y ^ 2 := by
    have := PositiveRicci.rpow_le_const_mul hρ hR (show 2 - d ≤ 2 by linarith)
    rwa [Real.rpow_two, show 2 - d - 2 = -d by ring] at this
  have h1 := mul_le_mul_of_nonneg_left hd2 hC
  constructor
  · linarith
  · linarith

/-- **The first derivative estimate at a point.** For `N`, `A`, `K` chosen from the constants
alone, where the Laplacian of `F + N (R + K) P - A R ^ (3 - d)` is nonpositive its rate is at most
`B`. The number `e` is any nonnegative quantity that the good term of `P` also controls. -/
theorem exists_bound_first_rate {ρ d c C C₀ : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∃ N A K B : ℝ, 0 ≤ N ∧ 0 ≤ A ∧ 0 ≤ K ∧
      ∀ (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (U : Set (Space 3)) (y : Space 3)
        (F : Space 3 → ℝ) (f' P' r' e : ℝ),
        IsMetricOn g U → y ∈ U → ContDiffOn ℝ ∞ F U → ρ ≤ scal g y → 0 ≤ F y → 0 ≤ e →
        tfSq g y ≤ C₀ * scal g y ^ (2 - d) →
        r' = lap g (scal g) y + 2 * tensorInner g (ric g) (ric g) y →
        f' - lap g F y ≤ C * scal g y * F y →
        P' - lap g (tfSq g) y ≤ -c * (F y + e) + C * scal g y * tfSq g y →
        gradInner g (scal g) (scal g) y ≤ C * F y →
        gradInner g (tfSq g) (tfSq g) y ≤ C * tfSq g y * (F y + e) →
        lap g (fun z => F z + N * ((scal g z + K) * tfSq g z) - A * scal g z ^ (3 - d)) y ≤ 0 →
        f' + N * (r' * tfSq g y + (scal g y + K) * P')
          - A * ((3 - d) * scal g y ^ (2 - d) * r') ≤ B := by
  obtain ⟨N, A, K, B, hN, hA, hK, h⟩ := PositiveRicci.exists_const_first hρ hd hd1 hc
    (C := C * C + C + (2 * C₀ * ρ ^ (-d) + 2 / 3)) (by positivity) hC₀
  refine ⟨N, A, K, B, hN, hA, hK, ?_⟩
  intro g U y F f' P' r' e hg hy hF hR hF0 he hP hr hf' hP' hq hgP hlap
  have hR0 : 0 < scal g y := hρ.trans_le hR
  have hP0 : 0 ≤ tfSq g y := compSq_nonneg hg hy _
  obtain ⟨hS, hS'⟩ := two_mul_tensorInner_ric_bounds hg hy hρ hd.le hC₀ hR hP
  set C' := C * C + C + (2 * C₀ * ρ ^ (-d) + 2 / 3) with hC'
  have hCC' : C ≤ C' := le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
    (by positivity)
  have hw : gradInner g (scal g) (tfSq g) y ^ 2 ≤ C' * tfSq g y * (F y + e) ^ 2 := by
    refine (sq_gradInner_le hg hy _ _).trans ?_
    calc gradInner g (scal g) (scal g) y * gradInner g (tfSq g) (tfSq g) y
        ≤ (C * (F y + e)) * (C * tfSq g y * (F y + e)) := by
          refine mul_le_mul ?_ hgP (gradInner_self_nonneg hg hy _) (by positivity)
          exact hq.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
      _ = C * C * tfSq g y * (F y + e) ^ 2 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0) (sq_nonneg _)
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hC) (by positivity)
  have key := h (scal g y) (r' - lap g (scal g) y) (F y + e) (tfSq g y) (f' - lap g F y)
    (P' - lap g (tfSq g) y) (gradInner g (scal g) (scal g) y) (gradInner g (scal g) (tfSq g) y)
    hR (by linarith) hP0 hP (by rw [hr]; linarith)
    (by
      rw [hr]
      calc _ = 2 * tensorInner g (ric g) (ric g) y := by ring
        _ ≤ _ := hS'
        _ ≤ C' * scal g y ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
    (hq.trans (mul_le_mul hCC' (by linarith) hF0 (hC.trans hCC')))
    (hf'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCC' hR0.le) (by linarith) hF0
      (mul_nonneg (hC.trans hCC') hR0.le)))
    (hP'.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hR0.le) hP0)))
    hw
  have comb := combination_rate_le hg hy hF (contDiffOn_tfSq hg) (contDiffOn_scal hg) hR0 N A K
    (3 - d) hlap f' P' r'
  rw [show (3 : ℝ) - d - 1 = 2 - d by ring, show (3 : ℝ) - d - 2 = 1 - d by ring] at comb
  linarith

/-- **The derivative estimate of higher order at a point.** With `H` one order lower than `F` and
bounded by `C R ^ (p - 1)`, where the Laplacian of `F + N R H - A R ^ p` is nonpositive its rate is
at most `B`. -/
theorem exists_bound_succ_rate {ρ d p C C₀ : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hp : 1 < p)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∃ N A B : ℝ, 0 ≤ N ∧ 0 ≤ A ∧
      ∀ (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (U : Set (Space 3)) (y : Space 3)
        (F H : Space 3 → ℝ) (f' h' r' : ℝ),
        IsMetricOn g U → y ∈ U → ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ H U → ρ ≤ scal g y →
        0 ≤ F y → 0 ≤ H y → H y ≤ C * scal g y ^ (p - 1) →
        tfSq g y ≤ C₀ * scal g y ^ (2 - d) →
        r' = lap g (scal g) y + 2 * tensorInner g (ric g) (ric g) y →
        f' - lap g F y ≤
          C * scal g y * F y + C * √(F y) * scal g y ^ ((p + 2 - d) / 2) →
        h' - lap g H y ≤ -2 * F y + C * scal g y ^ p →
        gradInner g (scal g) (scal g) y ≤ C * scal g y ^ (3 - d) →
        gradInner g H H y ≤ C * H y * F y →
        lap g (fun z => F z + N * (scal g z * H z) - A * scal g z ^ p) y ≤ 0 →
        f' + N * (r' * H y + scal g y * h') - A * (p * scal g y ^ (p - 1) * r') ≤ B := by
  obtain ⟨N, A, B, hN, hA, h⟩ := PositiveRicci.exists_const_succ hρ (p := p) hd hp
    (C := C * C * C + C + (2 * C₀ * ρ ^ (-d) + 2 / 3)) (by positivity)
  refine ⟨N, A, B, hN, hA, ?_⟩
  intro g U y F H f' h' r' hg hy hF hH hR hF0 hH0 hHle hP hr hf' hh' hq hgH hlap
  have hR0 : 0 < scal g y := hρ.trans_le hR
  have hRd := Real.rpow_nonneg hR0.le
  obtain ⟨hS, hS'⟩ := two_mul_tensorInner_ric_bounds hg hy hρ hd.le hC₀ hR hP
  set C' := C * C * C + C + (2 * C₀ * ρ ^ (-d) + 2 / 3) with hC'
  have hCC' : C ≤ C' := le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
    (by positivity)
  have hw : gradInner g (scal g) H y ^ 2 ≤
      C' * scal g y ^ (3 - d) * scal g y ^ (p - 1) * F y := by
    refine (sq_gradInner_le hg hy _ _).trans ?_
    calc gradInner g (scal g) (scal g) y * gradInner g H H y
        ≤ (C * scal g y ^ (3 - d)) * (C * H y * F y) :=
          mul_le_mul hq hgH (gradInner_self_nonneg hg hy _) (mul_nonneg hC (hRd _))
      _ ≤ (C * scal g y ^ (3 - d)) * (C * (C * scal g y ^ (p - 1)) * F y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hHle hC) hF0) (mul_nonneg hC (hRd _))
      _ = C * C * C * scal g y ^ (3 - d) * scal g y ^ (p - 1) * F y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (le_add_of_nonneg_right hC)
            (by positivity)) (hRd _)) (hRd _)) hF0
  have key := h (scal g y) (r' - lap g (scal g) y) (F y) (H y) (f' - lap g F y)
    (h' - lap g H y) (gradInner g (scal g) (scal g) y) (gradInner g (scal g) H y)
    hR hF0 hH0 (hHle.trans (mul_le_mul_of_nonneg_right hCC' (hRd _))) (by rw [hr]; linarith)
    (by
      rw [hr]
      calc _ = 2 * tensorInner g (ric g) (ric g) y := by ring
        _ ≤ _ := hS'
        _ ≤ C' * scal g y ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
    (hq.trans (mul_le_mul_of_nonneg_right hCC' (hRd _)))
    (hf'.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hR0.le) hF0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' (Real.sqrt_nonneg _)) (hRd _))))
    (hh'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCC' (hRd _))))
    hw
  have comb := combination_rate_le hg hy hF hH (contDiffOn_scal hg) hR0 N A 0 p
    (by simpa only [add_zero] using hlap) f' h' r'
  simp only [add_zero] at comb
  linarith

end Coord

end Riemannian
