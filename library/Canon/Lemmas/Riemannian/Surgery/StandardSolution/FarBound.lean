/-
The bounds at infinity along a standard solution, with the logarithmic weight.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CylinderEnd
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.DerivBounds
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarLimit

/-!
# Bounds at infinity and the length of life of a standard solution

With the exhaustion `ρ = log (1 + |y|²) / 2` and the weight `e^{-ρ}` a bound of the curvature of a
standard solution on `[0, τ]` gives all that the argument at infinity needs. The scalar curvature
then tends to `1 / (1 - t)` at infinity, so no standard solution lives longer than time one.

* `Riemannian.IsStandardSolution.exists_derivSq_one_le_exp`: `|∇Rm|² ≤ A e^{-ρ}`.
* `Riemannian.IsStandardSolution.exists_derivSq_two_le_exp`: `|∇²Rm|² ≤ A e^{-ρ}`.
* `Riemannian.IsStandardSolution.exists_abs_scal_sub_le_exp`: `|R - 1/(1-t)| ≤ A e^{-ρ/2}`.
* `Riemannian.IsStandardSolution.le_one`: `T ≤ 1`.
-/

open scoped ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace StandardCap

variable {n : ℕ}

/-- Outside the ball of radius `e^M` the exhaustion is at least `M`. -/
theorem le_radius {M : ℝ} {y : Coord.Space n} (hy : Real.exp M ≤ ‖y‖) : M ≤ radius y := by
  have h : Real.exp (2 * M) ≤ Real.exp (2 * radius y) := by
    rw [exp_two_mul_radius, show 2 * M = M + M by ring, Real.exp_add]
    nlinarith [mul_le_mul hy hy (Real.exp_pos M).le (norm_nonneg y)]
  linarith [Real.exp_le_exp.1 h]

/-- A multiple of `e^{-cρ}`, `c > 0`, is small far out. -/
theorem exists_mul_exp_neg_radius_le (A : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ y : Coord.Space n, D ≤ ‖y‖ → A * Real.exp (-(c * radius y)) ≤ δ := by
  have h : Tendsto (fun r : ℝ => A * Real.exp (-(c * r))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul A)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.eventually (eventually_le_nhds hδ))
  exact ⟨max 1 (Real.exp M), le_max_left _ _, fun y hy =>
    hM _ (le_radius ((le_max_right _ _).trans hy))⟩

end StandardCap

namespace IsStandardSolution

open StandardCap Coord

/-- A bound of the curvature bounds the Laplacians of the exhaustion and of the weight. -/
theorem exists_lap_radius_le (n : ℕ) (K τ : ℝ) :
    ∃ L : ℝ, ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Ioc 0 τ', ∀ y, lap (G t) radius y ≤ L ∧
        lap (G t) (fun z => Real.exp (-radius z)) y ≤ L * Real.exp (-radius y) := by
  obtain ⟨C₁, hC₁⟩ := exists_derivSq_le n 1 K τ
  set E := Real.exp (2 * √((n : ℝ) ^ 2 * K) * τ)
  set L := n * ((3 + 3 * √((n : ℝ) ^ 2 * C₁ * E) * E * τ) * E)
  refine ⟨E + L, fun G T h τ' hτ' hτ hK t ht y => ?_⟩
  have hτ0 : 0 < τ' := ht.1.trans_le ht.2
  obtain ⟨hg, hl⟩ := h.exhaustion_bounds hτ0 hτ y
    (fun s hs => (compSq_covIter_ricComp_le (h.isFlowOn.isMetricOn s) (mem_univ y) 0).trans
      (mul_le_mul_of_nonneg_left (hK s hs y) (by positivity)))
    (fun s hs => (compSq_covIter_ricComp_le (h.isFlowOn.isMetricOn s) (mem_univ y) 1).trans
      (mul_le_mul_of_nonneg_left (hC₁ G T h τ' hτ' hτ hK s hs y) (by positivity)))
    (Ioc_subset_Icc_self ht)
  have hexp : Real.exp (2 * √((n : ℝ) ^ 2 * K) * τ') ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ' (by positivity))
  have hτ₀ : 0 ≤ τ := hτ0.le.trans hτ'
  have hC₁0 : 0 ≤ C₁ := (compSq_nonneg (h.isFlowOn.isMetricOn t) (mem_univ y) _).trans
    (hC₁ G T h τ' hτ' hτ hK t (Ioc_subset_Icc_self ht) y)
  have hl' : |lap (G t) radius y| ≤ L := hl.trans (by simp only [L, E]; gcongr)
  exact ⟨((le_abs_self _).trans hl').trans (le_add_of_nonneg_left (Real.exp_pos _).le),
    (le_abs_self _).trans (h.abs_lap_exp_neg_radius_le y (hg.trans hexp) hl')⟩

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T : ℝ}

/-- The exhaustion and the weight `e^{-ρ}` fit a standard solution with bounded curvature. -/
theorem isWeighted_radius {τ L : ℝ}
    (hL : ∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) radius y ≤ L ∧
      lap (G t) (fun z => Real.exp (-radius z)) y ≤ L * Real.exp (-radius y)) :
    IsWeighted G τ L radius fun z => Real.exp (-radius z) where
  contDiff_exhaustion := contDiff_radius
  exhaustion_nonneg := radius_nonneg
  isCompact_le := isCompact_radius_le
  contDiff_weight := contDiff_radius.neg.exp
  weight_pos _ := Real.exp_pos _
  weight_le z := Real.exp_le_one_iff.2 (neg_nonpos.2 (radius_nonneg z))
  lap_exhaustion_le t ht z := (hL t ht z).1
  lap_weight_le t ht z := (hL t ht z).2

/-- **The first derivative of the curvature decays at infinity.** -/
theorem exists_derivSq_one_le_exp (K τ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 1 y ≤ A * Real.exp (-radius y) := by
  obtain ⟨c₁, hc₁, hev₁⟩ := exists_heat_derivSq_split 3 (k := 1) le_rfl
  obtain ⟨L, hL⟩ := exists_lap_radius_le 3 K τ
  obtain ⟨A₀, hA₀, hinit⟩ := exists_initial_le
    (contDiff_radius.neg.exp : ContDiff ℝ ∞ fun z : Space 3 => Real.exp (-radius z)).continuous
    (fun y => Real.exp_pos _) cylinder_end
  set M := c₁ * √K + |L| + 1
  refine ⟨A₀ * Real.exp (|M| * |τ|), by positivity, fun G T h τ' hτ' hτ hK t ht y => ?_⟩
  refine (derivSq_one_le_weight (M := M) hc₁ hev₁ h hτ (isWeighted_radius (hL G T h τ' hτ' hτ hK))
    (fun s hs z => Real.sqrt_le_sqrt (hK s hs z)) hA₀ (fun x => h.initial ▸ (hinit x).1)
    (by linarith [le_abs_self L]) ht y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA₀) (Real.exp_pos _).le)
  exact (le_abs_self _).trans ((abs_mul M t).trans_le
    (mul_le_mul_of_nonneg_left (abs_le_abs_of_nonneg ht.1 (ht.2.trans hτ')) (abs_nonneg M)))

/-- **The second derivative of the curvature decays at infinity.** -/
theorem exists_derivSq_two_le_exp (K τ : ℝ) :
    ∃ A : ℝ, ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 2 y ≤ A * Real.exp (-radius y) := by
  obtain ⟨A₁, hA₁, hb₁⟩ := exists_derivSq_one_le_exp K τ
  obtain ⟨c₂, hc₂, hev₂⟩ := exists_heat_derivSq_split 3 (k := 2) one_le_two
  obtain ⟨L, hL⟩ := exists_lap_radius_le 3 K τ
  have hw : ContDiff ℝ ∞ fun z : Space 3 => Real.exp (-radius z) := contDiff_radius.neg.exp
  obtain ⟨A₀, hA₀, hinit⟩ := exists_initial_le hw.continuous (fun y => Real.exp_pos _) cylinder_end
  set M := c₂ * √K + c₂ + |L| + 1
  have hM0 : 0 ≤ M := by positivity
  set E := Real.exp (M * τ)
  refine ⟨max A₀ (c₂ * A₁ ^ 2) * E, fun G T h hτ hK t ht y => ?_⟩
  have W := isWeighted_radius (hL G T h τ le_rfl hτ hK)
  have hroot : ∀ s ∈ Icc 0 τ, ∀ z, √(derivSq (G s) 0 z) ≤ √K :=
    fun s hs z => Real.sqrt_le_sqrt (hK s hs z)
  have hexp : ∀ s ∈ Icc 0 τ, Real.exp (M * s) ≤ E := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hM0)
  have hL' := le_abs_self L
  have h2 : 0 ≤ c₂ * √K := by positivity
  exact (derivSq_two_le_weight hc₂ hev₂ h hτ W hroot hA₀ (fun x => h.initial ▸ (hinit x).2.1)
      (hb₁ G T h τ le_rfl hτ hK) hM0 (by linarith) ht y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp t ht) (le_max_of_le_left hA₀)) (Real.exp_pos _).le)

/-- **A standard solution is asymptotic to the shrinking cylinder**, in the logarithmic weight. -/
theorem exists_abs_scal_sub_le_exp {τ : ℝ} (hτ : τ < 1) (K : ℝ) :
    ∃ A : ℝ, ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y, |scal (G t) y - 1 / (1 - t)| ≤ A * Real.exp (-(2⁻¹ * radius y)) := by
  obtain ⟨L, hL⟩ := exists_lap_radius_le 3 K τ
  obtain ⟨A, hA⟩ := exists_abs_scal_sub_le (ρ := radius) (w := fun z => Real.exp (-radius z))
    contDiff_radius radius_nonneg isCompact_radius_le contDiff_radius.neg.exp
    (fun z => Real.exp_pos _) (fun z => Real.exp_le_one_iff.2 (neg_nonpos.2 (radius_nonneg z)))
    cylinder_end hτ K L
  refine ⟨A, fun G T h hτT hK t ht y => (hA G T h hτT hK
    (fun s hs z => (hL G T h τ le_rfl hτT hK s hs z).1)
    (fun s hs z => (hL G T h τ le_rfl hτT hK s hs z).2) t ht y).trans_eq ?_⟩
  rw [← Real.exp_half]
  congr 2
  ring

/-- **A standard solution ends by time one.** -/
theorem le_one (h : IsStandardSolution G T) : T ≤ 1 := by
  by_contra! hT
  obtain ⟨K, hK⟩ := h.bounded 1 hT 0
  set S := 9 * √K with hS
  have hS0 : 0 ≤ S := by positivity
  set τ : ℝ := 1 - 1 / (S + 2) with hτ
  have hτ1 : τ < 1 := by rw [hτ]; linarith [show (0 : ℝ) < 1 / (S + 2) by positivity]
  have hτ0 : 0 ≤ τ := by
    rw [hτ, sub_nonneg, div_le_one (by linarith)]
    linarith
  obtain ⟨A, hA⟩ := exists_abs_scal_sub_le_exp hτ1 K
  obtain ⟨D, hD1, hD⟩ := exists_mul_exp_neg_radius_le (n := 3) A (inv_pos.2 two_pos) one_pos
  set y : Space 3 := D • vec (0 : Fin 3) with hy
  have hn : D ≤ ‖y‖ := by
    simp [hy, norm_smul, vec, le_abs_self]
  have h1 := (abs_le.1 ((hA G T h (hτ1.trans hT)
    (fun t ht z => hK t ⟨ht.1, ht.2.trans hτ1.le⟩ z) τ (right_mem_Icc.2 hτ0) y).trans (hD y hn))).1
  have h2 : |scal (G τ) y| ≤ S := by
    refine (Real.abs_le_sqrt ((sq_scal_le_derivSq_zero (h.isFlowOn.isMetricOn τ) (mem_univ y)).trans
      (mul_le_mul_of_nonneg_left (hK τ ⟨hτ0, hτ1.le⟩ y) (by positivity)))).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), show ((3 : ℕ) : ℝ) ^ 4 = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
  have h3 : 1 / (1 - τ) = S + 2 := by rw [hτ, sub_sub_cancel, one_div_one_div]
  linarith [le_abs_self (scal (G τ) y)]

end IsStandardSolution

end Riemannian
