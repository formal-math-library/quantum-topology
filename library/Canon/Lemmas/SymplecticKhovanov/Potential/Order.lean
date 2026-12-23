import Canon.Lemmas.SymplecticKhovanov.Potential.CriticalPoints
import Canon.Lemmas.SymplecticKhovanov.Potential.Existence

/-!
# The order of growth of functions on the complex line

The summands of a potential on the slice grow like powers of `1 + |z| ^ 2`, as do their
differentials and Levi forms.

## Main definitions and results

* `SymplecticKhovanov.IsOfOrder`, `SymplecticKhovanov.IsDominated`
* `SymplecticKhovanov.IsSummand.exists_isOfOrder`
-/

open Filter Set Topology SeidelSmith
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

/-- The function `u` on the complex line grows like `(1 + |z| ^ 2) ^ γ`, as do its differential and,
from below, its Levi form. -/
structure IsOfOrder (γ k K : ℝ) (u : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  le : ∀ z, k * (1 + ‖z‖ ^ 2) ^ γ ≤ u z + K
  abs_le : ∀ z, |u z| ≤ K * (1 + ‖z‖ ^ 2) ^ γ
  abs_fderiv_le : ∀ z w, |fderiv ℝ u z w| ≤ K * (1 + ‖z‖ ^ 2) ^ (γ - 1 / 2) * ‖w‖
  le_levi : ∀ z w, k * (1 + ‖z‖ ^ 2) ^ (γ - 1) * ‖w‖ ^ 2 ≤ levi u z w

namespace IsOfOrder

variable {γ k k' K K' : ℝ} {u w : ℂ → ℝ}

theorem mono (h : IsOfOrder γ k K u) (hk : k' ≤ k) (hK : K ≤ K') : IsOfOrder γ k' K' u := by
  refine ⟨h.contDiff, fun z => ?_, fun z => ?_, fun z w => ?_, fun z w => ?_⟩
  · have := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (1 + ‖z‖ ^ 2) ^ γ)
    linarith [h.le z]
  · exact (h.abs_le z).trans (by gcongr)
  · exact (h.abs_fderiv_le z w).trans (by gcongr)
  · exact le_trans (by gcongr) (h.le_levi z w)

/-- Convex combinations have the same order. -/
theorem convex (hu : IsOfOrder γ k K u) (hw : IsOfOrder γ k K w) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    IsOfOrder γ k K fun z => (1 - a) * u z + a * w z := by
  have h1' : 0 ≤ 1 - a := by linarith
  have d : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f := fun h =>
    h.differentiable (by simp)
  refine ⟨(contDiff_const.mul hu.contDiff).add (contDiff_const.mul hw.contDiff), fun z => ?_,
    fun z => ?_, fun z v => ?_, fun z v => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (hu.le z) h1', mul_le_mul_of_nonneg_left (hw.le z) h0]
  · have h2 := abs_add_le ((1 - a) * u z) (a * w z)
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1'] at h2
    linarith [mul_le_mul_of_nonneg_left (hu.abs_le z) h1',
      mul_le_mul_of_nonneg_left (hw.abs_le z) h0]
  · have e : fderiv ℝ (fun z => (1 - a) * u z + a * w z) z v =
        (1 - a) * fderiv ℝ u z v + a * fderiv ℝ w z v := by
      rw [fderiv_fun_add ((d hu.contDiff z).const_mul _) ((d hw.contDiff z).const_mul _),
        fderiv_const_mul (d hu.contDiff z), fderiv_const_mul (d hw.contDiff z)]
      simp
    have h2 := abs_add_le ((1 - a) * fderiv ℝ u z v) (a * fderiv ℝ w z v)
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1'] at h2
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (hu.abs_fderiv_le z v) h1',
      mul_le_mul_of_nonneg_left (hw.abs_fderiv_le z v) h0]
  · have c : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun h => contDiff_infty.1 h 2
    rw [levi_add (contDiff_const.mul (c hu.contDiff)) (contDiff_const.mul (c hw.contDiff)),
      levi_const_mul (c hu.contDiff), levi_const_mul (c hw.contDiff)]
    linarith [mul_le_mul_of_nonneg_left (hu.le_levi z v) h1',
      mul_le_mul_of_nonneg_left (hw.le_levi z v) h0]

end IsOfOrder

theorem norm_le_rpow (z : ℂ) : ‖z‖ ≤ (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The differential of a power of `1 + |z| ^ 2`. -/
theorem fderiv_one_add_rpow (γ : ℝ) (z w : ℂ) : fderiv ℝ (fun x : ℂ => (1 + ‖x‖ ^ 2) ^ γ) z w =
    2 * γ * (1 + ‖z‖ ^ 2) ^ (γ - 1) * ⟪z, w⟫_ℝ := by
  have h : HasFDerivAt (fun x : ℂ => (1 + ‖x‖ ^ 2) ^ γ) _ z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).rpow_const
      (Or.inl (by positivity))
  rw [h.fderiv]
  simp
  ring

/-- The powers of `1 + |z| ^ 2` with bounded exponents have a common order. -/
theorem isOfOrder_one_add_rpow {γ G : ℝ} (h : 1 / 2 ≤ γ) (hG : γ ≤ G) :
    IsOfOrder γ (1 / 4) (G + 1) fun z => ((1 + ‖z‖ ^ 2) ^ γ - 1) / 4 := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have hg : ContDiff ℝ ∞ fun z : ℂ => (1 + ‖z‖ ^ 2) ^ γ :=
    (contDiff_const.add hn).rpow_const_of_ne fun z => by positivity
  have h1 : ∀ z : ℂ, 1 ≤ (1 + ‖z‖ ^ 2) ^ γ := fun z =>
    Real.one_le_rpow (by linarith [sq_nonneg ‖z‖]) (by linarith)
  have e : (fun z : ℂ => ((1 + ‖z‖ ^ 2) ^ γ - 1) / 4) =
      fun z => 1 / 4 * (1 + ‖z‖ ^ 2) ^ γ - 1 / 4 := funext fun z => by ring
  refine ⟨(hg.sub contDiff_const).div_const 4, fun z => by linarith, fun z => ?_, fun z w => ?_,
    fun z w => ?_⟩
  · have := h1 z
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [e, fderiv_sub_const, fderiv_const_mul (hg.differentiable (by simp) z), smul_apply,
      fderiv_one_add_rpow, smul_eq_mul]
    have h2 := (abs_real_inner_le_norm z w).trans
      (mul_le_mul_of_nonneg_right (norm_le_rpow z) (norm_nonneg w))
    have h3 : (1 + ‖z‖ ^ 2) ^ (γ - 1 / 2) =
        (1 + ‖z‖ ^ 2) ^ (γ - 1) * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have h4 : 0 ≤ (1 + ‖z‖ ^ 2) ^ (γ - 1) := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h4, h3, abs_of_nonneg (by linarith : 0 ≤ 2 * γ),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc _ ≤ 1 / 4 * (2 * γ * (1 + ‖z‖ ^ 2) ^ (γ - 1) * ((1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w‖)) := by
          gcongr
      _ = γ / 2 * ((1 + ‖z‖ ^ 2) ^ (γ - 1) * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ)) * ‖w‖ := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · rw [e, levi_sub_const, levi_const_mul (contDiff_infty.1 hg 2), levi_one_add_rpow]
    have h2 : (1 + ‖z‖ ^ 2) ^ (γ - 1) = (1 + ‖z‖ ^ 2) ^ (γ - 2) * (1 + ‖z‖ ^ 2) := by
      rw [← Real.rpow_add_one (by positivity)]
      congr 1
      ring
    rw [h2]
    have h3 : 1 / 4 * (1 + ‖z‖ ^ 2) ≤ γ * (1 + γ * ‖z‖ ^ 2) := by
      nlinarith [sq_nonneg ‖z‖, mul_nonneg (sub_nonneg.2 h) (sq_nonneg ‖z‖)]
    calc _ = 1 / 4 * (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (γ - 2) * ‖w‖ ^ 2 := by ring
      _ ≤ γ * (1 + γ * ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (γ - 2) * ‖w‖ ^ 2 := by gcongr
      _ = _ := by ring

/-- A summand with the exponent `β` has the order `β / 2`. -/
theorem IsSummand.exists_isOfOrder {β : ℝ} {φ : ℂ → ℝ} (h : IsSummand β φ) :
    ∃ k > 0, ∃ K, IsOfOrder (β / 2) k K φ := by
  obtain ⟨C, hC⟩ := h.exists_abs_sub_le
  obtain ⟨D, hD⟩ := h.exists_abs_fderiv_sub_le
  have hβ := h.one_lt
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 h.contDiff 2
  have e : ∀ z : ℂ, ‖z‖ ^ β = (‖z‖ ^ 2) ^ (β / 2) := fun z => by
    rw [← norm_rpow_eq]
    congr 1
    ring
  -- the Laplacian from below
  obtain ⟨k₀, hk₀, hk⟩ : ∃ k > 0, ∀ z, k * (1 + ‖z‖ ^ 2) ^ (β / 2 - 1) ≤ levi φ z 1 := by
    let T := tsupport (fun z => φ z - ‖z‖ ^ β) ∪ Metric.closedBall 0 1
    have hT : IsCompact T := h.hasCompactSupport.isCompact.union (isCompact_closedBall 0 1)
    have hc : Continuous fun z => levi φ z 1 / (1 + ‖z‖ ^ 2) ^ (β / 2 - 1) := by
      have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
        (hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
      have h3 : Continuous fun z => levi φ z 1 :=
        (((h2.clm_apply continuous_const).clm_apply continuous_const).add
          ((h2.clm_apply continuous_const).clm_apply continuous_const))
      have h4 : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z => by positivity
      exact h3.div ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun z => Or.inl (h4 z)) fun z => by positivity
    obtain ⟨z₀, -, hz₀⟩ := hT.exists_isMinOn ⟨0, Or.inr (by simp)⟩ hc.continuousOn
    have hp := h.levi_pos z₀ one_ne_zero
    refine ⟨min (levi φ z₀ 1 / (1 + ‖z₀‖ ^ 2) ^ (β / 2 - 1)) (min 1 ((1 / 2) ^ (β / 2 - 1))),
      lt_min (by positivity) (lt_min one_pos (by positivity)), fun z => ?_⟩
    by_cases hz : z ∈ T
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_left _ _).trans (hz₀ hz)
    have hz1 : 1 < ‖z‖ := not_le.1 fun h => hz (Or.inr (mem_closedBall_zero_iff.2 h))
    have h3 : φ =ᶠ[𝓝 z] fun z => ‖z‖ ^ β := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hz (Or.inl h)] with x hx
      exact sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun z => φ z - ‖z‖ ^ β) hx)
    have h4 : ‖z‖ ^ (β - 2) = (‖z‖ ^ 2) ^ (β / 2 - 1) := by
      rw [← norm_rpow_eq]
      congr 1
      ring
    have h5 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ hz1 two_ne_zero
    rw [levi_congr h3, levi_norm_rpow (norm_pos_iff.1 (one_pos.trans hz1)), norm_one, h4]
    have h6 : min 1 ((1 / 2) ^ (β / 2 - 1)) * (1 + ‖z‖ ^ 2) ^ (β / 2 - 1) ≤
        (‖z‖ ^ 2) ^ (β / 2 - 1) := by
      rcases le_total 0 (β / 2 - 1) with h7 | h7
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) h7
      · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
        rw [one_mul]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h7
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (h6.trans ?_)
    have h8 : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le
    have h9 : 0 ≤ (‖z‖ ^ 2) ^ (β / 2 - 1) := by positivity
    nlinarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0 1)
    rwa [norm_one, mul_one] at this
  have h1 : ∀ z : ℂ, 1 ≤ (1 + ‖z‖ ^ 2) ^ (β / 2) := fun z =>
    Real.one_le_rpow (by linarith [sq_nonneg ‖z‖]) (by linarith)
  refine ⟨min k₀ ((1 / 2) ^ (β / 2)), lt_min hk₀ (by positivity), C + D + β + 1, h.contDiff,
    fun z => ?_, fun z => ?_, fun z w => ?_, fun z w => ?_⟩
  · have h2 : (1 / 2) ^ (β / 2) * (1 + ‖z‖ ^ 2) ^ (β / 2) ≤ ‖z‖ ^ β + 1 := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      rcases le_total 1 ‖z‖ with h3 | h3
      · have h4 : (1 / 2 * (1 + ‖z‖ ^ 2)) ^ (β / 2) ≤ (‖z‖ ^ 2) ^ (β / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith [one_le_pow₀ (n := 2) h3]) (by linarith)
        rw [e]
        linarith
      · have h4 : (1 / 2 * (1 + ‖z‖ ^ 2)) ^ (β / 2) ≤ 1 :=
          Real.rpow_le_one (by positivity) (by linarith [pow_le_one₀ (n := 2) (norm_nonneg z) h3])
            (by linarith)
        have : 0 ≤ ‖z‖ ^ β := by positivity
        linarith
    have h3 := (mul_le_mul_of_nonneg_right (min_le_right k₀ _)
      (zero_le_one.trans (h1 z))).trans h2
    linarith [(abs_le.1 (hC z)).1]
  · have h2 : ‖z‖ ^ β ≤ (1 + ‖z‖ ^ 2) ^ (β / 2) := by
      rw [e]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : |φ z| ≤ C + ‖z‖ ^ β := by
      have := abs_add_le (φ z - ‖z‖ ^ β) (‖z‖ ^ β)
      rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ β)] at this
      linarith [hC z]
    nlinarith [h1 z]
  · have h2 : 1 ≤ (1 + ‖z‖ ^ 2) ^ (β / 2 - 1 / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖z‖]) (by linarith)
    have h3 : |fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w| ≤
        β * (1 + ‖z‖ ^ 2) ^ (β / 2 - 1 / 2) * ‖w‖ := by
      have h4 : ‖z‖ ^ (β - 1) ≤ (1 + ‖z‖ ^ 2) ^ (β / 2 - 1 / 2) := by
        rw [show β - 1 = 2 * (β / 2 - 1 / 2) by ring, norm_rpow_eq]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have h5 : ‖z‖ ^ (β - 2) * ‖z‖ = ‖z‖ ^ (β - 1) := by
        rcases eq_or_ne z 0 with rfl | hz
        · simp [(sub_pos.2 hβ).ne']
        · rw [← Real.rpow_add_one (norm_pos_iff.2 hz).ne']
          congr 1
          ring
      rw [fderiv_norm_rpow' hβ, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ β * ‖z‖ ^ (β - 2) * (‖z‖ * ‖w‖) := by
            gcongr
            exact abs_real_inner_le_norm z w
        _ = β * (‖z‖ ^ (β - 2) * ‖z‖) * ‖w‖ := by ring
        _ ≤ _ := by
          rw [h5]
          gcongr
    have h4 := abs_add_le (fderiv ℝ φ z w - fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w)
      (fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w)
    rw [sub_add_cancel] at h4
    have h5 : D * ‖w‖ ≤ D * (1 + ‖z‖ ^ 2) ^ (β / 2 - 1 / 2) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD0 h2) (norm_nonneg w)
    have h6 : 0 ≤ (C + 1) * (1 + ‖z‖ ^ 2) ^ (β / 2 - 1 / 2) * ‖w‖ := by positivity
    linarith [hD z w]
  · have h2 := hk z
    rw [levi_eq_laplacian hφ2, norm_one, one_pow, one_mul] at h2
    rw [levi_eq_laplacian hφ2, mul_comm (‖w‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)).trans h2) (by positivity)

/-- The function `u` on the complex line grows at most like `(1 + |z| ^ 2) ^ γ`, up to a logarithm,
as does its differential. -/
structure IsDominated (γ K : ℝ) (u : ℂ → ℝ) : Prop where
  differentiable : Differentiable ℝ u
  abs_le : ∀ z, |u z| ≤ K * ((1 + Real.log (1 + ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) ^ γ)
  abs_fderiv_le : ∀ z w, |fderiv ℝ u z w| ≤
    K * ((1 + Real.log (1 + ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) ^ (γ - 1 / 2) * ‖w‖)

namespace IsDominated

variable {γ K K' : ℝ} {u w : ℂ → ℝ}

theorem log_nonneg (z : ℂ) : 0 ≤ Real.log (1 + ‖z‖ ^ 2) :=
  Real.log_nonneg (by linarith [sq_nonneg ‖z‖])

theorem mono (h : IsDominated γ K u) (hK : K ≤ K') : IsDominated γ K' u := by
  have := log_nonneg
  exact ⟨h.differentiable, fun z => (h.abs_le z).trans (mul_le_mul_of_nonneg_right hK (by
    have := log_nonneg z; positivity)), fun z w => (h.abs_fderiv_le z w).trans
      (mul_le_mul_of_nonneg_right hK (by have := log_nonneg z; positivity))⟩

theorem add (hu : IsDominated γ K u) (hw : IsDominated γ K' w) :
    IsDominated γ (K + K') fun z => u z + w z := by
  refine ⟨hu.differentiable.add hw.differentiable, fun z => ?_, fun z v => ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hu.abs_le z) (hw.abs_le z))
  · rw [fderiv_fun_add (hu.differentiable z) (hw.differentiable z), add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hu.abs_fderiv_le z v) (hw.abs_fderiv_le z v))

theorem const_mul (h : IsDominated γ K u) (c : ℝ) : IsDominated γ (|c| * K) fun z => c * u z := by
  refine ⟨h.differentiable.const_mul c, fun z => ?_, fun z v => ?_⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.abs_le z) (abs_nonneg c)
  · rw [fderiv_const_mul (h.differentiable z), smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.abs_fderiv_le z v) (abs_nonneg c)

end IsDominated

theorem IsOfOrder.isDominated {γ k K : ℝ} {u : ℂ → ℝ} (h : IsOfOrder γ k K u) :
    IsDominated γ K u := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h.abs_le 0)
  have h1 : ∀ (z : ℂ) {a : ℝ}, 0 ≤ a → K * a ≤ K * ((1 + Real.log (1 + ‖z‖ ^ 2)) * a) :=
    fun z a ha => mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha (by linarith [IsDominated.log_nonneg z])) hK
  refine ⟨h.contDiff.differentiable (by simp), fun z => (h.abs_le z).trans (h1 z (by positivity)),
    fun z w => (h.abs_fderiv_le z w).trans ?_⟩
  rw [mul_assoc, mul_assoc (1 + _)]
  exact h1 z (by positivity)

/-- The derivative of a power by the exponent. -/
theorem isDominated_log_mul {γ G : ℝ} (h : 1 / 2 ≤ γ) (hG : γ ≤ G) :
    IsDominated γ (2 * G + 2) fun z => Real.log (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ γ := by
  have hn : Differentiable ℝ fun z : ℂ => 1 + ‖z‖ ^ 2 :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp)).const_add 1
  have hp : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z => by positivity
  have hg : Differentiable ℝ fun z : ℂ => (1 + ‖z‖ ^ 2) ^ γ :=
    hn.rpow_const fun z => Or.inl (hp z)
  refine ⟨(hn.log hp).mul hg, fun z => ?_, fun z w => ?_⟩
  · have h1 := IsDominated.log_nonneg z
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  · have h1 := IsDominated.log_nonneg z
    have h2 : HasFDerivAt (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) _ z :=
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log (hp z)
    have h3 : fderiv ℝ (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ γ) z w =
        2 * (1 + γ * Real.log (1 + ‖z‖ ^ 2)) * ((1 + ‖z‖ ^ 2) ^ (γ - 1) * ⟪z, w⟫_ℝ) := by
      rw [fderiv_fun_mul h2.differentiableAt (hg z), h2.fderiv, add_apply, smul_apply,
        fderiv_one_add_rpow, Real.rpow_sub_one (hp z)]
      simp
      field_simp
      ring
    have h4 := (abs_real_inner_le_norm z w).trans
      (mul_le_mul_of_nonneg_right (norm_le_rpow z) (norm_nonneg w))
    have h5 : (1 + ‖z‖ ^ 2) ^ (γ - 1 / 2) =
        (1 + ‖z‖ ^ 2) ^ (γ - 1) * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have h6 : 0 ≤ 1 + γ * Real.log (1 + ‖z‖ ^ 2) := by positivity
    rw [h3, h5, abs_mul, abs_of_nonneg (by positivity), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 + ‖z‖ ^ 2) ^ (γ - 1))]
    calc _ ≤ 2 * (1 + γ * Real.log (1 + ‖z‖ ^ 2)) *
          ((1 + ‖z‖ ^ 2) ^ (γ - 1) * ((1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w‖)) := by gcongr
      _ = 2 * (1 + γ * Real.log (1 + ‖z‖ ^ 2)) *
          ((1 + ‖z‖ ^ 2) ^ (γ - 1) * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w‖) := by ring
      _ ≤ (2 * G + 2) * (1 + Real.log (1 + ‖z‖ ^ 2)) *
          ((1 + ‖z‖ ^ 2) ^ (γ - 1) * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hG h1]
      _ = _ := by ring

end SymplecticKhovanov
