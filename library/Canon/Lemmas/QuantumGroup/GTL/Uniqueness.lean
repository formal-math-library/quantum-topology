/-
The monodromy determines a regular function with non-congruent poles and zeros.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniqueness in the inverse monodromy problem

Two regular functions with the same residue at infinity, units outside one non-congruent set and
with the same monodromy are equal.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {ξ₁ ξ₂ : ℂ → R} {a : R} {P : Finset ℂ}

/-- The ratio of two regular functions with the same residue is `1 + O(u⁻²)` at infinity. -/
theorem IsRegular.exists_ratio_bound (h₁ : IsRegular ξ₁ a P) (h₂ : IsRegular ξ₂ a P) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ z : ℂ, L < ‖z‖ →
      ‖ξ₁ z * Ring.inverse (ξ₂ z) - 1‖ ≤ C * (‖z‖ ^ 2)⁻¹ := by
  obtain ⟨φ₁, hφ₁, e₁, d₁, L₁, hL₁⟩ := h₁.atInfty
  obtain ⟨φ₂, hφ₂, e₂, d₂, L₂, hL₂⟩ := h₂.atInfty
  set D : ℂ → R := fun t => φ₁ t * Ring.inverse (φ₂ t) with hDdef
  have hinv : AnalyticAt ℂ (fun t => Ring.inverse (φ₂ t)) 0 :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : Rˣ)).comp_of_eq hφ₂ (by simpa using e₂)
  have hD : AnalyticAt ℂ D 0 := hφ₁.mul hinv
  have hD0 : D 0 = 1 := by simp [hDdef, e₁, e₂]
  have hu : ∀ᶠ t in 𝓝 (0 : ℂ), IsUnit (φ₂ t) := by
    have : {x : R | IsUnit x} ∈ 𝓝 (φ₂ 0) := Units.isOpen.mem_nhds (by simp [e₂])
    exact hφ₂.continuousAt.eventually_mem this
  have hD1 : deriv D 0 = 0 := by
    have h := hD.differentiableAt.hasDerivAt.fun_mul d₂
    rw [hD0, e₂, one_mul, mul_one] at h
    have heq : (fun t => D t * φ₂ t) =ᶠ[𝓝 0] φ₁ := hu.mono fun t ht => by
      simp [hDdef, mul_assoc, Ring.inverse_mul_cancel _ ht]
    have := (h.congr_of_eventuallyEq heq.symm).unique d₁
    exact add_eq_right.1 this
  have hd : AnalyticAt ℂ (dslope (dslope D 0) 0) 0 := analyticAt_dslope (analyticAt_dslope hD)
  have hev := hd.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨‖dslope (dslope D 0) 0 0‖ + 1, max (max L₁ L₂) δ⁻¹, by positivity, fun z hz => ?_⟩
  simp only [max_lt_iff] at hz
  obtain ⟨⟨hz1, hz2⟩, hzδ⟩ := hz
  have ht : dist z⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hδ hzδ
  have e := sub_smul_dslope D 0 z⁻¹
  have e' := sub_smul_dslope (dslope D 0) 0 z⁻¹
  rw [dslope_same, hD1, sub_zero, sub_zero] at e'
  rw [hD0, ← e', sub_zero, smul_smul] at e
  rw [hL₁ z hz1, hL₂ z hz2]
  change ‖D z⁻¹ - 1‖ ≤ _
  rw [← e, norm_smul, norm_mul, norm_inv, ← sq, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hball ht).le (by positivity)

omit [CompleteSpace R] in
/-- The partial regularised products differ by the products of the ratio. -/
theorem regPartial_ratio (h₂ : ∀ u ∉ P, IsUnit (ξ₂ u)) (η : ℂ) {u : ℂ}
    (hu : u ∈ regSet η P) (N : ℕ) :
    regPartial η ξ₁ a N u = regPartial η ξ₂ a N u *
      ∏ n ∈ range N, ξ₁ (u + η * (n + 1)) * Ring.inverse (ξ₂ (u + η * (n + 1))) := by
  rw [regPartial, regPartial, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun n _ => ?_
  rw [mul_comm (ξ₁ _), ← mul_assoc, Ring.mul_inverse_cancel _ (h₂ _ (hu n)), one_mul]

/-- The products of the ratios along `u + η n` tend to the ratio of the regularised products. -/
theorem IsRegular.tendsto_ratio (h₁ : IsRegular ξ₁ a P) (h₂ : IsRegular ξ₂ a P)
    (u₂ : ∀ u ∉ P, IsUnit (ξ₂ u)) {η : ℂ} (hη : η = 1 ∨ η = -1) {u : ℂ}
    (hu : u ∈ regSet η P) :
    Tendsto (fun N => ∏ n ∈ range N, ξ₁ (u + η * (n + 1)) * Ring.inverse (ξ₂ (u + η * (n + 1))))
      atTop (𝓝 (Ring.inverse (regProd η ξ₂ a u) * regProd η ξ₁ a u)) := by
  obtain ⟨G, hG⟩ := h₂.isUnit_regProd hη hu fun n => u₂ _ (hu n)
  have hi : Tendsto (fun N => Ring.inverse (regPartial η ξ₂ a N u)) atTop
      (𝓝 (Ring.inverse (regProd η ξ₂ a u))) := by
    have hc : Tendsto Ring.inverse (𝓝 (regProd η ξ₂ a u))
        (𝓝 (Ring.inverse (regProd η ξ₂ a u))) := hG ▸ NormedRing.inverse_continuousAt G
    exact hc.comp (h₂.tendsto_regProd hη hu)
  refine (hi.mul (h₁.tendsto_regProd hη hu)).congr fun N => ?_
  rw [regPartial_ratio (ξ₁ := ξ₁) u₂ η hu N, ← mul_assoc, Ring.inverse_mul_cancel _ ?_, one_mul]
  exact (isUnit_cexp _).mul (IsUnit.prod_iff.2 fun n _ => u₂ _ (hu n))

/-- **Uniqueness in the inverse monodromy problem.** -/
theorem IsRegular.eq_of_monodromy_eq (h₁ : IsRegular ξ₁ a P) (h₂ : IsRegular ξ₂ a P)
    (u₁ : ∀ u ∉ P, IsUnit (ξ₁ u)) (u₂ : ∀ u ∉ P, IsUnit (ξ₂ u))
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ n : ℤ, p - p' = n → n = 0)
    (h : ∀ u ∈ perSet P, monodromy ξ₁ u = monodromy ξ₂ u) {u₀ : ℂ} (hu₀ : u₀ ∉ P) :
    ξ₁ u₀ = ξ₂ u₀ := by
  classical
  set U := regSet (-1) P with hU
  set W := regSet 1 P ∩ (↑P : Set ℂ)ᶜ with hW
  have hUo : IsOpen U := isOpen_regSet (.inr rfl) P
  have hWo : IsOpen W := (isOpen_regSet (.inl rfl) P).inter P.finite_toSet.isClosed.isOpen_compl
  have hper : ∀ u, u ∈ U → u ∈ W → u ∈ perSet P := by
    intro u hu hw p hp n he
    obtain ⟨hw1, hw0⟩ := hw
    rcases n with (_ | m) | m
    · exact hw0 (by simpa [he] using hp)
    · refine hu m ?_
      rw [he, Int.ofNat_eq_natCast]
      convert hp using 1
      push_cast
      ring
    · refine hw1 m ?_
      rw [he]
      convert hp using 1
      push_cast
      ring
  have hcover : ∀ u, u ∉ U → u ∈ W := by
    intro u hu
    simp only [hU, regSet, Set.mem_ofPred_eq, not_forall, not_not] at hu
    obtain ⟨n, hn⟩ := hu
    refine ⟨fun m hm => ?_, fun hm => ?_⟩
    · have := hP _ hm _ hn ((n : ℤ) + m + 2) (by push_cast; ring)
      omega
    · have := hP _ hm _ hn ((n : ℤ) + 1) (by push_cast; ring)
      omega
  set Mm : ℂ → R := fun u => Ring.inverse (regProd (-1) ξ₂ a u) * regProd (-1) ξ₁ a u with hMm
  set Mp : ℂ → R := fun u =>
    Ring.inverse (ξ₁ u * regProd 1 ξ₁ a u) * (ξ₂ u * regProd 1 ξ₂ a u) with hMp
  have hunit : ∀ {η : ℂ}, η = 1 ∨ η = -1 → ∀ {u}, u ∈ regSet η P →
      IsUnit (regProd η ξ₁ a u) ∧ IsUnit (regProd η ξ₂ a u) := fun hη _ hu =>
    ⟨h₁.isUnit_regProd hη hu fun n => u₁ _ (hu n), h₂.isUnit_regProd hη hu fun n => u₂ _ (hu n)⟩
  have hagree : ∀ u, u ∈ U → u ∈ W → Mm u = Mp u := by
    intro u hu hw
    have hs := h u (hper u hu hw)
    rw [h₁.monodromy_eq hw.1 hu, h₂.monodromy_eq hw.1 hu] at hs
    obtain ⟨i1, i2⟩ := hunit (.inr rfl) hu
    obtain ⟨j1, -⟩ := hunit (.inl rfl) hw.1
    have k1 := (u₁ u hw.2).mul j1
    apply k1.mul_left_cancel
    apply i2.mul_left_cancel
    simp only [hMm, hMp]
    calc regProd (-1) ξ₂ a u * (ξ₁ u * regProd 1 ξ₁ a u *
          (Ring.inverse (regProd (-1) ξ₂ a u) * regProd (-1) ξ₁ a u))
        = regProd (-1) ξ₂ a u * Ring.inverse (regProd (-1) ξ₂ a u) *
          (regProd 1 ξ₁ a u * ξ₁ u * regProd (-1) ξ₁ a u) := by ring
      _ = regProd 1 ξ₂ a u * ξ₂ u * regProd (-1) ξ₂ a u := by
          rw [Ring.mul_inverse_cancel _ i2, one_mul, hs]
      _ = regProd (-1) ξ₂ a u * (ξ₁ u * regProd 1 ξ₁ a u *
            (Ring.inverse (ξ₁ u * regProd 1 ξ₁ a u) * (ξ₂ u * regProd 1 ξ₂ a u))) := by
          rw [← mul_assoc (ξ₁ u * _), Ring.mul_inverse_cancel _ k1, one_mul]
          ring
  set M : ℂ → R := fun u => if u ∈ U then Mm u else Mp u with hM
  have hMan : Differentiable ℂ M := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨G, hG⟩ := (hunit (.inr rfl) hu).2
      have : AnalyticAt ℂ Mm u :=
        ((analyticAt_inverse (𝕜 := ℂ) G).comp_of_eq (h₂.analyticAt_regProd (.inr rfl) hu)
          hG.symm).mul (h₁.analyticAt_regProd (.inr rfl) hu)
      refine (this.congr ?_).differentiableAt
      filter_upwards [hUo.mem_nhds hu] with v hv
      simp [hM, hv]
    · have hw := hcover u hu
      obtain ⟨G, hG⟩ := (u₁ u hw.2).mul (hunit (.inl rfl) hw.1).1
      have hi : AnalyticAt ℂ (fun v => Ring.inverse (ξ₁ v * regProd 1 ξ₁ a v)) u :=
        (analyticAt_inverse (𝕜 := ℂ) G).comp_of_eq
          ((h₁.analytic u hw.2).mul (h₁.analyticAt_regProd (.inl rfl) hw.1)) hG.symm
      have : AnalyticAt ℂ Mp u :=
        hi.mul ((h₂.analytic u hw.2).mul (h₂.analyticAt_regProd (.inl rfl) hw.1))
      refine (this.congr ?_).differentiableAt
      filter_upwards [hWo.mem_nhds hw] with v hv
      by_cases hv' : v ∈ U
      · simp [hM, hv', hagree v hv' hv]
      · simp [hM, hv']
  obtain ⟨C₁, L₁, hC₁, hb₁⟩ := h₁.exists_ratio_bound h₂
  obtain ⟨C₂, L₂, hC₂, hb₂⟩ := h₂.exists_ratio_bound h₁
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ P, ‖p‖ ≤ B :=
    ⟨∑ p ∈ P, ‖p‖, sum_nonneg fun _ _ => norm_nonneg _,
      fun p hp => single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp⟩
  set L : ℝ := max (max L₁ L₂) B + 2
  have hL : L₁ < L ∧ L₂ < L ∧ B < L ∧ 2 ≤ L := by
    have h1 := le_max_left L₁ L₂
    have h2 := le_max_right L₁ L₂
    have h3 := le_max_left (max L₁ L₂) B
    have h4 := le_max_right (max L₁ L₂) B
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hL1, hL2, hLB, hL2'⟩ := hL
  -- bound on the left half-plane and far from the real axis
  have hminus : ∀ u : ℂ, ∀ c : ℝ, 0 < c → u ∈ U →
      (∀ n : ℕ, L₁ < ‖u + -1 * ((n : ℂ) + 1)‖ ∧
        (c + n + 1) ^ 2 ≤ 2 * ‖u + -1 * ((n : ℂ) + 1)‖ ^ 2) →
      ‖M u - 1‖ ≤ Real.exp (C₁ * (2 / c)) - 1 := by
    intro u c hc hu hn
    simp only [hM, if_pos hu, hMm]
    refine le_of_tendsto ((h₁.tendsto_ratio h₂ u₂ (.inr rfl) hu).sub_const 1).norm
      (Eventually.of_forall fun N => (norm_prod_sub_one_le _ _).trans ?_)
    gcongr
    refine (sum_le_sum fun n _ => hb₁ _ (hn n).1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_inv_sq_le hc N fun n _ => (hn n).2) hC₁
  have hleft : ∀ u : ℂ, u.re ≤ -L → ‖M u - 1‖ ≤ Real.exp (C₁ * (2 / L)) - 1 ∧ u ∈ U := by
    intro u hu
    have hre : ∀ n : ℕ, L + n + 1 ≤ ‖u + -1 * ((n : ℂ) + 1)‖ := fun n => by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
        Complex.one_im, Complex.natCast_re]
      ring_nf
      refine le_trans ?_ (neg_le_abs _)
      linarith
    have hU' : u ∈ U := fun n hn => by
      have := hB _ hn
      linarith [hre n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨hminus u L (by linarith) hU' fun n => ⟨?_, ?_⟩, hU'⟩
    · linarith [hre n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · nlinarith [hre n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hbdd : ∃ K : ℝ, ∀ u, ‖M u‖ ≤ K := by
    obtain ⟨K₀, hK₀⟩ := ((isCompact_Icc (a := -L) (b := L)).reProdIm
      (isCompact_Icc (a := -(3 * L)) (b := 3 * L))).exists_bound_of_continuousOn
        hMan.continuous.continuousOn
    refine ⟨max K₀ (‖(1 : R)‖ + max (Real.exp (C₁ * (2 / L)) - 1)
      (Real.exp (C₂ * (2 / (L - 1))) - 1)), fun u => ?_⟩
    have fin : ∀ e : ℝ, ‖M u - 1‖ ≤ e →
        e ≤ max (Real.exp (C₁ * (2 / L)) - 1) (Real.exp (C₂ * (2 / (L - 1))) - 1) →
        ‖M u‖ ≤ max K₀ (‖(1 : R)‖ + max (Real.exp (C₁ * (2 / L)) - 1)
          (Real.exp (C₂ * (2 / (L - 1))) - 1)) := fun e he hle =>
      le_max_of_le_right (((norm_le_norm_add_norm_sub' (M u) 1)).trans (by linarith))
    rcases le_or_gt u.re (-L) with h1 | h1
    · exact fin _ (hleft u h1).1 (le_max_left _ _)
    rcases le_or_gt L u.re with h2 | h2
    · have hre : ∀ n : ℕ, L + n ≤ ‖u + (n : ℂ)‖ := fun n => by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re]
        exact le_trans (by linarith) (le_abs_self _)
      have hw : u ∈ W := ⟨fun n hn => by
          have h' := hB _ hn
          have := hre (n + 1)
          push_cast at this
          simp only [one_mul] at h'
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], fun hn => by
          have := hB _ hn
          have := hre 0
          simp only [Nat.cast_zero, add_zero] at this
          linarith⟩
      have hval : M u = Mp u := by
        by_cases hu : u ∈ U
        · simp [hM, hu, hagree u hu hw]
        · simp [hM, hu]
      refine fin (Real.exp (C₂ * (2 / (L - 1))) - 1) ?_ (le_max_right _ _)
      rw [hval]
      obtain ⟨j1, -⟩ := hunit (.inl rfl) hw.1
      have hlim : Tendsto (fun N => ∏ n ∈ range (N + 1),
          ξ₂ (u + (n : ℂ)) * Ring.inverse (ξ₁ (u + (n : ℂ)))) atTop (𝓝 (Mp u)) := by
        have := ((h₂.tendsto_ratio h₁ u₁ (.inl rfl) hw.1).const_mul
          (ξ₂ u * Ring.inverse (ξ₁ u)))
        convert this.congr fun N => ?_ using 2
        · simp only [hMp]
          rw [Ring.mul_inverse_rev]
          ring
        · rw [prod_range_succ', mul_comm]
          simp only [one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
      refine le_of_tendsto (hlim.sub_const 1).norm
        (Eventually.of_forall fun N => (norm_prod_sub_one_le _ _).trans ?_)
      gcongr
      refine (sum_le_sum fun n _ => hb₂ _ (by linarith [hre n])).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_range_inv_sq_le (by linarith) (N + 1) fun n _ => ?_) hC₂
      nlinarith [hre n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rcases le_or_gt |u.im| (3 * L) with h3 | h3
    · exact le_max_of_le_left (hK₀ u ⟨⟨h1.le, h2.le⟩, abs_le.1 h3⟩)
    · have him : ∀ n : ℕ, |u.im| ≤ ‖u + -1 * ((n : ℂ) + 1)‖ := fun n => by
        simpa using Complex.abs_im_le_norm (u + -1 * ((n : ℂ) + 1))
      refine fin _ (hminus u L (by linarith) (fun n hn => ?_) fun n => ⟨?_, ?_⟩) (le_max_left _ _)
      · have := hB _ hn
        linarith [him n]
      · linarith [him n]
      · rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
          Complex.one_im, Complex.natCast_re, Complex.add_im, Complex.mul_im, Complex.natCast_im]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rcases abs_cases u.im with ⟨he, -⟩ | ⟨he, -⟩ <;>
          nlinarith [sq_nonneg (|u.im| - L), sq_nonneg (u.re - ((n : ℝ) + 1) + |u.im|)]
  obtain ⟨K, hK⟩ := hbdd
  have hconst : ∀ u, M u = 1 := by
    intro u
    have hc : ∀ v, M v = M u := fun v => hMan.apply_eq_apply_of_bounded
      ((isBounded_iff_forall_norm_le).2 ⟨K, by rintro _ ⟨z, rfl⟩; exact hK z⟩) v u
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    refine ge_of_tendsto' (x := atTop) (f := fun t : ℕ =>
      Real.exp (C₁ * (2 / (L + t))) - 1) ?_ fun t => ?_
    · simpa using ((Real.continuous_exp.tendsto _).comp
        (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_atTop_add_const_left atTop L tendsto_natCast_atTop_atTop)).const_mul C₁)).sub_const 1
    · rw [← hc ((-(L + t) : ℝ) : ℂ)]
      have hu : ((-(L + t) : ℝ) : ℂ).re ≤ -L := by simp
      refine hminus _ (L + t) (by positivity) (hleft _ hu).2 fun n => ?_
      have : ‖((-(L + t) : ℝ) : ℂ) + -1 * ((n : ℂ) + 1)‖ = L + t + n + 1 := by
        rw [show ((-(L + t) : ℝ) : ℂ) + -1 * ((n : ℂ) + 1) = ((-(L + t + n + 1) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [this]
      exact ⟨by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
        by nlinarith⟩
  -- one step of the difference equation
  have key : ∀ {η : ℂ} (hη : η = 1 ∨ η = -1) {f g : ℂ → R}, IsRegular f a P → IsRegular g a P →
      (∀ u ∉ P, IsUnit (g u)) → ∀ {v : ℂ}, v ∈ regSet η P → v + η ∈ regSet η P →
      Ring.inverse (regProd η g a v) * regProd η f a v =
        f (v + η) * Ring.inverse (g (v + η)) *
          (Ring.inverse (regProd η g a (v + η)) * regProd η f a (v + η)) := by
    intro η hη f g hf hg hgu v hv hv'
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hf.tendsto_ratio hg hgu hη hv))
      (((hf.tendsto_ratio hg hgu hη hv').const_mul _).congr fun N => ?_)
    rw [prod_range_succ', mul_comm]
    congr 1
    · refine prod_congr rfl fun n _ => ?_
      push_cast
      ring_nf
    · simp
  have hdone : ξ₁ u₀ * Ring.inverse (ξ₂ u₀) = 1 := by
    by_cases hu : u₀ ∈ U
    · have hu1 : u₀ + 1 ∈ U := fun n hn => by
        cases n with
        | zero => exact hu₀ (by simpa using hn)
        | succ n => exact hu n (by convert hn using 1; push_cast; ring)
      have := key (.inr rfl) h₁ h₂ u₂ hu1 (by simpa using hu)
      simp only [add_neg_cancel_right] at this
      have e1 := hconst (u₀ + 1)
      have e2 := hconst u₀
      simp only [hM, if_pos hu1, if_pos hu, hMm] at e1 e2
      rw [e1, e2, mul_one] at this
      exact this.symm
    · obtain ⟨hw1, -⟩ := hcover u₀ hu
      have e2 := hconst u₀
      simp only [hM, if_neg hu, hMp] at e2
      have hu1' : u₀ + 1 ∉ P := by simpa using hw1 0
      have hu1 : u₀ + 1 ∈ W := ⟨fun n hn => hw1 (n + 1) (by convert hn using 1; push_cast; ring),
        hu1'⟩
      have e1 : Mp (u₀ + 1) = 1 := by
        have := hconst (u₀ + 1)
        by_cases hm : u₀ + 1 ∈ U
        · rw [← hagree _ hm hu1]; simpa [hM, hm] using this
        · simpa [hM, hm] using this
      have := key (.inl rfl) h₂ h₁ u₁ hw1 hu1.1
      have e1' : ξ₂ (u₀ + 1) * Ring.inverse (ξ₁ (u₀ + 1)) *
          (Ring.inverse (regProd 1 ξ₁ a (u₀ + 1)) * regProd 1 ξ₂ a (u₀ + 1)) = 1 := by
        rw [← e1, hMp]
        simp only
        rw [Ring.mul_inverse_rev]
        ring
      rw [e1'] at this
      rw [Ring.mul_inverse_rev] at e2
      have h3 : ξ₂ u₀ * Ring.inverse (ξ₁ u₀) = 1 := by
        calc ξ₂ u₀ * Ring.inverse (ξ₁ u₀) = ξ₂ u₀ * Ring.inverse (ξ₁ u₀) *
              (Ring.inverse (regProd 1 ξ₁ a u₀) * regProd 1 ξ₂ a u₀) := by rw [this, mul_one]
          _ = _ := by rw [← e2]; ring
      calc ξ₁ u₀ * Ring.inverse (ξ₂ u₀)
          = ξ₁ u₀ * (ξ₂ u₀ * Ring.inverse (ξ₁ u₀)) * Ring.inverse (ξ₂ u₀) := by rw [h3, mul_one]
        _ = (ξ₁ u₀ * Ring.inverse (ξ₁ u₀)) * (ξ₂ u₀ * Ring.inverse (ξ₂ u₀)) := by ring
        _ = 1 := by
            rw [Ring.mul_inverse_cancel _ (u₁ _ hu₀), Ring.mul_inverse_cancel _ (u₂ _ hu₀),
              one_mul]
  calc ξ₁ u₀ = ξ₁ u₀ * (Ring.inverse (ξ₂ u₀) * ξ₂ u₀) := by
        rw [Ring.inverse_mul_cancel _ (u₂ _ hu₀), mul_one]
    _ = ξ₂ u₀ := by rw [← mul_assoc, hdone, one_mul]

end QuantumGroup.GTL
