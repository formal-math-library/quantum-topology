/-
The average of the integral from width zero near the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalInsertion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalMovedFeet

/-!
# The averaged integral from width zero

A form on a tube times the widths is read, by a retraction, as a form small of exponent one at
the centre heights.  Its integral from width zero, averaged over feet moved by the width, is small
of exponent two at the embedded feet.  Feet more than some widths apart give the width over the
scale squared, feet closer the power of the inverse distance of the moved feet, whose average is
that of the inverse width.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsFootTame`: tame velocities of feet and width.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_abs_mollify_baseIntegral_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold Metric MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- **Tame velocities of feet and width**: scaling them up to the scale and the order. -/
def IsFootTame (C : ℝ) (v : E × E) (w : ℝ) (U : Fin q → (E × E) × ℝ) : Prop :=
  ∀ i, ‖(U i).1‖ ≤ C ∧ ∃ lam : ℝ, |lam| * √(windowScale v w) ≤ C ∧
    ‖(U i).1.1 - (U i).1.2 - lam • (v.1 - v.2)‖ ≤ C * windowScale v w ∧
    |(U i).2 - lam * w| ≤ C * heightOrder v w

/-- The feet and width of tame velocities at the diagonal are tame. -/
theorem IsDiagonalTame.isFootTame {C : ℝ} {v : E × E} {h : ℝ × ℝ × ℝ}
    {u : Fin q → (E × E) × (ℝ × ℝ × ℝ)} (hu : IsDiagonalTame C v h u) :
    IsFootTame C v h.2.2 fun i => ((u i).1, (u i).2.2.2) := fun i => by
  obtain ⟨h1, lam, h2, h3, h4⟩ := hu i
  refine ⟨h1, lam, h2, h3, le_trans ?_ h4⟩
  exact ((norm_snd_le _).trans (norm_snd_le ((u i).2 - lam • h)) :)

/-- Feet more than some widths apart give the width over the scale, closer feet the power of the
inverse of the distance of the moved feet. -/
theorem insertion_time_bound {a d w t K L : ℝ} (n : ℕ) (hd : 0 ≤ d) (hw : w ∈ Ioc 0 1)
    (ht : t ∈ Ioc 0 w) (ha : a ∈ Ioc 0 1) (hK : 0 ≤ K) (hL : 1 ≤ L) (had : d ≤ a + L * w) :
    w * ((t / (a + t) ^ 2 + 1) * (K * (d + w) / (a + t)) ^ n) ≤
      (w / min (d + w) (√w)) ^ 2 * (32 * (4 * K) ^ n +
        2 * (2 * L + 1) ^ 2 * (K * (2 * L + 1)) ^ n * (w ^ (n + 1) * (a ^ (n + 1))⁻¹)) := by
  obtain ⟨hw0, hw1⟩ := hw
  obtain ⟨ha0, ha1⟩ := ha
  have hS : 0 < d + w := by linarith
  have hσ : 0 < a + t := by linarith [ht.1]
  set γ := w / min (d + w) (√w)
  have hγ : w / (d + w) ≤ γ :=
    div_le_div_of_nonneg_left hw0.le (lt_min hS (Real.sqrt_pos.2 hw0)) (min_le_left _ _)
  have hγ' : w / √w ≤ γ := div_le_div_of_nonneg_left hw0.le (lt_min hS (Real.sqrt_pos.2 hw0))
    (min_le_right _ _)
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  rcases le_or_gt (2 * L * w) d with hfar | hnear
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (sq_nonneg γ))
    have h4 : (d + w) / 4 ≤ a + t := by nlinarith [ht.1]
    have h1 : t / (a + t) ^ 2 ≤ 16 * (w / (d + w) ^ 2) := by
      rw [show 16 * (w / (d + w) ^ 2) = w / ((d + w) / 4) ^ 2 by field_simp; ring]
      exact div_le_div₀ hw0.le ht.2 (by positivity) (pow_le_pow_left₀ (by positivity) h4 2)
    have h2 : K * (d + w) / (a + t) ≤ 4 * K := by
      rw [div_le_iff₀ hσ]
      nlinarith
    have h3 : w * (16 * (w / (d + w) ^ 2) + 1) ≤ 32 * γ ^ 2 := by
      have e1 := pow_le_pow_left₀ (by positivity) hγ 2
      have e2 := pow_le_pow_left₀ (by positivity) hγ' 2
      rw [div_pow, Real.sq_sqrt hw0.le, sq, mul_div_assoc, div_self hw0.ne', mul_one] at e2
      rw [show w * (16 * (w / (d + w) ^ 2) + 1) = 16 * (w / (d + w)) ^ 2 + w by field_simp]
      nlinarith
    calc _ ≤ w * ((16 * (w / (d + w) ^ 2) + 1) * (4 * K) ^ n) := by gcongr
      _ = w * (16 * (w / (d + w) ^ 2) + 1) * (4 * K) ^ n := by ring
      _ ≤ 32 * γ ^ 2 * (4 * K) ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (sq_nonneg γ))
    have hSw : d + w ≤ (2 * L + 1) * w := by linarith
    have hone : 1 ≤ (2 * L + 1) ^ 2 * γ ^ 2 := by
      rw [← mul_pow]
      refine one_le_pow₀ (le_trans ?_ (mul_le_mul_of_nonneg_left hγ (by linarith)))
      rw [mul_div_assoc', le_div_iff₀ hS, one_mul]
      exact hSw
    have h1 : t / (a + t) ^ 2 + 1 ≤ 2 * a⁻¹ := by
      have e : t / (a + t) ^ 2 ≤ a⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ha0]
        nlinarith [ht.1]
      linarith [(one_le_inv₀ ha0).2 ha1]
    have h2 : K * (d + w) / (a + t) ≤ K * (2 * L + 1) * w * a⁻¹ := by
      rw [← div_eq_mul_inv, mul_assoc K]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hSw hK) ha0
        (le_add_of_nonneg_right ht.1.le)
    calc _ ≤ w * (2 * a⁻¹ * (K * (2 * L + 1) * w * a⁻¹) ^ n) := by gcongr
      _ = 1 * (2 * (K * (2 * L + 1)) ^ n * (w ^ (n + 1) * (a ^ (n + 1))⁻¹)) := by
          rw [mul_pow, mul_pow _ w, inv_pow, pow_succ, pow_succ a, mul_inv]
          ring
      _ ≤ (2 * L + 1) ^ 2 * γ ^ 2 *
          (2 * (K * (2 * L + 1)) ^ n * (w ^ (n + 1) * (a ^ (n + 1))⁻¹)) :=
          mul_le_mul_of_nonneg_right hone (by positivity)
      _ = _ := by ring

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E} {κ : E → F}
  {O O' : Set (E × E)} {V : Set F} {ρ L : ℝ}
  (hmove : ∀ v ∈ O', ∀ w ∈ Icc 0 ρ, ∀ ξ : F × F,
    ‖ξ‖ ≤ 1 → (κ v.1 + w • ξ.1 ∈ V ∧ κ v.2 + w • ξ.2 ∈ V ∧ movedFeet g κ v w ξ ∈ O) ∧
    ‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2 - (v.1 - v.2)‖ ≤ L * w ∧
    ∀ (u : E × E) (b lam : ℝ), ‖movedVelocity g κ v w ξ u b‖ ≤ L * (‖u‖ + |b|) ∧
      ‖(movedVelocity g κ v w ξ u b).1 - (movedVelocity g κ v w ξ u b).2 -
          lam • ((movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2)‖ ≤
        L * (windowScale v w * ‖u‖ + ‖u.1 - u.2 - lam • (v.1 - v.2)‖ + |b - lam * w| +
          |lam| * windowScale v w ^ 2))

include hmove in
/-- Tame velocities of feet and width move to ones tame at the scale, at any part of the width. -/
theorem exists_movedVelocity_tame {C : ℝ} {v : E × E} (hv : v ∈ O') {w σ : ℝ}
    (hw : w ∈ Ioc 0 ρ) (hS : windowScale v w ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    {ξ : F × F} (hξ : ‖ξ‖ ≤ 1) {U : Fin q → (E × E) × ℝ} (hU : IsFootTame C v w U) (i : Fin q) :
    ∃ lam : ℝ, |lam| * √(windowScale v w) ≤ C ∧ |(U i).2 - lam * w| ≤ C * heightOrder v w ∧
      ‖movedVelocity g κ v (σ * w) ξ (U i).1 (σ * (U i).2)‖ ≤ 4 * L * C ∧
      ‖(movedVelocity g κ v (σ * w) ξ (U i).1 (σ * (U i).2)).1 -
          (movedVelocity g κ v (σ * w) ξ (U i).1 (σ * (U i).2)).2 -
          lam • ((movedFeet g κ v (σ * w) ξ).1 - (movedFeet g κ v (σ * w) ξ).2)‖ ≤
        4 * L * C * windowScale v w := by
  obtain ⟨h1, lam, h2, h3, h4⟩ := hU i
  refine ⟨lam, h2, h4, ?_⟩
  set S := windowScale v w with hSd
  have hw0 := hw.1
  have hS0 : 0 < S := windowScale_pos hw0
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  have hσw : σ * w ∈ Icc 0 ρ :=
    ⟨mul_nonneg hσ.1 hw0.le, (mul_le_of_le_one_left hw0.le hσ.2).trans hw.2⟩
  obtain ⟨-, -, hvel⟩ := hmove v hv _ hσw ξ hξ
  obtain ⟨hn, hdiff⟩ := hvel (U i).1 (σ * (U i).2) lam
  have hSσ : windowScale v (σ * w) ≤ S :=
    add_le_add le_rfl (mul_le_of_le_one_left hw0.le hσ.2)
  have hSσ0 : 0 ≤ windowScale v (σ * w) := add_nonneg (norm_nonneg _) hσw.1
  have hs : √S ≤ 1 := Real.sqrt_le_one.2 hS
  have hlamS : |lam| * S ≤ C := by
    refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [Real.sq_sqrt hS0.le, Real.sqrt_nonneg S]
  have horder : heightOrder v w ≤ S := min_le_left _ _
  have hb : |σ * (U i).2| ≤ 2 * C := by
    rw [abs_mul, abs_of_nonneg hσ.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans ?_
    have h5 : |lam * w| ≤ C := by
      rw [abs_mul, abs_of_pos hw0]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (abs_nonneg _)).trans hlamS
    calc |(U i).2| = |((U i).2 - lam * w) + lam * w| := by rw [sub_add_cancel]
      _ ≤ C * heightOrder v w + C := (abs_add_le _ _).trans (add_le_add h4 h5)
      _ ≤ 2 * C := by nlinarith
  refine ⟨hn.trans ?_, hdiff.trans ?_⟩
  · calc L * (‖(U i).1‖ + |σ * (U i).2|) ≤ L * (C + 2 * C) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 hb) hL
      _ ≤ _ := by nlinarith [mul_nonneg hL hC]
  · have e1 : windowScale v (σ * w) * ‖(U i).1‖ ≤ C * S := by
      rw [mul_comm C]
      exact mul_le_mul hSσ h1 (norm_nonneg _) hS0.le
    have e2 : |σ * (U i).2 - lam * (σ * w)| ≤ C * S := by
      rw [show σ * (U i).2 - lam * (σ * w) = σ * ((U i).2 - lam * w) by ring, abs_mul,
        abs_of_nonneg hσ.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans h4).trans
        (mul_le_mul_of_nonneg_left horder hC)
    have e3 : |lam| * windowScale v (σ * w) ^ 2 ≤ C * S :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSσ0 hSσ 2) (abs_nonneg _)).trans
        (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlamS hS0.le)
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add e1 h3) e2) e3) hL).trans_eq ?_
    ring

variable {ρ₀ : ℝ} {A : Set (F × F)}
  {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {e : (F × F) × ℝ → ((F × F) × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  (he : ∀ y ∈ V ×ˢ V, ∀ t ∈ Ioc 0 ρ₀, ∀ W : Fin (q + 1) → (F × F) × ℝ, e (y, t) W =
    D ((g y.1, g y.2), centreHeights t) fun i =>
      ((fderiv ℝ g y.1 (W i).1.1, fderiv ℝ g y.2 (W i).1.2), (W i).2 • centreHeights 1))

variable [MeasurableSpace F] {μ : Measure (F × F)}
  {φ : F × F → ℝ} {Mφ C₀ : ℝ}

include hmove he in
/-- **The averaged integral from width zero is small of exponent two.** -/
theorem exists_abs_mollify_baseIntegral_le (hD : IsDiagonalSmall O wrongHeights 1 D)
    (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀) (hL : 1 ≤ L) (hC₀ : 0 ≤ C₀) (hVA : V ×ˢ V ⊆ A)
    (hφ : ∀ ξ, |φ ξ| ≤ Mφ) (hsupp : ∀ ξ, φ ξ ≠ 0 → ‖ξ‖ < 1)
    (hball : MeasurableSet (ball (0 : F × F) 1)) (hμ : μ (ball 0 1) ≠ ⊤)
    (havg : ∀ v ∈ O', ∀ w ∈ Ioc 0 ρ₀,
      IntegrableOn (fun ξ => (‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖ ^ (q + 1))⁻¹)
          (ball 0 1) μ ∧
      ∫ ξ in ball 0 1, (‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖ ^ (q + 1))⁻¹ ∂μ ≤
        C₀ * (w ^ (q + 1))⁻¹ ∧
      ∀ᵐ ξ ∂μ.restrict (ball 0 1), (movedFeet g κ v w ξ).1 ≠ (movedFeet g κ v w ξ).2)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v ∈ O', ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ U : Fin q → (E × E) × ℝ, IsFootTame C v w U →
        |mollify φ μ (liftForm (baseIntegral A w e)) ((κ v.1, κ v.2), w)
            fun i => ((fderiv ℝ κ v.1 (U i).1.1, fderiv ℝ κ v.2 (U i).1.2), (U i).2)| ≤
          ε * (w / heightOrder v w) ^ 2 := by
  set K := 4 * L * (|C| + 1) + L + 1 with hKd
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hφ 0)
  set Kf := 32 * (4 * K) ^ q
  set Kn := 2 * (2 * L + 1) ^ 2 * (K * (2 * L + 1)) ^ q
  have hK : 0 < K := by positivity
  set T := Mφ * (Kf * μ.real (ball 0 1) + Kn * C₀) + 1
  have hT : 0 < T := by positivity
  obtain ⟨r₀, hr₀, hins⟩ := hD.exists_insertion_le K (ε := ε / T) (by positivity)
  set r := min (min (r₀ / (L + 1)) (1 / (2 * (L + 1)))) (min ρ ρ₀)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min hρ hρ₀)
  refine ⟨r, hr, fun v hv hd w hw U hU => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  have hrr : r ≤ r₀ / (L + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 / (2 * (L + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hrr hr1
  have hwρ : w ∈ Ioc 0 ρ :=
    ⟨hw0, hwr.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hwρ₀ : w ≤ ρ₀ := hwr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : r ≤ 1 / 2 := by nlinarith
  have hS1 : windowScale v w ≤ 1 := by
    rw [windowScale]
    linarith
  obtain ⟨hint, hbd, hne⟩ := havg v hv w ⟨hw0, hwρ₀⟩
  set γ := w / heightOrder v w
  set a : F × F → ℝ := fun ξ => ‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖
  set G : F × F → ℝ := fun ξ => γ ^ 2 * (Kf + Kn * (w ^ (q + 1) * (a ξ ^ (q + 1))⁻¹))
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => by positivity
  have hGi : IntegrableOn G (ball 0 1) μ :=
    ((integrableOn_const hμ).add ((hint.const_mul _).const_mul _)).const_mul _
  have hGb : ∫ ξ in ball 0 1, G ξ ∂μ ≤ γ ^ 2 * (Kf * μ.real (ball 0 1) + Kn * C₀) := by
    have hci : IntegrableOn (fun _ : F × F => Kf) (ball 0 1) μ := integrableOn_const hμ
    rw [integral_const_mul, integral_add hci ((hint.const_mul _).const_mul _),
      setIntegral_const, integral_const_mul, integral_const_mul, smul_eq_mul, mul_comm (μ.real _)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (by positivity))) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
    field_simp
  refine (abs_integral_apply_le
    (g := (ball (0 : F × F) 1).indicator fun ξ => Mφ * (ε / T * G ξ))
    ((integrable_indicator_iff hball).2 ((hGi.const_mul _).const_mul _))
    (indicator_nonneg fun ξ _ => mul_nonneg hMφ (mul_nonneg (by positivity) (hG0 ξ))) _ ?_).trans ?_
  swap
  · rw [integral_indicator hball, integral_const_mul, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGb (by positivity)) hMφ).trans ?_
    rw [show Mφ * (ε / T * (γ ^ 2 * (Kf * μ.real (ball 0 1) + Kn * C₀))) =
      ε * γ ^ 2 * (Mφ * (Kf * μ.real (ball 0 1) + Kn * C₀) / T) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hT).2 (lt_add_one _).le)
  filter_upwards [(ae_restrict_iff' hball).1 hne] with ξ hξne
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul]
  by_cases hξ0 : φ ξ = 0
  · rw [hξ0, abs_zero, zero_mul]
    exact indicator_nonneg (fun ξ _ => mul_nonneg hMφ (mul_nonneg (by positivity) (hG0 ξ))) _
  have hξb : ξ ∈ ball (0 : F × F) 1 := mem_ball_zero_iff.2 (hsupp ξ hξ0)
  rw [indicator_of_mem hξb]
  refine mul_le_mul (hφ ξ) ?_ (abs_nonneg _) hMφ
  obtain ⟨⟨hV₁, hV₂, hOξ⟩, hdist, -⟩ := hmove v hv w ⟨hw0.le, hwρ.2⟩ ξ (hsupp ξ hξ0).le
  set y' : F × F := (κ v.1, κ v.2) + w • ξ with hy'
  have hyV : y' ∈ V ×ˢ V := ⟨hV₁, hV₂⟩
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, liftForm,
    widthTranslation_apply, ← hy', baseIntegral, indicator_of_mem (hVA hyV)]
  rw [intervalIntegral.integral_of_le hw0.le]
  refine (abs_integral_apply_le (g := fun _ => ε / T * G ξ / w) (integrable_const _)
    (fun _ => div_nonneg (mul_nonneg (by positivity) (hG0 ξ)) hw0.le) _
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))).trans_eq ?_
  swap
  · rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
      sub_zero, max_eq_left hw0.le]
    field_simp
  rw [timeInsertion_apply, he y' hyV t ⟨ht.1, ht.2.trans hwρ₀⟩]
  choose lam hlam hlamw hβn hβd using exists_movedVelocity_tame hmove hv hwρ hS1
    (σ := 1) ⟨zero_le_one, le_rfl⟩ (zero_le_one.trans hL) (hsupp ξ hξ0).le hU
  simp only [one_mul] at hβn hβd
  set β : Fin q → E × E := fun i => movedVelocity g κ v w ξ (U i).1 (U i).2
  have hC4 : 4 * L * C ≤ K := by
    rw [hKd]
    nlinarith [le_abs_self C]
  have hdA : |‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖ - ‖v.1 - v.2‖| ≤ L * w :=
    (abs_norm_sub_norm_le _ _).trans hdist
  rw [abs_le] at hdA
  have hLw : L * w ≤ L * r := mul_le_mul_of_nonneg_left hwr (by linarith)
  have hσS : windowScale (movedFeet g κ v w ξ) t ≤ K * windowScale v w := by
    rw [windowScale, windowScale, hKd]
    have h1 : 0 ≤ 4 * L * (|C| + 1) * (‖v.1 - v.2‖ + w) := by positivity
    have h2 : 0 ≤ L * ‖v.1 - v.2‖ := by positivity
    linarith [ht.2, hdA.2]
  have h := hins (movedFeet g κ v w ξ) hOξ (by linarith) t ⟨ht.1, by nlinarith [ht.2]⟩
    (windowScale v w) hσS β lam fun i => ⟨(hβn i).trans hC4,
      (hlam i).trans (by rw [hKd]; nlinarith [le_abs_self C, abs_nonneg C]),
      (hβd i).trans (mul_le_mul_of_nonneg_right hC4 (windowScale_pos hw0).le)⟩
  refine (le_of_eq ?_).trans (h.trans ?_)
  · refine congrArg abs (congrArg (D (movedFeet g κ v w ξ, centreHeights t))
      (funext (Fin.cases ?_ fun i => ?_)))
    · simp
    · simp [β, movedVelocity, hy', widthTranslation_apply]
  · rw [le_div_iff₀ hw0, mul_assoc (ε / T), mul_assoc (ε / T)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    exact insertion_time_bound q (norm_nonneg (v.1 - v.2)) ⟨hw0, by linarith⟩ ht
      ⟨norm_pos_iff.2 (sub_ne_zero.2 (hξne hξb)), by nlinarith⟩ hK.le hL (by linarith)

end QuantisationTheory.BVBFV.SeamRegularisation

end
