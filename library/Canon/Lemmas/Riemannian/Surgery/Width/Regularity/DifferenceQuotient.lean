/-
The estimate of translations of weak solutions of quasilinear systems in the plane.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Oscillation

/-!
# Translations of a weak solution

For a translation `s`, the equation at `z + s` less the equation at `z`, tested with
`η² (u (z + s) - u z)`, bounds `∫ η² M ^ m |P (z + s) - P z|²` and
`∫ η² M ^ (2 + m) |u (z + s) - u z|²`, `M = 1 + |P z| + |P (z + s)|`, by the lower order terms,
as soon as the oscillation of `u` is small against the constants of the system.

## Main results

* `Riemannian.Width.IsQuasilinear.difference_form_le`: the pointwise inequality.
* `Riemannian.Width.exists_translation_bound`: the estimate.
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set ℂ} {K : Set E} {m c C : ℝ}
  {A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ}
  {B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ}

/-- The product of a linear form on the plane and a vector. -/
abbrev formSmul (e : ℂ →L[ℝ] ℝ) (d : E) : ℂ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL ℂ e d

/-- The product is bounded by the two lengths. -/
theorem norm_formSmul_le (e : ℂ →L[ℝ] ℝ) (d : E) : ‖formSmul e d‖ ≤ ‖e‖ * ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [formSmul, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    norm_smul]
  nlinarith [mul_le_mul_of_nonneg_right (e.le_opNorm v) (norm_nonneg d)]

/-- The constant of the pointwise inequality. -/
abbrev diffConst (c C : ℝ) : ℝ :=
  80 * C ^ 2 / c + 6 * C + 1

/-- **The pointwise inequality.** -/
theorem IsQuasilinear.difference_form_le (hq : IsQuasilinear S K m c C A B) {z w : ℂ}
    (hz : z ∈ S) (hw : w ∈ S) {x y : E} (hx : x ∈ K) (hy : y ∈ K) (P Q : ℂ →L[ℝ] E) (η : ℝ)
    (e : ℂ →L[ℝ] ℝ) :
    c / 2 * (η ^ 2 * (1 + ‖P‖ + ‖Q‖) ^ m * ‖Q - P‖ ^ 2) ≤
      (A w y Q - A z x P) (η ^ 2 • (Q - P) + (2 * η) • formSmul e (y - x)) +
        (B w y Q - B z x P) (η ^ 2 • (y - x)) +
        diffConst c C * ((1 + ‖P‖ + ‖Q‖) ^ m * (η ^ 2 * (1 + ‖P‖ + ‖Q‖) ^ 2 * ‖w - z‖ ^ 2 +
          η ^ 2 * (1 + ‖P‖ + ‖Q‖) ^ 2 * ‖y - x‖ ^ 2 + ‖e‖ ^ 2 * ‖y - x‖ ^ 2)) := by
  have hc := hq.pos
  have hC := hq.nonneg
  have hm := hq.growth_nonneg
  set M := 1 + ‖P‖ + ‖Q‖
  set W := M ^ m
  set σ := ‖w - z‖
  set d := ‖y - x‖
  set D := ‖Q - P‖
  set a := |η|
  have hM : 0 < M := by positivity
  have hW : 0 ≤ W := by positivity
  have hMP : 1 + ‖P‖ + ‖P‖ ≤ 2 * M := by linarith [norm_nonneg Q, norm_nonneg P]
  have hmono : c * W * D ^ 2 ≤ (A w y Q - A w y P) (Q - P) := by
    have h := hq.monotone w hw y hy Q P
    rwa [add_right_comm (1 : ℝ) ‖Q‖ ‖P‖] at h
  have hz1 : |(A w y P - A z x P) (Q - P)| ≤ 4 * C * W * M * (σ + d) * D := by
    refine ((A w y P - A z x P).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hq.principal_le w hw z hz y hy x hx P P).trans ?_
    have hW2 : (1 + ‖P‖ + ‖P‖) ^ m ≤ 2 * W := by
      refine (Real.rpow_le_rpow (by positivity) hMP hm).trans ?_
      rw [Real.mul_rpow zero_le_two hM.le]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two hq.growth_le_one).trans_eq
        (Real.rpow_one 2)
    calc C * (1 + ‖P‖ + ‖P‖) ^ m * (‖P - P‖ + (1 + ‖P‖ + ‖P‖) * (σ + d))
        ≤ C * (2 * W) * (0 + 2 * M * (σ + d)) := by
          rw [sub_self, norm_zero]
          gcongr
      _ = _ := by ring
  have hA : |(A w y Q - A z x P) (formSmul e (y - x))| ≤ C * W * (D + M * (σ + d)) * (‖e‖ * d) := by
    refine ((A w y Q - A z x P).le_opNorm _).trans
      (mul_le_mul ?_ (norm_formSmul_le _ _) (norm_nonneg _) (by positivity))
    have h := hq.principal_le w hw z hz y hy x hx Q P
    rwa [add_right_comm (1 : ℝ) ‖Q‖ ‖P‖] at h
  have hB : |(B w y Q - B z x P) (y - x)| ≤ C * W * M * (D + M * (σ + d)) * d := by
    refine ((B w y Q - B z x P).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h := hq.lower_le w hw z hz y hy x hx Q P
    rwa [add_right_comm (1 : ℝ) ‖Q‖ ‖P‖] at h
  have hsplit : (A w y Q - A z x P) (η ^ 2 • (Q - P) + (2 * η) • formSmul e (y - x)) =
      η ^ 2 * ((A w y Q - A w y P) (Q - P) + (A w y P - A z x P) (Q - P)) +
        2 * η * (A w y Q - A z x P) (formSmul e (y - x)) := by
    simp only [map_add, map_smul, smul_eq_mul, sub_apply]
    ring
  have hBs : (B w y Q - B z x P) (η ^ 2 • (y - x)) = η ^ 2 * (B w y Q - B z x P) (y - x) := by
    rw [map_smul, smul_eq_mul]
  have ha : η ^ 2 = a ^ 2 := (sq_abs η).symm
  have hterm : -(2 * a * (C * W * (D + M * (σ + d)) * (‖e‖ * d))) ≤
      2 * η * (A w y Q - A z x P) (formSmul e (y - x)) := by
    have h := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * a by positivity)
    have h' := neg_abs_le (2 * η * (A w y Q - A z x P) (formSmul e (y - x)))
    rw [abs_mul, abs_mul, abs_two] at h'
    linarith
  rw [hsplit, hBs]
  have hy2 : ∀ q r : ℝ, 2 * C * q * r ≤ C * (q ^ 2 + r ^ 2) := fun q r => by
    linarith [mul_nonneg hC (sq_nonneg (q - r)),
      show C * (q - r) ^ 2 = C * (q ^ 2 + r ^ 2) - 2 * C * q * r by ring]
  have hy1 : ∀ q : ℝ, q * (a * D) ≤ c / 8 * (a * D) ^ 2 + 2 * q ^ 2 / c := fun q => by
    have : 0 ≤ (c * (a * D) - 4 * q) ^ 2 / (8 * c) := by positivity
    refine le_of_sub_nonneg (this.trans_eq ?_)
    field_simp
    ring
  have t1 := hy1 (5 * C * M * (a * σ))
  have t2 := hy1 (5 * C * M * (a * d))
  have t3 := hy1 (2 * C * (‖e‖ * d))
  have t4 := hy2 (‖e‖ * d) (M * (a * σ))
  have t5 := hy2 (‖e‖ * d) (M * (a * d))
  have t6 : C * (M * (a * σ)) * (M * (a * d)) ≤ C * ((M * (a * σ)) ^ 2 + (M * (a * d)) ^ 2) := by
    have : 0 ≤ C * ((M * (a * σ)) ^ 2 + (M * (a * d)) ^ 2) := by positivity
    linarith [hy2 (M * (a * σ)) (M * (a * d))]
  have e1 := mul_le_mul_of_nonneg_left hmono (sq_nonneg a)
  have e2 := mul_le_mul_of_nonneg_left (abs_le.1 hz1).1 (sq_nonneg a)
  have e3 := mul_le_mul_of_nonneg_left (abs_le.1 hB).1 (sq_nonneg a)
  rw [ha]
  have key : a ^ 2 * (4 * C * M * (σ + d) * D + C * M * (D + M * (σ + d)) * d) +
      2 * a * (C * (D + M * (σ + d)) * (‖e‖ * d)) ≤
      c / 2 * (a ^ 2 * D ^ 2) + diffConst c C * (a ^ 2 * M ^ 2 * σ ^ 2 + a ^ 2 * M ^ 2 * d ^ 2 +
        ‖e‖ ^ 2 * d ^ 2) := by
    calc _ = 5 * C * M * (a * σ) * (a * D) + 5 * C * M * (a * d) * (a * D) +
          2 * C * (‖e‖ * d) * (a * D) + C * (M * (a * σ)) * (M * (a * d)) +
          C * (M * (a * d)) ^ 2 + 2 * C * (‖e‖ * d) * (M * (a * σ)) +
          2 * C * (‖e‖ * d) * (M * (a * d)) - C * M * σ * a ^ 2 * D := by ring
      _ ≤ (c / 8 * (a * D) ^ 2 + 2 * (5 * C * M * (a * σ)) ^ 2 / c) +
          (c / 8 * (a * D) ^ 2 + 2 * (5 * C * M * (a * d)) ^ 2 / c) +
          (c / 8 * (a * D) ^ 2 + 2 * (2 * C * (‖e‖ * d)) ^ 2 / c) +
          C * ((M * (a * σ)) ^ 2 + (M * (a * d)) ^ 2) + C * (M * (a * d)) ^ 2 +
          C * ((‖e‖ * d) ^ 2 + (M * (a * σ)) ^ 2) + C * ((‖e‖ * d) ^ 2 + (M * (a * d)) ^ 2) -
          0 := by
        gcongr
        positivity
      _ = 3 * (c / 8 * (a * D) ^ 2) + (50 * C ^ 2 / c + 2 * C) * (M * (a * σ)) ^ 2 +
          (50 * C ^ 2 / c + 3 * C) * (M * (a * d)) ^ 2 +
          (8 * C ^ 2 / c + 2 * C) * (‖e‖ * d) ^ 2 := by ring
      _ ≤ c / 2 * (a * D) ^ 2 + diffConst c C * (M * (a * σ)) ^ 2 +
          diffConst c C * (M * (a * d)) ^ 2 + diffConst c C * (‖e‖ * d) ^ 2 := by
        have hC2 : 0 ≤ C ^ 2 / c := by positivity
        gcongr ?_ + ?_ * _ + ?_ * _ + ?_ * _
        · linarith only [mul_nonneg hc.le (sq_nonneg (a * D))]
        all_goals
          simp only [diffConst, mul_div_assoc]
          linarith only [hC2, hC]
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left key hW, e1, e2, e3, hterm]

variable {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {Lu : Set ℂ}

/-- Functions dominated by the weight on a compact set are integrable. -/
theorem integrable_of_le_pair_weight (hu : IsApproximable (2 + m) u P Lu) (hm : 0 ≤ m) {L : Set ℂ}
    (hL : IsCompact L) (s : ℂ) {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) {e : ℝ}
    (hle : ∀ z ∈ L, ‖f z‖ ≤ e * (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m))
    (hz : ∀ z, z ∉ L → f z = 0) : Integrable f := by
  refine (((integrable_indicator_weight hu hm hL).add
    (integrable_indicator_weight (hu.translate s) hm hL)).const_mul
      (|e| * 2 ^ (2 + m))).mono' hf (.of_forall fun z => ?_)
  by_cases h : z ∈ L
  · simp only [Pi.add_apply, indicator_of_mem h]
    rw [mul_assoc]
    refine (hle z h).trans (mul_le_mul (le_abs_self e) ?_ (by positivity) (abs_nonneg e))
    refine (Real.rpow_le_rpow (by positivity) ?_ (by positivity)).trans
      (add_rpow_le_two_rpow (by positivity) (by positivity) (by positivity))
    linarith [norm_nonneg (P z), norm_nonneg (P (z + s))]
  · simp [h, hz z h]

/-- The inequality of small oscillation for the weight of two points. -/
theorem IsCriticalOn.integral_pair_weight_le (h : IsCriticalOn S A B u P)
    (hq : IsQuasilinear S K m c C A B) (hu : IsApproximable (2 + m) u P Lu)
    (huK : ∀ z ∈ S, u z ∈ K) {x₀ : E} {δ : ℝ} (hosc : ∀ z ∈ S, ‖u z - x₀‖ ≤ δ)
    (hδ : C * δ ≤ c / 4) {w : ℂ → E} {w' : ℂ → ℂ →L[ℝ] E} {L : Set ℂ}
    (hw : IsApproximable (2 + m) w w' L) (hLS : L ⊆ S) {s : ℂ} (hLs : ∀ z ∈ L, z + s ∈ S) :
    ∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m) * ‖w z‖ ^ 2 ≤
      16 * (64 * C ^ 2 * δ ^ 2 / c ^ 2) *
          (∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w' z‖ ^ 2) +
        128 * ∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w z‖ ^ 2 := by
  have hm := hq.growth_nonneg
  have hp : 0 < 2 + m := by linarith
  have k0 := h.integral_weight_le hq hu huK hosc hδ hw hLS
  have k1 := (h.translate s).integral_weight_le (hq.translate s) (hu.translate s)
    (fun z hz => huK _ hz) (fun z hz => hosc _ hz) hδ hw hLs
  obtain ⟨a1, a2, a3⟩ := integrable_weight_mul_sq hu hm hw
  obtain ⟨b1, b2, b3⟩ := integrable_weight_mul_sq (hu.translate s) hm hw
  have hN : ∀ z, (1 + ‖P z‖ + ‖P (z + s)‖) ≤ (1 + ‖P z‖) + (1 + ‖P (z + s)‖) := fun z => by
    linarith
  have hpow : ∀ q : ℝ, 0 ≤ q → q ≤ 3 → ∀ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ q ≤
      8 * ((1 + ‖P z‖) ^ q + (1 + ‖P (z + s)‖) ^ q) := fun q h0 h3 z => by
    refine (Real.rpow_le_rpow (by positivity) (hN z) h0).trans
      ((add_rpow_le_two_rpow (by positivity) (by positivity) h0).trans ?_)
    gcongr
    calc (2 : ℝ) ^ q ≤ 2 ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact h3)
      _ = 8 := by rw [Real.rpow_natCast]; norm_num
  have hmeas : ∀ q : ℝ, 0 ≤ q →
      AEStronglyMeasurable (fun z => (1 + ‖P z‖ + ‖P (z + s)‖) ^ q) volume := fun q h0 =>
    ((Real.continuous_rpow_const h0).comp_aestronglyMeasurable
      ((hu.measurable.norm.const_add 1).add (hu.translate s).measurable.norm) :)
  have i1 : Integrable fun z => (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w' z‖ ^ 2 := by
    refine ((a3.add b3).const_mul 8).mono' ((hmeas m hm).mul (hw.measurable.norm.pow 2))
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hpow m hm (by linarith [hq.growth_le_one]) z)
      (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have i2 : Integrable fun z => (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w z‖ ^ 2 := by
    refine ((a2.add b2).const_mul 8).mono'
      ((hmeas m hm).mul (hw.continuous.norm.pow 2).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hpow m hm (by linarith [hq.growth_le_one]) z)
      (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have hY : (∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m) * ‖w z‖ ^ 2) ≤
      8 * ((∫ z, (1 + ‖P z‖) ^ (2 + m) * ‖w z‖ ^ 2) +
        ∫ z, (1 + ‖P (z + s)‖) ^ (2 + m) * ‖w z‖ ^ 2) := by
    rw [← integral_add a1 b1, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => by positivity) ((a1.add b1).const_mul 8)
      (.of_forall fun z => ?_)
    refine (mul_le_mul_of_nonneg_right (hpow _ hp.le (by linarith [hq.growth_le_one]) z)
      (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have hlow : ∀ {N : ℂ → ℝ}, (∀ z, 0 ≤ N z) → (∀ z, N z ≤ 1 + ‖P z‖ + ‖P (z + s)‖) →
      (∫ z, N z ^ m * ‖w' z‖ ^ 2) ≤ (∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w' z‖ ^ 2) ∧
      (∫ z, N z ^ m * ‖w z‖ ^ 2) ≤ ∫ z, (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖w z‖ ^ 2 := by
    intro N h0 hle
    constructor
    · exact integral_mono_of_nonneg
        (.of_forall fun z => mul_nonneg (Real.rpow_nonneg (h0 z) m) (sq_nonneg _)) i1
        (.of_forall fun z => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 z) (hle z) hm)
          (sq_nonneg _))
    · exact integral_mono_of_nonneg
        (.of_forall fun z => mul_nonneg (Real.rpow_nonneg (h0 z) m) (sq_nonneg _)) i2
        (.of_forall fun z => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 z) (hle z) hm)
          (sq_nonneg _))
  obtain ⟨l1, l2⟩ := hlow (N := fun z => 1 + ‖P z‖) (fun z => by positivity)
    fun z => le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨r1, r2⟩ := hlow (N := fun z => 1 + ‖P (z + s)‖) (fun z => by positivity)
    fun z => by linarith [norm_nonneg (P z)]
  have hθ : 0 ≤ 64 * C ^ 2 * δ ^ 2 / c ^ 2 := by positivity
  linarith only [hY, k0, k1, mul_le_mul_of_nonneg_left l1 hθ, mul_le_mul_of_nonneg_left r1 hθ,
    l2, r2]

/-- **The estimate of translations.**  There is a smallness `δ₀` of the oscillation, depending only
on the constants, under which it holds. -/
theorem exists_translation_bound (hm : 0 ≤ m) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ δ₀ D : ℝ, 0 < δ₀ ∧ 0 ≤ D ∧
      ∀ (S : Set ℂ) (K : Set E) (A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ)
        (B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ) (u : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) (Lu : Set ℂ),
        IsQuasilinear S K m c C A B → IsApproximable (2 + m) u P Lu → IsCriticalOn S A B u P →
        (∀ z ∈ S, u z ∈ K) → ∀ x₀ : E, (∀ z ∈ S, ‖u z - x₀‖ ≤ δ₀) →
        ∀ (η : ℂ → ℝ) (s : ℂ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ S →
        (∀ z ∈ tsupport η, z + s ∈ S) →
        (∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ m * ‖P (z + s) - P z‖ ^ 2) +
          (∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m) * ‖u (z + s) - u z‖ ^ 2) ≤
        D * ((∫ z, (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * (1 + ‖P z‖ + ‖P (z + s)‖) ^ m *
              ‖u (z + s) - u z‖ ^ 2) +
          ‖s‖ ^ 2 * ∫ z, η z ^ 2 * (1 + ‖P z‖ + ‖P (z + s)‖) ^ (2 + m)) := by
  set k := diffConst c C
  have hk : 1 ≤ k := by
    have : 0 ≤ 80 * C ^ 2 / c + 6 * C := by positivity
    show 1 ≤ 80 * C ^ 2 / c + 6 * C + 1
    linarith
  -- the smallness
  have hlim : Tendsto (fun δ : ℝ => max (C * δ) (k * (32 * (64 * C ^ 2 * δ ^ 2 / c ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
    refine ((show Continuous fun δ : ℝ => max (C * δ) (k * (32 * (64 * C ^ 2 * δ ^ 2 / c ^ 2)))
      by fun_prop).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ₀, hsmall, hδ₀⟩ := ((hlim.eventually_le_const (show (0 : ℝ) < c / 4 by positivity)).and
    self_mem_nhdsWithin).exists
  rw [max_le_iff] at hsmall
  set θ := 64 * C ^ 2 * δ₀ ^ 2 / c ^ 2
  refine ⟨δ₀, 4 * k * (129 + 32 * θ) / c * (1 + 32 * θ) + 32 * θ + 128, hδ₀, by positivity, ?_⟩
  intro S K A B u P Lu hq hu hcrit huK x₀ hosc η s hη hηc hL hLs
  have hp : 0 < 2 + m := by linarith
  set L := tsupport η
  set M := fun z => 1 + ‖P z‖ + ‖P (z + s)‖ with hMdef
  set d := fun z => u (z + s) - u z
  set dP := fun z => P (z + s) - P z
  have hM1 : ∀ z, 1 ≤ M z := fun z => by
    simp only [hMdef]; linarith [norm_nonneg (P z), norm_nonneg (P (z + s))]
  have hM0 : ∀ z, 0 < M z := fun z => zero_lt_one.trans_le (hM1 z)
  have hη0 : ∀ z, z ∉ L → η z = 0 ∧ fderiv ℝ η z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hdA : IsApproximable (2 + m) d dP ((fun z => z + s) ⁻¹' Lu ∪ Lu) :=
    (hu.translate s).sub hu hp
  set w := fun z => η z • d z
  set w' := bilinDeriv (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) η (fderiv ℝ η) d dP
  have hw : IsApproximable (2 + m) w w' L := (isApproximable_of_contDiff hp hη hηc).bilin
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hdA hp
  set ξ := fun z => η z • w z
  set ξ' := bilinDeriv (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) η (fderiv ℝ η) w w'
  have hξ : IsApproximable (2 + m) ξ ξ' L := (isApproximable_of_contDiff hp hη hηc).bilin
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hw hp
  obtain ⟨i0, t0⟩ := hcrit.integral_eq_zero hq hu huK hξ hL
  obtain ⟨i1, t1⟩ := (hcrit.translate s).integral_eq_zero (hq.translate s) (hu.translate s)
    (fun z hz => huK _ hz) hξ hLs
  -- integrability
  obtain ⟨eη, heη⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨eD, heD⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  obtain ⟨ed, hed⟩ := hdA.hasCompactSupport.exists_bound_of_continuous hdA.continuous
  have hηm : Continuous fun z => η z ^ 2 := hη.continuous.pow 2
  have hMm : ∀ q : ℝ, 0 ≤ q → AEStronglyMeasurable (fun z => M z ^ q) volume := fun q hq0 =>
    ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable
      ((hu.measurable.norm.const_add 1).add (hu.translate s).measurable.norm) :)
  have hMp : ∀ z, M z ^ (2 + m) = M z ^ m * M z ^ 2 := fun z => rpow_two_add (hM0 z) m
  have hMle : ∀ z, M z ^ m ≤ M z ^ (2 + m) := fun z =>
    Real.rpow_le_rpow_of_exponent_le (hM1 z) (by linarith)
  have hdP : ∀ z, ‖dP z‖ ≤ M z := fun z => (norm_sub_le _ _).trans (by
    simp only [hMdef]; linarith [norm_nonneg (P z)])
  have iX : Integrable fun z => η z ^ 2 * M z ^ m * ‖dP z‖ ^ 2 := by
    refine integrable_of_le_pair_weight hu hm hηc s
      ((hηm.aestronglyMeasurable.mul (hMm m hm)).mul (hdA.measurable.norm.pow 2))
      (e := eη ^ 2) (fun z _ => ?_) fun z hz => by simp [(hη0 z hz).1]
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← sq_abs (η z), hMp]
    gcongr
    exacts [heη z, hdP z]
  have iY : Integrable fun z => η z ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 := by
    refine integrable_of_le_pair_weight hu hm hηc s
      ((hηm.aestronglyMeasurable.mul (hMm _ hp.le)).mul
        (hdA.continuous.norm.pow 2).aestronglyMeasurable)
      (e := eη ^ 2 * ed ^ 2) (fun z _ => ?_) fun z hz => by simp [(hη0 z hz).1]
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (η z), mul_right_comm]
    gcongr
    exacts [heη z, hed z]
  have iR : Integrable fun z => (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * M z ^ m * ‖d z‖ ^ 2 := by
    refine integrable_of_le_pair_weight hu hm hηc s
      (((hηm.add ((hη.continuous_fderiv (by simp)).norm.pow 2)).aestronglyMeasurable.mul
        (hMm m hm)).mul (hdA.continuous.norm.pow 2).aestronglyMeasurable)
      (e := (eη ^ 2 + eD ^ 2) * ed ^ 2) (fun z _ => ?_) fun z hz => by
        simp [(hη0 z hz).1, (hη0 z hz).2]
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (η z), mul_right_comm]
    refine mul_le_mul ?_ (hMle z) (by positivity) (by positivity)
    gcongr
    exacts [heη z, heD z, hed z]
  have iZ : Integrable fun z => η z ^ 2 * M z ^ (2 + m) := by
    refine integrable_of_le_pair_weight hu hm hηc s
      (hηm.aestronglyMeasurable.mul (hMm _ hp.le)) (e := eη ^ 2) (fun z _ => ?_)
      fun z hz => by simp [(hη0 z hz).1]
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (η z)]
    gcongr
    exact heη z
  set X := ∫ z, η z ^ 2 * M z ^ m * ‖dP z‖ ^ 2
  set Y := ∫ z, η z ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2
  set R := ∫ z, (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * M z ^ m * ‖d z‖ ^ 2
  set Z := ∫ z, η z ^ 2 * M z ^ (2 + m)
  have hX0 : 0 ≤ X := integral_nonneg fun z => by positivity
  have hR0 : 0 ≤ R := integral_nonneg fun z => by positivity
  have hZ0 : 0 ≤ Z := integral_nonneg fun z => by positivity
  -- the equation
  have hX : c / 2 * X ≤ k * (‖s‖ ^ 2 * Z + Y + R) := by
    have hpt : ∀ z, c / 2 * (η z ^ 2 * M z ^ m * ‖dP z‖ ^ 2) ≤
        ((A (z + s) (u (z + s)) (P (z + s)) (ξ' z) + B (z + s) (u (z + s)) (P (z + s)) (ξ z)) -
          (A z (u z) (P z) (ξ' z) + B z (u z) (P z) (ξ z))) +
        k * (‖s‖ ^ 2 * (η z ^ 2 * M z ^ (2 + m)) + η z ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 +
          (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * M z ^ m * ‖d z‖ ^ 2) := by
      intro z
      have e1 : ξ' z = η z ^ 2 • dP z + (2 * η z) • formSmul (fderiv ℝ η z) (d z) :=
        ContinuousLinearMap.ext fun v => by
          simp [ξ', w', w, bilinDeriv, formSmul, smul_smul, pow_two]
          module
      have e2 : ξ z = η z ^ 2 • d z := by simp [ξ, w, smul_smul, pow_two]
      by_cases hz : z ∈ L
      · have h := hq.difference_form_le (hL hz) (hLs z hz) (huK _ (hL hz)) (huK _ (hLs z hz))
          (P z) (P (z + s)) (η z) (fderiv ℝ η z)
        rw [add_sub_cancel_left, ← e1, ← e2] at h
        simp only [sub_apply] at h
        refine h.trans ?_
        rw [hMp]
        have : 0 ≤ k * (η z ^ 2 * M z ^ m * ‖d z‖ ^ 2) := by positivity
        simp only [hMdef, d] at this ⊢
        nlinarith
      · simp [e1, e2, (hη0 z hz).1, (hη0 z hz).2]
    have iD := i1.sub i0
    have iK := ((iZ.const_mul (‖s‖ ^ 2)).add iY).add iR
    have iK' : Integrable fun z => k * (‖s‖ ^ 2 * (η z ^ 2 * M z ^ (2 + m)) +
        η z ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 +
        (η z ^ 2 + ‖fderiv ℝ η z‖ ^ 2) * M z ^ m * ‖d z‖ ^ 2) := iK.const_mul k
    have h := integral_mono (iX.const_mul (c / 2)) (iD.add iK') hpt
    simp only [Pi.add_apply, Pi.sub_apply] at h
    have hiD : Integrable fun z => (A (z + s) (u (z + s)) (P (z + s)) (ξ' z) +
        B (z + s) (u (z + s)) (P (z + s)) (ξ z)) -
        (A z (u z) (P z) (ξ' z) + B z (u z) (P z) (ξ z)) := iD
    have hiZY : Integrable fun z => ‖s‖ ^ 2 * (η z ^ 2 * M z ^ (2 + m)) +
        η z ^ 2 * M z ^ (2 + m) * ‖d z‖ ^ 2 := (iZ.const_mul _).add iY
    rwa [integral_add hiD iK', integral_sub i1 i0, t0, t1, sub_zero, zero_add,
      integral_const_mul, integral_const_mul, integral_add hiZY iR,
      integral_add (iZ.const_mul _) iY, integral_const_mul] at h
  -- small oscillation
  have hY : Y ≤ 32 * θ * X + (32 * θ + 128) * R := by
    have h0 := hcrit.integral_pair_weight_le hq hu huK hosc hsmall.1 hw hL hLs
    have h1 : (∫ z, M z ^ m * ‖w' z‖ ^ 2) ≤ 2 * X + 2 * R := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iX.const_mul _)
        (iR.const_mul _)]
      refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
        ((iX.const_mul _).add (iR.const_mul _)) (.of_forall fun z => ?_)
      have e : w' z = η z • dP z + formSmul (fderiv ℝ η z) (d z) :=
        ContinuousLinearMap.ext fun v => by simp [w', bilinDeriv, formSmul]
      have h : ‖w' z‖ ≤ |η z| * ‖dP z‖ + ‖fderiv ℝ η z‖ * ‖d z‖ := by
        rw [e]
        exact norm_add_le_of_le (by rw [norm_smul, Real.norm_eq_abs]) (norm_formSmul_le _ _)
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
      rw [mul_pow, mul_pow, sq_abs] at h2
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      have : 0 ≤ η z ^ 2 * M z ^ m * ‖d z‖ ^ 2 := by positivity
      linarith only [this]
    have h2 : (∫ z, M z ^ m * ‖w z‖ ^ 2) ≤ R := by
      refine integral_mono_of_nonneg (.of_forall fun z => by positivity) iR
        (.of_forall fun z => ?_)
      have : 0 ≤ ‖fderiv ℝ η z‖ ^ 2 * M z ^ m * ‖d z‖ ^ 2 := by positivity
      simp only [w, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      linarith only [this]
    have hYw : Y = ∫ z, M z ^ (2 + m) * ‖w z‖ ^ 2 := integral_congr_ae (.of_forall fun z => by
      simp only [w, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring)
    have hθ : 0 ≤ θ := by positivity
    simp only [hMdef] at h1 h2 hYw
    linarith only [h0, hYw, mul_le_mul_of_nonneg_left h1 hθ, h2]
  have hkθ : k * (32 * θ) ≤ c / 4 := hsmall.2
  have hθ : 0 ≤ θ := by positivity
  have hX' : X ≤ 4 * k * (129 + 32 * θ) / c * (R + ‖s‖ ^ 2 * Z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hY (zero_le_one.trans hk),
      mul_le_mul_of_nonneg_right hkθ hX0, mul_nonneg (sq_nonneg ‖s‖) hZ0,
      mul_nonneg (mul_nonneg (zero_le_one.trans hk) hθ) (mul_nonneg (sq_nonneg ‖s‖) hZ0)]
  calc X + Y ≤ (1 + 32 * θ) * X + (32 * θ + 128) * R := by linarith
    _ ≤ (1 + 32 * θ) * (4 * k * (129 + 32 * θ) / c * (R + ‖s‖ ^ 2 * Z)) +
        (32 * θ + 128) * (R + ‖s‖ ^ 2 * Z) := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

end Riemannian.Width
