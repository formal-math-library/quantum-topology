/-
The flux of the curvature of a connection near the zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.MovingPath.FlowEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.SmallFunction
import Canon.Lemmas.SeibergWitten.MovingPath.WeightedFlux

/-!
# The flux near the zeros of the field

Near its zeros let the perturbation `r F` be the gradient of a function, up to a multiple of `|F|²`.
Then the flux of the curvature through the rest is small against the energy, up to a multiple of
`r`. For `r |F|` is nearly the square of the length of the spinor.

## Main result

* `SeibergWitten.MovingPath.exists_abs_integral_near_zeros_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The vector of a spinor is at least as far from a vector as their lengths. -/
private theorem abs_norm_sq_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (w : Fin 3 → ℝ) :
    |‖φ‖ ^ 2 - √(w ⬝ᵥ w)| ≤ √(∑ k, (spinorVector n φ k - w k) ^ 2) := by
  have h1 := abs_norm_sub_norm_le (imQ (spinorVector n φ)) (imQ w)
  have h2 : imQ (spinorVector n φ) - imQ w = imQ (spinorVector n φ - w) :=
    (map_sub imQCLM _ _).symm
  have h3 (v : Fin 3 → ℝ) : ‖imQ v‖ = √(v ⬝ᵥ v) := by
    rw [← norm_imQ_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, norm_imQ_spinorVector hn, h3, h3] at h1
  exact h1.trans_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => (sq _).symm))

/-- The square of the length of a spinor is nearly that of the perturbation `r F`. -/
private theorem abs_mul_sqrt_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (F : Fin 3 → ℝ)
    {r : ℝ} (hr : 0 < r) : |r * √(F ⬝ᵥ F + r⁻¹) - ‖φ‖ ^ 2| ≤
      √r + √(∑ k, (spinorVector n φ k - (r • F) k) ^ 2) := by
  have h0 : 0 ≤ F ⬝ᵥ F := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h1 := abs_norm_sq_sub_le hn φ (r • F)
  have h2 : √((r • F) ⬝ᵥ (r • F)) = r * √(F ⬝ᵥ F) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self hr.le]
  have h3 : r * √r⁻¹ = √r := by
    rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hr).ne', Real.mul_self_sqrt hr.le]
  have h4 : r * √(F ⬝ᵥ F + r⁻¹) ≤ r * (√(F ⬝ᵥ F) + √r⁻¹) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hr.le
    rw [add_sq, Real.sq_sqrt h0, Real.sq_sqrt (inv_nonneg.2 hr.le), add_right_comm]
    exact le_add_of_nonneg_right (by positivity)
  have h5 : r * √(F ⬝ᵥ F) ≤ r * √(F ⬝ᵥ F + r⁻¹) := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (inv_nonneg.2 hr.le))) hr.le
  rw [h2, abs_le] at h1
  rw [mul_add, h3] at h4
  exact abs_le.2 ⟨by linarith [Real.sqrt_nonneg r], by linarith⟩

/-- A bound of the square of the length of a spinor. -/
private theorem norm_sq_le_of_norm_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ])
    {F : Fin 3 → ℝ} {r D ε : ℝ} (hr : 1 ≤ r) (hF : ‖F‖ ≤ D) (hε : 0 < ε) :
    ‖φ‖ ^ 2 ≤ ε * ∑ k, (spinorVector n φ k - (r • F) k) ^ 2 + (1 / ε + 2 * D) * r := by
  have hD : 0 ≤ D := (norm_nonneg F).trans hF
  have h1 := le_of_abs_le (abs_norm_sq_sub_le hn φ (r • F))
  have h0 : 0 ≤ ∑ k, (spinorVector n φ k - (r • F) k) ^ 2 := by positivity
  have h2 : √((r • F) ⬝ᵥ (r • F)) ≤ 2 * (D * r) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 (k : Fin 3) : (r • F) k * (r • F) k ≤ (D * r) ^ 2 := by
      rw [← sq, Pi.smul_apply, smul_eq_mul, mul_comm r]
      refine sq_le_sq.2 ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (((norm_le_pi_norm F k).trans hF).trans (le_abs_self D))
        (abs_nonneg r)
    simp only [dotProduct, Fin.sum_univ_three]
    linarith [h3 0, h3 1, h3 2, sq_nonneg (D * r)]
  set Q := √(∑ k, (spinorVector n φ k - (r • F) k) ^ 2)
  have h3 : Q ^ 2 = ∑ k, (spinorVector n φ k - (r • F) k) ^ 2 := Real.sq_sqrt h0
  have h4 : Q ≤ ε * Q ^ 2 + 1 / ε := by
    have h5 : 0 ≤ (2 * ε * Q - 1) ^ 2 / (4 * ε) + 3 / (4 * ε) := by positivity
    have h6 : (2 * ε * Q - 1) ^ 2 / (4 * ε) + 3 / (4 * ε) = ε * Q ^ 2 + 1 / ε - Q := by
      field_simp
      ring
    linarith
  have h5 : 1 / ε ≤ 1 / ε * r := le_mul_of_one_le_right (by positivity) hr
  rw [← h3]
  linarith

/-- The error in the flux at a point, where `r |F|` is replaced by the length of a vector. -/
private theorem abs_mul_dotProduct_le {x r Q δ : ℝ} {Z B : Fin 3 → ℝ} (hr : 0 ≤ r)
    (hx : |x| ≤ √r + Q) (hZ : ‖Z‖ ≤ δ) :
    |x * (Z ⬝ᵥ B)| ≤ 2 * δ * (r + (Q ^ 2 + ∑ k, B k ^ 2)) := by
  have hδ : 0 ≤ δ := (norm_nonneg Z).trans hZ
  have h1 : |x| ^ 2 ≤ 2 * r + 2 * Q ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith [sq_nonneg (√r - Q), Real.sq_sqrt hr]
  have h2 (k : Fin 3) : |x * (Z k * B k)| ≤ δ * (|x| ^ 2 / 4 + B k ^ 2) := by
    rw [mul_left_comm, abs_mul]
    refine mul_le_mul ((norm_le_pi_norm Z k).trans hZ) ?_ (abs_nonneg _) hδ
    rw [abs_mul, ← sq_abs (B k)]
    linarith [sq_nonneg (|x| / 2 - |B k|)]
  rw [dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans ?_)
  rw [← Finset.mul_sum, mul_comm 2 δ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (B 0), sq_nonneg (B 1), sq_nonneg (B 2), sq_nonneg Q]

/-- The integral of `x b`, where `x` is nearly `p`. -/
private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {x p b E G : α → ℝ} (hE : Integrable E μ) (hG : Integrable G μ)
    (hp : Integrable p μ) (hpb : Integrable (fun y => p y * b y) μ)
    (hxb : Integrable (fun y => x y * b y) μ) {C δ κ ε M r : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hκ : 0 ≤ κ) (h : |∫ y, p y * b y ∂μ| ≤ C * (δ * ∫ y, G y ∂μ + κ * ∫ y, p y ∂μ))
    (hGE : ∀ y, G y ≤ E y) (hpE : ∀ y, p y ≤ ε * E y + M)
    (hxE : ∀ y, |(x y - p y) * b y| ≤ 2 * δ * (r + E y)) :
    |∫ y, x y * b y ∂μ| ≤ (C * (δ + κ * ε) + 2 * δ) * ∫ y, E y ∂μ +
      (C * (κ * M) + 2 * δ * r) * μ.real univ := by
  have h0 : Integrable (fun y => 2 * δ * (r + E y)) μ := ((integrable_const r).add hE).const_mul _
  have h1 : |∫ y, (x y - p y) * b y ∂μ| ≤ ∫ y, 2 * δ * (r + E y) ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le h0 (.of_forall hxE)
  have h2 : ∫ y, p y ∂μ ≤ ∫ y, (ε * E y + M) ∂μ :=
    integral_mono hp ((hE.const_mul ε).add (integrable_const M)) hpE
  have h3 : ∫ y, G y ∂μ ≤ ∫ y, E y ∂μ := integral_mono hG hE hGE
  have h4 : ∫ y, (x y - p y) * b y ∂μ = ∫ y, x y * b y ∂μ - ∫ y, p y * b y ∂μ := by
    rw [← integral_sub hxb hpb]
    exact integral_congr_ae (.of_forall fun y => sub_mul _ _ _)
  rw [integral_const_mul, integral_add (integrable_const r) hE, integral_const, smul_eq_mul,
    h4] at h1
  rw [integral_add (hE.const_mul ε) (integrable_const M), integral_const_mul, integral_const,
    smul_eq_mul] at h2
  have h5 := abs_add_le (∫ y, x y * b y ∂μ - ∫ y, p y * b y ∂μ) (∫ y, p y * b y ∂μ)
  rw [sub_add_cancel] at h5
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 hδ)
    (mul_le_mul_of_nonneg_left h2 hκ)) hC
  refine h5.trans ((add_le_add h1 (h.trans h6)).trans_eq ?_)
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [CompactSpace Y] [T2Space Y]

/-- The field `η`, which is at most a multiple of `|F|²`, divided by the length of `F` where this is
small. -/
private theorem exists_weightedField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {F η : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ y k, |η y k| ≤ D * (F y ⬝ᵥ F y)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h1 : ∀ s, θ s ∈ Icc 0 1) {b : ℝ} (h2 : ∀ s, b ≤ s → θ s = 0) :
    ∃ K, ∀ ε, 0 < ε → ε ≤ 1 → ∃ Z : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Z ∧
      (∀ y k, √(F y ⬝ᵥ F y + ε) * Z y k = θ (F y ⬝ᵥ F y) * η y k) ∧ (∀ y, ‖Z y‖ ≤ D * √b) ∧
        ∀ y i k, |frameDeriv e i (fun y => Z y k) y| ≤ K := by
  have hηk (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => η y k := contMDiff_pi_space.1 hη k
  set N : Y → ℝ := fun y => F y ⬝ᵥ F y
  have hN0 (y : Y) : 0 ≤ N y := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ N := contMDiff_finsetSum fun k _ =>
    (contMDiff_pi_space.1 hF k).mul (contMDiff_pi_space.1 hF k)
  have hd {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {D : ℝ} (h : ∀ y, |g y| ≤ D * N y) :
      ∃ K, 0 ≤ K ∧ ∀ i y, |frameDeriv e i g y| ≤ K * √(N y) := by
    obtain ⟨K, hK⟩ := exists_abs_frameDeriv_le he hg hF h
    exact ⟨|K|, abs_nonneg K, fun i y => (hK y i).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))⟩
  choose K hK0 hK using fun k => hd (hηk k) fun y => h y k
  obtain ⟨L, hL0, hL⟩ := hd hN (D := 1) fun y => by rw [one_mul, abs_of_nonneg (hN0 y)]
  obtain ⟨S, hS⟩ := (isCompact_range hN.continuous).bddAbove
  obtain ⟨T, hT⟩ := (isCompact_range ((hθ.continuous_deriv (by simp)).comp
    hN.continuous).abs).bddAbove
  replace hS (y : Y) : N y ≤ S := hS (mem_range_self y)
  replace hT (y : Y) : |deriv θ (N y)| ≤ T := hT (mem_range_self y)
  refine ⟨∑ k, K k + (T * (S + 1) + 1) * L * D, fun ε hε hε1 => ?_⟩
  let W (s : ℝ) : ℝ := θ s * (√(s + ε))⁻¹
  have hq (y : Y) : 0 < N y + ε := by linarith [hN0 y]
  have hW (y : Y) : HasDerivAt W (deriv θ (N y) * (√(N y + ε))⁻¹ +
      θ (N y) * (-(1 / (2 * √(N y + ε))) / √(N y + ε) ^ 2)) (N y) :=
    (hθ.differentiable (by simp) _).hasDerivAt.mul
      ((((hasDerivAt_id (N y)).add_const ε).sqrt (hq y).ne').inv (Real.sqrt_pos.2 (hq y)).ne')
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => W (N y) := fun y => by
    have h3 : ContDiffAt ℝ ∞ W (N y) := hθ.contDiffAt.mul (((contDiffAt_id.add
      contDiffAt_const).sqrt (hq y).ne').inv (Real.sqrt_pos.2 (hq y)).ne')
    exact h3.contMDiffAt.comp y (hN y)
  refine ⟨fun y k => W (N y) * η y k, contMDiff_pi_space.2 fun k => hWs.mul (hηk k), fun y k => ?_,
    fun y => ?_, fun y i k => ?_⟩
  · simp only [W]
    rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 (hq y)).ne', mul_one]
  all_goals
    have hq0 := Real.sqrt_pos.2 (hq y)
    have hq1 : √(N y) ≤ √(N y + ε) := Real.sqrt_le_sqrt (by linarith)
    have hq2 := Real.sq_sqrt (hq y).le
    have hN2 := Real.sq_sqrt (hN0 y)
    have hN3 := Real.sqrt_nonneg (N y)
    set q := √(N y + ε)
    have hWq : |W (N y)| ≤ q⁻¹ := by
      rw [abs_mul, abs_of_nonneg (h1 _).1, abs_of_nonneg (inv_nonneg.2 hq0.le)]
      exact mul_le_of_le_one_left (inv_nonneg.2 hq0.le) (h1 _).2
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    obtain hb | hb := le_total b (N y)
    · simp only [W, h2 _ hb, zero_mul, abs_zero]
      positivity
    · refine (mul_le_mul hWq (h y k) (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.sqrt_le_sqrt hb)) hD
      rw [inv_mul_le_iff₀ hq0]
      exact (hN2.symm.trans (sq _)).trans_le (mul_le_mul_of_nonneg_right hq1 hN3)
  · have h3 : frameDeriv e i (fun y => W (N y)) y = _ := FrameHodge.frameDeriv_comp_fderiv
      (hN.mdifferentiableAt (by simp)) (hW y).differentiableAt i
    rw [(hW y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
    have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT y)
    have hW' : |deriv θ (N y) * q⁻¹ + θ (N y) * (-(1 / (2 * q)) / q ^ 2)| ≤
        (T * q ^ 2 + 1) / q ^ 3 := by
      have h4 : (T * q ^ 2 + 1) / q ^ 3 = T * q⁻¹ + 1 * (1 / q / q ^ 2) := by field_simp
      rw [h4]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hq0.le)]
        exact mul_le_mul_of_nonneg_right (hT y) (inv_nonneg.2 hq0.le)
      · rw [abs_mul, abs_of_nonneg (h1 _).1, neg_div, abs_neg, abs_of_nonneg (by positivity)]
        refine mul_le_mul (h1 _).2 ?_ (by positivity) zero_le_one
        gcongr
        linarith
    have h5 : |W (N y) * frameDeriv e i (fun y => η y k) y| ≤ K k := by
      rw [abs_mul]
      refine (mul_le_mul hWq ((hK k i y).trans (mul_le_mul_of_nonneg_left hq1 (hK0 k)))
        (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    rw [frameDeriv_mul_of_contMDiff hWs (hηk k), h3]
    refine (abs_add_le _ _).trans (add_le_add (h5.trans (Finset.single_le_sum (fun k _ => hK0 k)
      (Finset.mem_univ k))) ?_)
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul ((hL i y).trans (mul_le_mul_of_nonneg_left hq1 hL0)) hW'
      (abs_nonneg _) (by positivity)) ((h y k).trans (mul_le_mul_of_nonneg_left
        (by linarith : N y ≤ q ^ 2) hD)) (abs_nonneg _) (by positivity)).trans ?_
    have h6 : L * q * ((T * q ^ 2 + 1) / q ^ 3) * (D * q ^ 2) = (T * q ^ 2 + 1) * L * D := by
      field_simp
    rw [h6]
    gcongr
    linarith [hS y]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The parts of the energy. -/
private theorem le_energyDensity (w : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ)
    (y : Y) : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
      (∑ k, (spinorVector (direction he u y) ((z t).2 y) k - w t y k) ^ 2 +
        ∑ k, MonopoleFloer.starCurvature he u (z t).1 y k ^ 2) ≤ energyDensity he u w z t y := by
  rw [energyDensity, ← Finset.sum_add_distrib]
  refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _
  linarith [sq_nonneg (deriv (fun s => (z s).1 y k) t)]

/-- The flux through a small field with bounded derivatives. -/
private theorem exists_mul_abs_integral_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) : ∃ C, 0 ≤ C ∧
    ∀ {F : Y → Fin 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F → ∀ {D δ K ε : ℝ}, 0 < δ → 0 < ε →
      ∀ F' r z t, ∀ Z : Y → Fin 3 → ℝ, 1 ≤ r → IsSmoothFunctionFamily F' → IsSmoothFamily z →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Z → (∀ y, ‖F' t y‖ ≤ D ∧ (Z y ≠ 0 → F' t y = F y)) →
      (∀ y, ‖Z y‖ ≤ δ ∧ ∀ i k, |frameDeriv e i (fun y => Z y k) y| ≤ K) →
      r * |∫ y, √(F y ⬝ᵥ F y + r⁻¹) * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y)
        ∂frameVolume e| ≤
        (C * (δ + (δ + K ^ 2 / δ) * ε) + 2 * δ) *
          ∫ y, energyDensity he u (fun t => r • F' t) z t y ∂frameVolume e +
        (C * ((δ + K ^ 2 / δ) * (1 / ε + 2 * D)) + 2 * δ) * (frameVolume e).real univ * r := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_norm_sq_mul_starCurvature_le (he := he) hdir hn
  refine ⟨C, hC0, fun {F} hF {D δ K ε} hδ hε F' r z t Z hr hF' hz hZ h hZδ => ?_⟩
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hint {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    integrable_frameVolume he hg
  have hE1 : Continuous fun p : ℝ × Y => energyDensity he u (fun t => r • F' t) z p.1 p.2 :=
    continuous_energyDensity hdir (hF'.const_smul r) hz
  have hEc : Continuous fun y => energyDensity he u (fun t => r • F' t) z t y := by
    simpa only [Function.comp_def] using hE1.comp (by fun_prop : Continuous fun y : Y => (t, y))
  have hGc : Continuous fun y => gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 :=
    ((isSmoothFunctionFamily_gradientNorm_sq (he := he) (u := u) hdir ha hφ).contMDiff t).continuous
  have hφc : Continuous fun y => ‖(z t).2 y‖ ^ 2 := (hφ.contMDiff t).continuous.norm.pow 2
  have hBc : Continuous fun y => Z y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hZ.continuous).mul
      ((isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).contMDiff t).continuous
  have hNc : Continuous fun y => r * √(F y ⬝ᵥ F y + r⁻¹) := ((continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp hF.continuous).mul ((continuous_apply k).comp hF.continuous)).add
      continuous_const).sqrt.const_mul r
  have hE (y : Y) := le_energyDensity (he := he) (u := u) (fun t => r • F' t) z t y
  have h1 := abs_integral_mul_le (hint hEc) (hint hGc) (hint hφc) (hint (hφc.mul hBc))
    (hint (hNc.mul hBc)) hC0 hδ.le (κ := δ + K ^ 2 / δ) (ε := ε) (M := (1 / ε + 2 * D) * r) (r := r)
    (by positivity) (hC (fun t => (z t).1) (fun t => (z t).2) t Z δ K ha hφ hZ hδ hZδ)
    (fun y => (le_add_of_nonneg_right (by positivity)).trans (hE y)) (fun y => ?_) fun y => ?_
  · have h2 : ∫ y, r * √(F y ⬝ᵥ F y + r⁻¹) *
        (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y) ∂frameVolume e =
          r * ∫ y, √(F y ⬝ᵥ F y + r⁻¹) *
            (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y) ∂frameVolume e := by
      simp only [mul_assoc, integral_const_mul]
    rw [h2, abs_mul, abs_of_pos hr0] at h1
    exact h1.trans_eq (by ring)
  · have h2 := norm_sq_le_of_norm_le (hn y) ((z t).2 y) hr (h y).1 hε
    refine h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_trans ?_ (hE y)) hε.le) _)
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (sq_nonneg _))
  · by_cases hZy : Z y = 0
    · rw [hZy, zero_dotProduct, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (add_nonneg hr0.le (le_trans (by positivity) (hE y)))
    · refine (abs_mul_dotProduct_le hr0.le (abs_mul_sqrt_sub_le (hn y) _ (F y) hr0)
        (hZδ y).1).trans ?_
      rw [Real.sq_sqrt (by positivity), ← (h y).2 hZy]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ((le_add_of_nonneg_left
        (sq_nonneg _)).trans (hE y)) _) (by positivity)

/-- **The flux near the zeros of the field**, where it is nearly a gradient. -/
theorem exists_abs_integral_near_zeros_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {F : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {D : ℝ} (h : ∀ y k, |F y k - frameDeriv e k f y| ≤ D * (F y ⬝ᵥ F y)) {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) : ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ y, c ≤ F y ⬝ᵥ F y → χ y = 0) ∧
      (∃ c' > 0, ∀ y, F y ⬝ᵥ F y < c' → χ y = 1) ∧ ∃ C, ∀ F' r z t, 1 ≤ r →
        IsSmoothFunctionFamily F' → IsSmoothFamily z →
        (∀ y, ‖F' t y‖ ≤ D ∧ (F y ⬝ᵥ F y < c → F' t y = F y)) →
        r * |∫ y, χ y * ∑ k, (F y k - frameDeriv e k f y) *
          MonopoleFloer.starCurvature he u (z t).1 y k ∂frameVolume e| ≤
          C * r + δ * ∫ y, energyDensity he u (fun t => r • F' t) z t y ∂frameVolume e := by
  obtain ⟨C, hC0, hC⟩ := exists_mul_abs_integral_le (he := he) hdir hn
  have hFk (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => F y k := contMDiff_pi_space.1 hF k
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => F y ⬝ᵥ F y :=
    contMDiff_finsetSum fun k _ => (hFk k).mul (hFk k)
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => F y k - frameDeriv e k f y :=
    contMDiff_pi_space.2 fun k => (hFk k).sub
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hf)
  set D' := |D| + 1
  have hD0 : 0 < D' := by positivity
  set b := min c ((δ / (2 * (C + 2) * D')) ^ 2)
  have hb0 : 0 < b := lt_min hc (by positivity)
  set δ₀ := D' * √b
  have hδ0 : 0 < δ₀ := mul_pos hD0 (Real.sqrt_pos.2 hb0)
  have hbδ : (C + 2) * δ₀ ≤ δ / 2 := by
    have h1 : √b ≤ δ / (2 * (C + 2) * D') :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hD0.le)
      (by positivity)).trans_eq ?_
    field_simp
  let θ (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s / b)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ0 (s : ℝ) (hs : b ≤ s) : θ s = 0 := Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ hb0]
    linarith)
  have hθ1 (s : ℝ) (hs : s < b / 2) : θ s = 1 := Real.smoothTransition.one_of_one_le (by
    have h1 : 2 * s / b ≤ 1 := (div_le_one hb0).2 (by linarith)
    linarith)
  obtain ⟨K, hK⟩ := exists_weightedField he hF hη hD0.le (fun y k => (h y k).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _))) hθ
    (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hθ0
  set A := C * (δ₀ + K ^ 2 / δ₀)
  have hA : 0 ≤ A := by positivity
  set ε := δ / (2 * (A + 1))
  have hε : 0 < ε := by positivity
  refine ⟨fun y => θ (F y ⬝ᵥ F y), fun y => hθ.contMDiff.contMDiffAt.comp y (hN y),
    fun y hy => hθ0 _ ((min_le_left _ _).trans hy), ⟨b / 2, by positivity, fun y => hθ1 _⟩,
    (C * ((δ₀ + K ^ 2 / δ₀) * (1 / ε + 2 * D)) + 2 * δ₀) * (frameVolume e).real univ,
    fun F' r z t hr hF' hz h' => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨Z, hZ, hZη, hZδ, hZK⟩ := hK r⁻¹ (inv_pos.2 hr0) (inv_le_one_of_one_le₀ hr)
  have h1 := hC hF hδ0 hε F' r z t Z hr hF' hz hZ (fun y => ⟨(h' y).1, fun hy => (h' y).2 ?_⟩)
    fun y => ⟨hZδ y, fun i k => hZK y i k⟩
  · have h2 (y : Y) : θ (F y ⬝ᵥ F y) * ∑ k, (F y k - frameDeriv e k f y) *
        MonopoleFloer.starCurvature he u (z t).1 y k =
          √(F y ⬝ᵥ F y + r⁻¹) * (Z y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y) := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Finset.mul_sum Finset.univ
        (fun k => Z y k * MonopoleFloer.starCurvature he u (z t).1 y k) _).symm
      rw [← mul_assoc, ← mul_assoc, hZη]
    have h3 : 0 ≤ ∫ y, energyDensity he u (fun t => r • F' t) z t y ∂frameVolume e :=
      integral_nonneg fun y => le_trans (by positivity) (le_energyDensity _ z t y)
    have h4 : A * ε ≤ δ / 2 := by
      have h5 : A * ε = δ / 2 * (A / (A + 1)) := by
        simp only [ε]
        field_simp
      rw [h5]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h5 : C * (δ₀ + (δ₀ + K ^ 2 / δ₀) * ε) + 2 * δ₀ ≤ δ := by
      have h6 : C * (δ₀ + (δ₀ + K ^ 2 / δ₀) * ε) + 2 * δ₀ = (C + 2) * δ₀ + A * ε := by
        simp only [A]
        ring
      linarith
    rw [integral_congr_ae (.of_forall h2)]
    refine h1.trans ((add_comm _ _).trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right h5 h3) _))
  · by_contra! hy'
    refine hy (funext fun k => ?_)
    have h2 := hZη y k
    rw [hθ0 _ ((min_le_left _ _).trans hy'), zero_mul] at h2
    refine (mul_eq_zero.1 h2).resolve_left (Real.sqrt_pos.2 ?_).ne'
    exact add_pos_of_nonneg_of_pos (hc.le.trans hy') (inv_pos.2 hr0)

end SeibergWitten.MovingPath
