/-
The small part of a solution with a large perturbation, in the mean.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MeanGradient

/-!
# The small part of a solution in the mean

Let `φ = α + β` be the spinor of a solution on a three-manifold with a large perturbation `r v`.
The integral of `r² |β|²` is bounded by that of `|∇ φ|² + 1`, with a constant that depends only on
the bounds for the frame.

## Main results

* `SeibergWitten.LargeField.exists_integral_betaPath_le`: the bound.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {K : ℝ}

/-- The second covariant derivatives of a field of Clifford elements. -/
theorem norm_unitDeriv_unitDeriv_le {y : Y} {B Z : ℝ}
    (hB : ∀ i j k, |structureFunction he i j k y| ≤ B)
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z) {V : Y → ℍ[ℝ]}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ V) (i : Fin 3) (h0 : ‖V y‖ = 1)
    (h1 : ‖frameDeriv e i V y‖ ≤ 2 * B) (h2 : ‖frameDeriv e i (frameDeriv e i V) y‖ ≤ 2 * Z) :
    ‖unitDeriv he (some i) (unitDeriv he (some i) V) y‖ ≤ 5 * Z + 21 * B ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  let C : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  have hC (p q : ℍ[ℝ]) : ‖C p q‖ ≤ 2 * (‖p‖ * ‖q‖) := by
    refine (norm_sub_le (p * q) (q * p)).trans_eq ?_
    rw [norm_mul, norm_mul]
    ring
  have hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (leftForm he (some i)) := contMDiff_leftForm _
  have hs := contMDiff_totalSpace_of_isLocalFrameOn he i
  have h3 : unitDeriv he (some i) V =
      fun y => frameDeriv e i V y + C (leftForm he (some i) y) (V y) := rfl
  have hS := norm_spinCoeff_le hB i
  have hD := norm_frameDeriv_spinCoeff_le hZ i i
  have h4 : ‖leftForm he (some i) y‖ ≤ 3 / 2 * B := by
    rw [leftForm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h5 : ‖frameDeriv e i (leftForm he (some i)) y‖ ≤ 3 / 2 * Z := by
    have h6 := frameDeriv_clm_apply e i ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((contMDiff_spinCoeff (he := he) i).mdifferentiableAt (x := y) (by simp))
    have h7 : frameDeriv e i (leftForm he (some i)) y =
      (1 / 2 : ℝ) • frameDeriv e i (spinCoeff he i) y := h6
    rw [h7, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h6 : ‖frameDeriv e i (unitDeriv he (some i) V) y‖ ≤ 5 * Z + 6 * B ^ 2 := by
    rw [h3, frameDeriv_fun_add e i ((contMDiff_frameDeriv hs hV).mdifferentiableAt (by simp))
      ((contMDiff_bilin C hL hV).mdifferentiableAt (by simp)), frameDeriv_fun_bilin e i C
        (hL.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))]
    refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_add_le _ _).trans (add_le_add
      ((hC _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
        zero_le_two)) ((hC _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul h4 h1 (norm_nonneg _)
          (by positivity)) zero_le_two))))).trans_eq ?_)
    rw [h0]
    ring
  have h7 := norm_unitDeriv_le hB i V
  have h8 := norm_unitDeriv_le hB i (unitDeriv he (some i) V)
  rw [h0] at h7
  nlinarith

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of the unit field as those of a field of Clifford elements. -/
theorem frameDeriv_imQ (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (i : Fin 3) :
    frameDeriv e i (fun y => imQ (v y)) =
      fun y => imQ fun k => frameDeriv e i (fun z => v z k) y := by
  refine (frameDeriv_clm_comp hv imQCLM i).trans (funext fun y => congrArg imQ (funext fun k => ?_))
  exact congrFun (frameDeriv_clm_comp hv (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 => ℝ) k) i).symm y

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The terms of lower order in the Laplacian of the part `β` of a solution. -/
theorem norm_betaRemainder_le (h : HasFrameBounds he u v K) {y : Y} {Z : ℝ}
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z)
    (hZ' : ∀ i j k, |frameDeriv e i (frameDeriv e j fun z => v z k) y| ≤ Z)
    (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) :
    ‖(1 / 2 : ℝ) • laplacianRemainder he u 0 a f t y +
      (1 / 2 : ℝ) • (imQ (v y) * laplacianRemainder he u 0 a f t y * imQ (direction he u y) +
        ∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * f t y +
          (2 : ℝ) • (unitDeriv he i (fun y => imQ (v y)) y * covariantPath he u a i f t y)) *
            imQ (direction he u y))‖ ≤
      51 * K * gradientNorm he u a f t y + (17 * Z + 59 * K ^ 2) * ‖f t y‖ := by
  have hB (i j k : Fin 3) := h.abs_structureFunction_le i j k y
  have hK : 0 ≤ K := (abs_nonneg _).trans (hB 0 0 0)
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 0 0 0)
  have hN := norm_imQ (h.dotProduct_direction y)
  have hv1 := norm_imQ (h.dotProduct_self y)
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp h.smooth
  have hR := norm_laplacianRemainder_le (u := u) hB hZ a f t
  set R := laplacianRemainder he u 0 a f t y
  have hG (j : Option (Fin 3)) := norm_covariantPath_le (he := he) (u := u) (a := a) (f := f) j t y
  set G := gradientNorm he u a f t y
  have h1 (i : Fin 3) : ‖frameDeriv e i (fun y => imQ (v y)) y‖ ≤ 2 * K := by
    rw [frameDeriv_imQ h.smooth]
    exact norm_imQ_le_of_abs_le fun k => h.abs_frameDeriv_le i k y
  have h2 (i : Fin 3) : ‖frameDeriv e i (frameDeriv e i fun y => imQ (v y)) y‖ ≤ 2 * Z := by
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e i (fun z => v z k) y :=
      contMDiff_pi_space.2 fun k => contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) (contMDiff_pi_space.1 h.smooth k)
    rw [frameDeriv_imQ h.smooth, frameDeriv_imQ h3]
    exact norm_imQ_le_of_abs_le fun k => hZ' i i k
  have h3 (i : Fin 3) := norm_unitDeriv_unitDeriv_le hB hZ hV i hv1 (h1 i) (h2 i)
  have h4 (i : Fin 3) : ‖unitDeriv he (some i) (fun y => imQ (v y)) y‖ ≤ 5 * K := by
    refine (norm_unitDeriv_le hB i _).trans ?_
    rw [hv1]
    linarith [h1 i]
  have h5 : ‖∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * f t y +
      (2 : ℝ) • (unitDeriv he i (fun y => imQ (v y)) y * covariantPath he u a i f t y)) *
        imQ (direction he u y)‖ ≤
          3 * ((5 * Z + 21 * K ^ 2) * ‖f t y‖ + 2 * (5 * K * G)) := by
    have h6 (q : Y → ℍ[ℝ]) : unitDeriv he none q y = 0 := rfl
    rw [Fintype.sum_option, h6, h6, zero_mul, zero_mul, smul_zero, add_zero, zero_mul, zero_add]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq ((Finset.sum_const
      ((5 * Z + 21 * K ^ 2) * ‖f t y‖ + 2 * (5 * K * G))).trans (by simp [mul_add]))
    rw [norm_mul, hN, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h3 i) (norm_nonneg _)
    · rw [norm_smul, Real.norm_two, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h4 i) (hG _) (norm_nonneg _) (by positivity))
        zero_le_two
  have h6 : ‖imQ (v y) * R * imQ (direction he u y)‖ = ‖R‖ := by
    rw [norm_mul, norm_mul, hv1, hN, one_mul, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h7 := (norm_add_le _ _).trans (add_le_add h6.le h5)
  have hf := norm_nonneg (f t y)
  nlinarith [mul_nonneg hZ0 hf, mul_nonneg (sq_nonneg K) hf]

/-- The Laplacian of the square of the length of the part `β` of a solution. -/
theorem le_sum_frameDeriv_norm_betaPath_sq (h : HasFrameBounds he u v K) {r : ℝ} (hr : 0 < r)
    (hrK : 164 * K ^ 2 ≤ r) {x : MonopoleFloer.Field Y} (hx : IsPath he u v 0 r fun _ => x) {y : Y}
    (hx2 : ‖x.2 y‖ ^ 2 ≤ 2) {Z : ℝ}
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z)
    (hZ' : ∀ i j k, |frameDeriv e i (frameDeriv e j fun z => v z k) y| ≤ Z) :
    r / 2 * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 - 4 / r * (5202 * K ^ 2 *
      gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 + 2312 * Z ^ 2 + 27848 * K ^ 4) ≤
    ∑ i, (frameDeriv e i (frameDeriv e i fun y => ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) y +
      frameDivergence he i y *
        frameDeriv e i (fun y => ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) y) := by
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hB (i j k : Fin 3) := h.abs_structureFunction_le i j k y
  have hK : 0 ≤ K := (abs_nonneg _).trans (hB 0 0 0)
  have hb := isSmoothFunctionFamily_betaPath (he := he) h.contMDiff_direction h.smooth hx.smooth
  have hb' : (fun (_ : ℝ) y => (1 / 2 : ℝ) • x.2 y +
      (1 / 2 : ℝ) • (imQ (v y) * x.2 y * imQ (direction he u y))) =
        betaPath he u v fun _ => x := by
    funext t y
    rw [betaPath, betaPart, smul_add]
  have h1 := pathLaplacian_norm_sq h.contMDiff_direction h.dotProduct_direction
    (isSmoothFunctionFamily_const hs.1) hb 0 y
  obtain ⟨T, hT, h2⟩ : ∃ T, ‖T‖ ≤ 51 * K * gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y +
      (17 * Z + 59 * K ^ 2) * ‖x.2 y‖ ∧
        covariantLaplacian he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y =
          (r / 2 * (‖x.2 y‖ ^ 2 + 1)) • betaPath he u v (fun _ => x) 0 y + T := by
    refine ⟨_, norm_betaRemainder_le h hZ hZ' (fun _ => x.1) (fun _ => x.2) 0, ?_⟩
    rw [← hb']
    exact covariantLaplacian_part_eq h.contMDiff_direction h.dotProduct_direction h.smooth
      h.dotProduct_self (one_pow 2) (hx.isPathAt 0 y)
  have h4 := abs_sum_frameDivergence_mul_le h.contMDiff_direction h.dotProduct_direction hB
    (hb.contMDiff 0) (fun _ => x.1) 0
  have h5 : pathLaplacian e (fun t y => ‖betaPath he u v (fun _ => x) t y‖ ^ 2) 0 y =
      ∑ i, frameDeriv e i (frameDeriv e i fun y => ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) y :=
    pathLaplacian_const (fun y => ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) 0 y
  have h6 := (abs_real_inner_le_norm (betaPath he u v (fun _ => x) 0 y) T).trans
    (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
  rw [Finset.sum_add_distrib, ← h5, h1, h2, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← gradientNorm_sq]
  change |_| ≤ 18 * K * _ * gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y at h4
  set G := gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y
  set H := gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y
  set b := ‖betaPath he u v (fun _ => x) 0 y‖
  set A := 51 * K * G + (17 * Z + 59 * K ^ 2) * ‖x.2 y‖
  have h7 : A ^ 2 ≤ 5202 * K ^ 2 * G ^ 2 + 2312 * Z ^ 2 + 27848 * K ^ 4 := by
    have h8 := _root_.add_sq_le (a := 51 * K * G) (b := (17 * Z + 59 * K ^ 2) * ‖x.2 y‖)
    have h9 := _root_.add_sq_le (a := 17 * Z) (b := 59 * K ^ 2)
    have h10 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg (17 * Z + 59 * K ^ 2))
    refine h8.trans ?_
    rw [mul_pow (17 * Z + 59 * K ^ 2)]
    linarith
  have h8 : 2 * (b * A) ≤ r / 4 * b ^ 2 + 4 / r * A ^ 2 := by
    have h9 : r / 4 * b ^ 2 + 4 / r * A ^ 2 - 2 * (b * A) = 1 / r * (2 * A - r * b / 2) ^ 2 := by
      field_simp
      ring
    have h10 : 0 ≤ 1 / r * (2 * A - r * b / 2) ^ 2 := by positivity
    linarith
  have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 / r)
  have h10 := mul_le_mul_of_nonneg_right hrK (sq_nonneg b)
  have h11 : 0 ≤ r * ‖x.2 y‖ ^ 2 * b ^ 2 := by positivity
  have h12 := sq_nonneg (H - 9 / 2 * K * b)
  have h13 := (abs_le.1 h4).1
  have h14 := (abs_le.1 h6).1
  nlinarith

variable [CompactSpace Y] [T2Space Y]

/-- **The small part of a solution in the mean.** -/
theorem exists_integral_betaPath_le (K : ℝ) :
    ∃ C, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ), HasFrameBounds he u v K → ∀ r ≥ C,
        ∀ x, IsPath he u v 0 r (fun _ => x) → (∀ y, ‖x.2 y‖ ^ 2 ≤ 2) →
          r ^ 2 * ∫ y, ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ∂frameVolume e ≤
            C * (∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e +
              1) := by
  refine ⟨1 + 41616 * K ^ 2 + 1997568 * K + 222784 * K ^ 5, fun e he u v h r hr x hx hx2 => ?_⟩
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  have hr1 : 1 + 41616 * K ^ 2 ≤ r := le_trans (by
    have : 0 ≤ 1997568 * K + 222784 * K ^ 5 := by positivity
    linarith) hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 :=
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_betaPath (he := he)
      h.contMDiff_direction h.smooth hx.smooth)).contMDiff 0
  have hbc := hb.continuous
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (i : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  have hG := continuous_gradientNorm_sq (he := he) h.contMDiff_direction hs
  obtain ⟨Z, hZc, hZ, hZ', hZi⟩ := h.exists_secondDeriv_le
  have h1 := integral_comp_mul_laplacian_nonpos he hb (χ := fun _ => 1) contDiff_const
    monotone_const
  simp only [one_mul] at h1
  have h2 := integral_mono (μ := frameVolume e) (integrable_frameVolume he (by fun_prop))
    (integrable_frameVolume he (continuous_finsetSum _ fun i _ => (hd (hd hb i) i).continuous.add
      ((contMDiff_frameDivergence he i).continuous.mul (hd hb i).continuous)))
    fun y => le_sum_frameDeriv_norm_betaPath_sq h hr0 (by nlinarith) hx (hx2 y) (hZ y) (hZ' y)
  have hi {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume he hf
  have hX : 0 ≤ ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const_mul,
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
      (hi (by fun_prop)), integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at h2
  set X := ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e
  set b := ∫ y, ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ∂frameVolume e
  have h3 := mul_le_mul_of_nonneg_right h.volume_le (by positivity : 0 ≤ 27848 * K ^ 4)
  have h4 : r / 2 * b ≤ 4 / r * (5202 * K ^ 2 * X + 2312 * (108 * K) + K * (27848 * K ^ 4)) := by
    refine (sub_nonpos.1 (h2.trans h1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * r)
  have h6 : 2 * r * (4 / r * (5202 * K ^ 2 * X + 2312 * (108 * K) + K * (27848 * K ^ 4))) =
      8 * (5202 * K ^ 2 * X + 2312 * (108 * K) + K * (27848 * K ^ 4)) := by
    field_simp
    ring
  have h7 : 0 ≤ (1 + 1997568 * K + 222784 * K ^ 5) * X := by positivity
  have h8 : 0 ≤ 1 + 41616 * K ^ 2 := by positivity
  nlinarith

end SeibergWitten.LargeField
