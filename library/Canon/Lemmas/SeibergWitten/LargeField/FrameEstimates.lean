/-
Estimates at a point by the derivatives of the frame.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Estimates by the derivatives of the frame

The terms of lower order in the Laplacian of the spinor of a solution are bounded at each point by
the structure functions of the frame, their derivatives and the derivatives of the unit field.

## Main results

* `SeibergWitten.LargeField.norm_spinCoeff_le`, `SeibergWitten.LargeField.norm_leftCurvature_le`:
  the spin connection and its curvature.
* `SeibergWitten.LargeField.norm_laplacianRemainder_le`: the terms in the Laplacian of the spinor.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The length of an imaginary quaternion with bounded components. -/
theorem norm_imQ_le_of_abs_le {w : Fin 3 → ℝ} {B : ℝ} (hw : ∀ k, |w k| ≤ B) :
    ‖imQ w‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw 0)
  have h (k : Fin 3) : w k ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (hw k)).1 (abs_le.1 (hw k)).2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  nlinarith [h 0, h 1, h 2, sq_nonneg B]

/-- A component of the structure functions. -/
private def structureCoord (k l m : Fin 3) : (Fin 3 → Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj m : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
    (ContinuousLinearMap.proj l : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ∘L
      ContinuousLinearMap.proj k

/-- The coefficients of the Levi-Civita connection in terms of the structure functions. -/
private def connectionCoord (i j k : Fin 3) : (Fin 3 → Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (structureCoord i j k - structureCoord j k i + structureCoord k i j)

/-- The spin connection in terms of the structure functions. -/
private def spinForm (j : Fin 3) : (Fin 3 → Fin 3 → Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  imQCLM ∘L ContinuousLinearMap.pi
    ![connectionCoord j 1 2, connectionCoord j 2 0, connectionCoord j 0 1]

private theorem norm_spinForm_le (j : Fin 3) {c : Fin 3 → Fin 3 → Fin 3 → ℝ} {B : ℝ}
    (hc : ∀ k l m, |c k l m| ≤ B) : ‖spinForm j c‖ ≤ 3 * B := by
  have h (k l m : Fin 3) : |connectionCoord k l m c| ≤ 3 / 2 * B := by
    have h1 := abs_le.1 (hc k l m)
    have h2 := abs_le.1 (hc l m k)
    have h3 := abs_le.1 (hc m k l)
    have h4 : connectionCoord k l m c = (1 / 2) * (c k l m - c l m k + c m k l) := rfl
    rw [h4, abs_le]
    constructor <;> linarith
  have h1 : ‖spinForm j c‖ ≤ 2 * (3 / 2 * B) := norm_imQ_le_of_abs_le fun k => by
    fin_cases k <;> exact h _ _ _
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {y : Y} {B Z : ℝ}

private theorem spinCoeff_eq (j : Fin 3) :
    spinCoeff he j = fun y => spinForm j fun k l m => structureFunction he k l m y := by
  funext y
  have h (i j k : Fin 3) : frameLeviCivitaCoeff he i j k y =
      connectionCoord i j k fun k l m => structureFunction he k l m y := by
    simp [frameLeviCivitaCoeff, connectionCoord, structureCoord]
    ring
  simp only [spinCoeff, h]
  rfl

/-- The spin connection. -/
theorem norm_spinCoeff_le (hB : ∀ i j k, |structureFunction he i j k y| ≤ B) (j : Fin 3) :
    ‖spinCoeff he j y‖ ≤ 3 * B := by
  rw [spinCoeff_eq]
  exact norm_spinForm_le j hB

/-- The derivatives of the spin connection. -/
theorem norm_frameDeriv_spinCoeff_le
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z) (i j : Fin 3) :
    ‖frameDeriv e i (spinCoeff he j) y‖ ≤ 3 * Z := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → Fin 3 → ℝ) ∞
      fun y k l m => structureFunction he k l m y :=
    contMDiff_pi_space.2 fun k => contMDiff_pi_space.2 fun l => contMDiff_pi_space.2 fun m =>
      contMDiff_structureFunction he k l m
  rw [spinCoeff_eq, frameDeriv_clm_apply e i (spinForm j) (hc.mdifferentiableAt (by simp))]
  refine norm_spinForm_le j fun k l m => ?_
  have h := frameDeriv_clm_apply e i (structureCoord k l m)
    (hc.mdifferentiableAt (x := y) (by simp))
  exact (congrArg abs h.symm).trans_le (hZ i k l m)

/-- The covariant derivative of a field of Clifford elements. -/
theorem norm_unitDeriv_le (hB : ∀ i j k, |structureFunction he i j k y| ≤ B) (i : Fin 3)
    (q : Y → ℍ[ℝ]) :
    ‖unitDeriv he (some i) q y‖ ≤ ‖frameDeriv e i q y‖ + 3 * B * ‖q y‖ := by
  have h : ‖leftForm he (some i) y‖ ≤ 3 / 2 * B := by
    have h1 := norm_spinCoeff_le hB i
    rw [leftForm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_right h (norm_nonneg (q y))
  linarith

/-- The curvature of the spin connection. -/
theorem norm_leftCurvature_le (hB : ∀ i j k, |structureFunction he i j k y| ≤ B)
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z) (k : Fin 3) :
    ‖leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k‖ ≤ 3 * Z + 9 * B ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have hS := norm_spinCoeff_le hB
  have hD := norm_frameDeriv_spinCoeff_le hZ
  have h1 : ‖∑ m, structureFunction he (k + 1) (k + 2) m y • spinCoeff he m y‖ ≤
      3 * (B * (3 * B)) := by
    refine (norm_sum_le_of_le _ fun m _ => ?_).trans_eq ((Finset.sum_const (B * (3 * B))).trans
      (by simp))
    rw [norm_smul]
    exact mul_le_mul (hB _ _ _) (hS m) (norm_nonneg _) hB0
  have h2 (i j : Fin 3) : ‖spinCoeff he i y * spinCoeff he j y‖ ≤ 3 * B * (3 * B) := by
    rw [norm_mul]
    exact mul_le_mul (hS i) (hS j) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
  have h3 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hD (k + 1) (k + 2)) (hD (k + 2) (k + 1)))) h1)
  have h4 := (norm_sub_le _ _).trans (add_le_add (h2 (k + 1) (k + 2)) (h2 (k + 2) (k + 1)))
  linarith

/-- **The terms of lower order in the Laplacian of the spinor of a solution.** -/
theorem norm_laplacianRemainder_le (hB : ∀ i j k, |structureFunction he i j k y| ≤ B)
    (hZ : ∀ i j k l, |frameDeriv e i (structureFunction he j k l) y| ≤ Z)
    (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) :
    ‖laplacianRemainder he u 0 a f t y‖ ≤
      36 * B * gradientNorm he u a f t y + (9 * Z + 27 * B ^ 2) * ‖f t y‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have h1 (k : Fin 3) : ‖imQ (Pi.single k 1 : Fin 3 → ℝ)‖ = 1 := norm_imQ (by simp)
  have hG (j : Fin 3) := norm_covariantPath_le (he := he) (u := u) (a := a) (f := f) (some j) t y
  set G := gradientNorm he u a f t y
  have h2 (k : Fin 3) : ‖∑ j : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y *
      covariantPath he u a (some j) f t y‖ ≤ 3 * (3 * B * G) := by
    refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq ((Finset.sum_const (3 * B * G)).trans
      (by simp))
    have h3 := norm_unitDeriv_le hB k fun _ => imQ (Pi.single j 1)
    rw [frameDeriv_fun_const, norm_zero, zero_add, h1, mul_one] at h3
    rw [norm_mul]
    exact mul_le_mul h3 (hG j) (norm_nonneg _) (by positivity)
  have h3 (k : Fin 3) : ‖∑ m, structureFunction he (k + 1) (k + 2) m y •
      covariantPath he u a (some m) f t y‖ ≤ 3 * (B * G) := by
    refine (norm_sum_le_of_le _ fun m _ => ?_).trans_eq ((Finset.sum_const (B * G)).trans
      (by simp))
    rw [norm_smul]
    exact mul_le_mul (hB _ _ _) (hG m) (norm_nonneg _) hB0
  have h4 : (-1 / 2 : ℝ) • (imQ ((0 : Y → Fin 3 → ℝ) y) * f t y * imQ (direction he u y)) = 0 := by
    have : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
    simp [this]
  rw [laplacianRemainder, h4, add_zero]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq ((Finset.sum_const
    (3 * (3 * B * G) + 3 * (B * G) + (3 * Z + 9 * B ^ 2) * ‖f t y‖)).trans ?_)
  · rw [norm_mul, h1, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h2 k) (h3 k))) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_leftCurvature_le hB hZ k) (norm_nonneg _)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The terms of first order in the Laplacian of the square of the length of a spinor. -/
theorem abs_sum_frameDivergence_mul_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hB : ∀ i j k, |structureFunction he i j k y| ≤ B) {f : Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (a : ℝ → Y → Fin 3 → ℝ) (t : ℝ) :
    |∑ i, frameDivergence he i y * frameDeriv e i (fun y => ‖f y‖ ^ 2) y| ≤
      18 * B * ‖f y‖ * gradientNorm he u a (fun _ => f) t y := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have hf' : IsSmoothFunctionFamily fun (_ : ℝ) => f := isSmoothFunctionFamily_const hf
  set G := gradientNorm he u a (fun _ => f) t y
  have h1 (i : Fin 3) : |frameDivergence he i y| ≤ 3 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hB j i j).trans_eq
      (by simp))
  have h2 (i : Fin 3) : |frameDeriv e i (fun y => ‖f y‖ ^ 2) y| ≤ 2 * (‖f y‖ * G) := by
    have h3 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some i) hf' hf') t) y
    simp only [pathDeriv, real_inner_self_eq_norm_sq] at h3
    have h4 := (abs_real_inner_le_norm (f y) (covariantPath he u a (some i) (fun _ => f) t y)).trans
      (mul_le_mul_of_nonneg_left (norm_covariantPath_le (some i) t y) (norm_nonneg _))
    rw [h3, real_inner_comm (f y), ← two_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h4 zero_le_two
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul (h1 i) (h2 i) (abs_nonneg _) (by positivity))).trans_eq ?_)
  simp
  ring

end SeibergWitten.LargeField
