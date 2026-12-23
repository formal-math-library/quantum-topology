/-
The Laplacian of the spinor of a solution for the metric of the frame.
-/
import Canon.Lemmas.SeibergWitten.Generic.Coefficients
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core

/-!
# The Laplacian of the spinor for the metric

The Laplacian of the metric in which the frame is orthonormal differs from the sum of the second
derivatives along the frame by terms of first order.  With these terms the Laplacian of the spinor
of a solution has no error of first order.  So for the part `α` of the spinor that of `|α|²` is
`2 |∇ α|² + r (|φ|² - 1) |α|²` up to errors without the derivative of `α`.

## Main results

* `SeibergWitten.LargeField.sum_units_mul_unitDeriv`: the identity behind it.
* `SeibergWitten.LargeField.exists_abs_metricLaplacian_sub_le`: the Laplacians of `|α|²` and `|β|²`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The Clifford trace of the connection, as an identity between numbers: `c` are the structure
constants, `S` the spin connection. -/
theorem sum_units_mul_commutator {c : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j k, c i j k = -c j i k) {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ i j k, Γ i j k = (c i j k - c j k i + c k i j) / 2) {S : Fin 3 → ℍ[ℝ]}
    (hS : ∀ i, S i = ⟨0, Γ i 1 2, Γ i 2 0, Γ i 0 1⟩) (j : Fin 3) :
    ∑ k : Fin 3, (imQ (Pi.single k 1) * ((1 / 2 : ℝ) • (S k * imQ (Pi.single j 1) -
      imQ (Pi.single j 1) * S k)) + c (k + 1) (k + 2) j • imQ (Pi.single k 1)) =
      -((∑ i, c i j i : ℝ) : ℍ[ℝ]) := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have c0 : ∀ i k, c i i k = 0 := fun i k => self_eq_neg.1 (hc i i k)
  have h0 : ∀ i, (S i).re = 0 := fun i => by rw [hS]
  have h1 : ∀ i, (S i).imI = Γ i 1 2 := fun i => by rw [hS]
  have h2 : ∀ i, (S i).imJ = Γ i 2 0 := fun i => by rw [hS]
  have h3 : ∀ i, (S i).imK = Γ i 0 1 := fun i => by rw [hS]
  fin_cases j <;> ext <;>
    simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h0, h1, h2, h3, hΓ, e11, e12, e21,
      e22, c0, hc 1 0, hc 2 1, hc 0 2] <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
  {f : ℝ → Y → ℍ[ℝ]}

/-- **The Clifford trace of the connection** gives the divergences of the frame. -/
theorem sum_units_mul_unitDeriv (y : Y) (W : Fin 3 → ℍ[ℝ]) :
    ∑ k : Fin 3, imQ (Pi.single k 1) *
      ((∑ j : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y * W j) +
        ∑ m, structureFunction he (k + 1) (k + 2) m y • W m) =
      -∑ j, frameDivergence he j y • W j := by
  have h1 (j : Fin 3) := sum_units_mul_commutator (c := fun i j m => structureFunction he i j m y)
    (fun i j k => structureFunction_swap he i j k y)
    (Γ := fun i j k => frameLeviCivitaCoeff he i j k y) (fun i j k => rfl)
    (S := fun i => spinCoeff he i y) (fun i => rfl) j
  have h2 (k j : Fin 3) : unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y =
      (1 / 2 : ℝ) • (spinCoeff he k y * imQ (Pi.single j 1) -
        imQ (Pi.single j 1) * spinCoeff he k y) := by
    rw [unitDeriv, frameDeriv_fun_const, zero_add, leftForm, smul_mul_assoc, mul_smul_comm,
      smul_sub]
  have h3 (j : Fin 3) : frameDivergence he j y • W j =
      ((∑ i, structureFunction he i j i y : ℝ) : ℍ[ℝ]) * W j :=
    (Quaternion.coe_mul_eq_smul _ _).symm
  simp only [h3, ← Finset.sum_neg_distrib, ← neg_mul, ← h1, h2, Finset.sum_mul, Finset.mul_sum,
    mul_add, add_mul, Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hdir hn in
/-- **The Laplacian of the square of the length.** -/
theorem metricLaplacian_norm_sq (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (t : ℝ) (y : Y) : metricLaplacian he (fun t y => ‖f t y‖ ^ 2) t y =
      2 * gradientNorm he u a f t y ^ 2 + 2 * ⟪f t y, covariantLaplacian he u a f t y +
        ∑ j, frameDivergence he j y • covariantPath he u a (some j) f t y⟫ := by
  have h1 (j : Fin 3) : frameDeriv e j (fun y => ‖f t y‖ ^ 2) y =
      2 * ⟪f t y, covariantPath he u a (some j) f t y⟫ := by
    have h2 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some j) hf hf) t) y
    simp only [real_inner_self_eq_norm_sq] at h2
    refine h2.trans ?_
    rw [real_inner_comm (f t y), two_mul]
  simp only [metricLaplacian, pathLaplacian_norm_sq (a := a) hdir hn ha hf, h1, gradientNorm_sq,
    inner_add_right, inner_sum, real_inner_smul_right, mul_add, Finset.mul_sum]
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The part of the Laplacian of a solution that has lower order. -/
theorem laplacianRemainder_eq (t : ℝ) (y : Y) : laplacianRemainder he u b a f t y =
    -(∑ j, frameDivergence he j y • covariantPath he u a (some j) f t y) +
      ((∑ k : Fin 3, imQ (Pi.single k 1) * (leftCurvature
        (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y)) +
      (-1 / 2 : ℝ) • (imQ (b y) * f t y * imQ (direction he u y))) := by
  have h1 := sum_units_mul_unitDeriv (he := he) y fun j => covariantPath he u a (some j) f t y
  rw [laplacianRemainder, ← h1, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_add]

/-- The derivative of a field of units anticommutes with it. -/
theorem unitDeriv_mul_of_mul_self {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (h : ∀ y, q y * q y = -1) (i : Option (Fin 3)) (y : Y) :
    unitDeriv he i q y * q y = -(q y * unitDeriv he i q y) := by
  cases i with
  | none => simp [unitDeriv]
  | some i =>
    have hd := hq.mdifferentiableAt (x := y) (by simp)
    have h1 := frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hd hd
    simp only [ContinuousLinearMap.mul_apply', h, frameDeriv_fun_const] at h1
    have h2 := h y
    rw [unitDeriv, ← add_eq_zero_iff_eq_neg]
    generalize frameDeriv e i q y = d at *
    generalize leftForm he (some i) y = L at *
    generalize q y = p at *
    calc _ = d * p + p * d + (L * (p * p) - p * p * L) := by noncomm_ring
      _ = 0 := by rw [← h1, h2]; noncomm_ring

/-- The product with a derivative of the unit vector exchanges the two parts. -/
theorem two_mul_inner_mul_mul {v n : Fin 3 → ℝ} {α X q : ℍ[ℝ]} (hα : imQ v * α = α * imQ n)
    (hX : imQ v * X = X * imQ n - q * α) (hq : q * imQ v = -(imQ v * q)) :
    2 * ⟪α, q * X * imQ n⟫ = ⟪α, q * q * α⟫ := by
  have h1 : q * X * imQ n = q * q * α - imQ v * (q * X) := by
    have h2 : X * imQ n = imQ v * X + q * α := by rw [hX, sub_add_cancel]
    rw [mul_assoc, h2, mul_add, ← mul_assoc, hq]
    noncomm_ring
  have h2 : ⟪α, imQ v * (q * X)⟫ = -⟪imQ v * α, q * X⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h3 := congrArg (⟪α, ·⟫) h1
  simp only [inner_sub_right, h2, hα, inner_mul_imQ] at h3
  linarith

include hdir hn hv hv1 in
/-- **The Laplacian of the part `α`** of the spinor of a solution. -/
theorem norm_covariantLaplacian_alphaPath_le {K r : ℝ} (hB : HasCoefficientBound he v b K)
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) :
    ‖covariantLaplacian he u (fun t => (z t).1) (alphaPath he u v z) t y +
      ∑ j, frameDivergence he j y •
        covariantPath he u (fun t => (z t).1) (some j) (alphaPath he u v z) t y +
      ∑ i, unitDeriv he i (fun y => imQ (v y)) y *
        covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y * imQ (direction he u y) -
      (r / 2 * (‖(z t).2 y‖ ^ 2 - 1)) • alphaPath he u v z t y‖ ≤
        (6 * K + 2 * K ^ 2) * ‖(z t).2 y‖ := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have hK := hB.nonneg
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hvφ : IsSmoothFunctionFamily fun t y => imQ (v y) * (z t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const hV) hφ
  have hvφn : IsSmoothFunctionFamily fun t y => imQ (v y) * (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hvφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hα : alphaPath he u v z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
      (-1 / 2 : ℝ) • (imQ (v y) * (z t).2 y * imQ (direction he u y)) := by
    funext t y
    rw [alphaPath, alphaPart]
    module
  have h6 := covariantLaplacian_eq hdir hn hz
  rw [laplacianRemainder_eq] at h6
  have h7 (j : Fin 3) : covariantPath he u (fun t => (z t).1) (some j) (alphaPath he u v z) t y =
      (1 / 2 : ℝ) • covariantPath he u (fun t => (z t).1) (some j) (fun t => (z t).2) t y +
        (-1 / 2 : ℝ) • ((unitDeriv he (some j) (fun y => imQ (v y)) y * (z t).2 y +
          imQ (v y) * covariantPath he u (fun t => (z t).1) (some j) (fun t => (z t).2) t y) *
            imQ (direction he u y)) := by
    rw [hα, covariantPath_add _ (hφ.const_smul _) (hvφn.const_smul _),
      covariantPath_const_smul _ _ hφ, covariantPath_const_smul _ _ hvφn,
      covariantPath_mul_direction hdir hn _ hvφ, covariantPath_mul_left _ hV hφ]
  have h8 : covariantLaplacian he u (fun t => (z t).1) (alphaPath he u v z) t y =
      (1 / 2 : ℝ) • covariantLaplacian he u (fun t => (z t).1) (fun t => (z t).2) t y +
        (-1 / 2 : ℝ) • (imQ (v y) * covariantLaplacian he u (fun t => (z t).1)
          (fun t => (z t).2) t y * imQ (direction he u y) +
            ∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * (z t).2 y +
              (2 : ℝ) • (unitDeriv he i (fun y => imQ (v y)) y *
                covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y)) *
                  imQ (direction he u y)) := by
    rw [hα, covariantLaplacian_smul_add_smul hdir ha hφ hvφn,
      covariantLaplacian_mul_mul hdir hn hv ha hφ]
  have h9 : imQ (v y) * (imQ (v y) * (z t).2 y * imQ (direction he u y)) *
      imQ (direction he u y) = (z t).2 y := by
    calc _ = imQ (v y) * imQ (v y) * (z t).2 y * (imQ (direction he u y) *
          imQ (direction he u y)) := by noncomm_ring
      _ = _ := by
        rw [imQ_mul_self_of_dotProduct_self (hv1 y), imQ_mul_self_of_dotProduct_self (hn y)]
        simp
  have h10 := congrFun (congrFun hα t) y
  set φ := (z t).2 y
  set N := imQ (direction he u y)
  set V := imQ (v y)
  set Z₁ := ∑ k : Fin 3, imQ (Pi.single k 1) * (leftCurvature
    (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ)
  set Z := Z₁ + (-1 / 2 : ℝ) • (imQ (b y) * φ * N)
  set D := fun i => covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y
  have key : covariantLaplacian he u (fun t => (z t).1) (alphaPath he u v z) t y +
        ∑ j, frameDivergence he j y •
          covariantPath he u (fun t => (z t).1) (some j) (alphaPath he u v z) t y +
        ∑ i, unitDeriv he i (fun y => imQ (v y)) y * D i * N -
        (r / 2 * (‖φ‖ ^ 2 - 1)) • alphaPath he u v z t y =
      (1 / 2 : ℝ) • (Z - V * Z * N - ∑ i, unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y *
        φ * N - ∑ j, frameDivergence he j y • (unitDeriv he (some j) (fun y => imQ (v y)) y *
          φ * N)) := by
    rw [h8, h6, h10]
    simp only [h7, add_mul, mul_add, smul_add, Finset.sum_add_distrib, smul_mul_assoc,
      mul_smul_comm, ← Finset.smul_sum, h9, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
      smul_comm (frameDivergence he _ y)]
    module
  have hN := norm_imQ (hn y)
  have b1 : ‖Z₁‖ ≤ 3 * (K * ‖φ‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * ‖φ‖) fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB.leftCurvature_le k y) (norm_nonneg _)
  have b2 : ‖(-1 / 2 : ℝ) • (imQ (b y) * φ * N)‖ ≤ K / 2 * ‖φ‖ := by
    rw [norm_smul, norm_mul, norm_mul, hN, mul_one, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_two]
    linarith [mul_le_mul_of_nonneg_right (hB.imQ_le y) (norm_nonneg φ)]
  have b3 : ‖∑ i, unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * φ * N‖ ≤
      4 * (K * ‖φ‖) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * ‖φ‖) fun i _ => ?_).trans_eq (by simp))
    rw [norm_mul, hN, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB.unitDeriv_unitDeriv_le i y) (norm_nonneg _)
  have b4 : ‖∑ j, frameDivergence he j y • (unitDeriv he (some j) (fun y => imQ (v y)) y *
      φ * N)‖ ≤ 3 * (K * (K * ‖φ‖)) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K * (K * ‖φ‖)) fun i _ => ?_).trans_eq (by simp))
    rw [norm_smul, norm_mul, hN, mul_one, norm_mul]
    exact mul_le_mul (hB.frameDivergence_le i y) (mul_le_mul_of_nonneg_right (hB.unitDeriv_le _ y)
      (norm_nonneg _)) (by positivity) hK
  have b5 : ‖Z‖ ≤ 3 * (K * ‖φ‖) + K / 2 * ‖φ‖ := (norm_add_le _ _).trans (add_le_add b1 b2)
  have b6 : ‖V * Z * N‖ = ‖Z‖ := by
    rw [norm_mul, norm_mul, hN, norm_imQ (hv1 y), one_mul, mul_one]
  refine (congrArg norm key).trans_le ?_
  rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
  have b7 := norm_sub_le (Z - V * Z * N -
    ∑ i, unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * φ * N)
      (∑ j, frameDivergence he j y • (unitDeriv he (some j) (fun y => imQ (v y)) y * φ * N))
  have b8 := norm_sub_le (Z - V * Z * N)
    (∑ i, unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * φ * N)
  have b9 := norm_sub_le Z (V * Z * N)
  have b10 : 0 ≤ (K + K ^ 2) * ‖φ‖ := by positivity
  linarith

include hdir hn hv hv1 in
/-- The Laplacian of the square of the length of the part `α` of a solution, for the metric. -/
theorem abs_metricLaplacian_alphaPath_sub_le {K r : ℝ} (hB : HasCoefficientBound he v b K)
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) :
    |metricLaplacian he (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y -
      (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
        r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath he u v z t y‖ ^ 2)| ≤
      (20 * K + 8 * K ^ 2) * ‖alphaPath he u v z t y‖ * (‖(z t).2 y‖ +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have hK := hB.nonneg
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz.smooth
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz.smooth
  have hN := norm_imQ (hn y)
  have hb0 := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaPath he u v z) t y
  have hm : ‖alphaPath he u v z t y‖ ≤ ‖(z t).2 y‖ := abs_le_of_sq_le_sq' (by
    linarith [norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y,
      sq_nonneg ‖betaPath he u v z t y‖]) (norm_nonneg _) |>.2
  have h6 := norm_covariantLaplacian_alphaPath_le (he := he) hdir hn hv hv1 hB hz
  rw [metricLaplacian_norm_sq (a := fun t => (z t).1) hdir hn ha hα]
  set E := covariantLaplacian he u (fun t => (z t).1) (alphaPath he u v z) t y +
    ∑ j, frameDivergence he j y •
      covariantPath he u (fun t => (z t).1) (some j) (alphaPath he u v z) t y
  set S := ∑ i, unitDeriv he i (fun y => imQ (v y)) y *
    covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y * imQ (direction he u y)
  set α := alphaPath he u v z t y
  set β := betaPath he u v z
  set c := r / 2 * (‖(z t).2 y‖ ^ 2 - 1)
  have h7 (α E S : ℍ[ℝ]) (c : ℝ) : ⟪α, E⟫ = ⟪α, E + S - c • α⟫ - ⟪α, S⟫ + c * ‖α‖ ^ 2 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h8 (i : Option (Fin 3)) : |⟪α, unitDeriv he i (fun y => imQ (v y)) y *
      covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y * imQ (direction he u y)⟫| ≤
      K ^ 2 * ‖α‖ ^ 2 / 2 + K * ‖α‖ * gradientNorm he u (fun t => (z t).1) β t y := by
    have h9 : covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y =
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y +
          covariantPath he u (fun t => (z t).1) i β t y := by
      have h10 : (fun t => (z t).2) = fun t y => alphaPath he u v z t y + β t y :=
        funext fun t => funext fun y => (alphaPath_add_betaPath t y).symm
      rw [h10, covariantPath_add i hα hβ]
    have h10 : 2 * ⟪α, unitDeriv he i (fun y => imQ (v y)) y *
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y *
          imQ (direction he u y)⟫ = _ :=
      two_mul_inner_mul_mul (imQ_mul_alphaPart (φ := (z t).2 y) (hv1 y) (hn y))
      (imQ_mul_covariantPath_alphaPath (he := he) (u := u) hdir hn hv hz.smooth i t
        (.of_forall hv1))
      (unitDeriv_mul_of_mul_self (he := he) hV
        (fun y => imQ_mul_self_of_dotProduct_self (hv1 y)) i y)
    have h11 := abs_real_inner_le_norm α (unitDeriv he i (fun y => imQ (v y)) y *
      unitDeriv he i (fun y => imQ (v y)) y * α)
    have h12 := abs_real_inner_le_norm α (unitDeriv he i (fun y => imQ (v y)) y *
      covariantPath he u (fun t => (z t).1) i β t y * imQ (direction he u y))
    rw [norm_mul, norm_mul] at h11
    rw [norm_mul, norm_mul, hN, mul_one] at h12
    have h13 := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1) (f := β) i t y
    have h14 := hB.unitDeriv_le i y
    rw [h9, mul_add, add_mul, inner_add_right]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h12.trans ?_))
    · have h15 : ‖α‖ * (‖unitDeriv he i (fun y => imQ (v y)) y‖ *
          ‖unitDeriv he i (fun y => imQ (v y)) y‖ * ‖α‖) ≤ ‖α‖ * (K * K * ‖α‖) := by gcongr
      have h16 := abs_mul (2 : ℝ) ⟪α, unitDeriv he i (fun y => imQ (v y)) y *
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y *
          imQ (direction he u y)⟫
      rw [h10, abs_two] at h16
      linarith
    · calc _ ≤ ‖α‖ * (K * gradientNorm he u (fun t => (z t).1) β t y) := by gcongr
        _ = _ := by ring
  have h9 : |⟪α, S⟫| ≤ 4 * (K ^ 2 * ‖α‖ ^ 2 / 2 +
      K * ‖α‖ * gradientNorm he u (fun t => (z t).1) β t y) := by
    rw [inner_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => h8 i).trans_eq (by simp [mul_add]))
  have h10 := (abs_real_inner_le_norm α (E + S - c • α)).trans
    (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))
  have h11 : 2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
      2 * ⟪α, E⟫ - (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
        r * (‖(z t).2 y‖ ^ 2 - 1) * ‖α‖ ^ 2) = 2 * (⟪α, E + S - c • α⟫ - ⟪α, S⟫) := by
    rw [h7 α E S c]
    ring
  rw [h11, abs_mul, abs_two]
  have h12 := abs_sub ⟪α, E + S - c • α⟫ ⟪α, S⟫
  have h13 : 4 * K ^ 2 * ‖α‖ ^ 2 ≤ 4 * K ^ 2 * (‖α‖ * ‖(z t).2 y‖) := by
    rw [sq ‖α‖]
    gcongr
  have h14 : 0 ≤ (8 * K) * (‖α‖ * ‖(z t).2 y‖) := by positivity
  have h15 : 0 ≤ (12 * K + 8 * K ^ 2) *
    (‖α‖ * gradientNorm he u (fun t => (z t).1) β t y) := by positivity
  linarith

include hdir hn hv in
/-- The Laplacian for the metric of the square of the length of the part `β` differs little from the
sum of the second derivatives. -/
theorem abs_metricLaplacian_betaPath_sub_le {K : ℝ} (hB : HasCoefficientBound he v b K)
    {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) :
    |metricLaplacian he (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y -
      pathLaplacian e (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y| ≤
      6 * K * (‖betaPath he u v z t y‖ *
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  set β := betaPath he u v z
  set B := gradientNorm he u (fun t => (z t).1) β t y
  rw [metricLaplacian, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (K * (2 * (‖β t y‖ * B))) fun j _ => ?_).trans_eq (by simp; ring))
  have h8 := congrFun (congrFun (pathDeriv_inner (a := fun t => (z t).1) hdir hn (some j)
    hβ hβ) t) y
  simp only [real_inner_self_eq_norm_sq] at h8
  have h9 : frameDeriv e j (fun y => ‖β t y‖ ^ 2) y =
      2 * ⟪β t y, covariantPath he u (fun t => (z t).1) (some j) β t y⟫ := by
    refine h8.trans ?_
    rw [real_inner_comm (β t y), two_mul]
  rw [h9, abs_mul, abs_mul, abs_two]
  have h10 := (abs_real_inner_le_norm (β t y)
    (covariantPath he u (fun t => (z t).1) (some j) β t y)).trans
      (mul_le_mul_of_nonneg_left (norm_covariantPath_le (some j) t y) (norm_nonneg _))
  exact mul_le_mul (hB.frameDivergence_le j y) (mul_le_mul_of_nonneg_left h10 zero_le_two)
    (by positivity) hB.nonneg

section Family

variable [CompactSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ}

/-- **The Laplacians of the squares of the lengths of the parts of a solution**, for the metric. -/
theorem exists_abs_metricLaplacian_sub_le_family (hE : IsFrameFamily e)
    (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
    (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    (hb : IsSmoothFunctionFamily b) : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ r z t y,
    IsPathAt (he w) (u w) (v w) (b w) r z t y →
      |metricLaplacian (he w) (fun t y => ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2) t y -
        (2 * gradientNorm (he w) (u w) (fun t => (z t).1)
            (alphaPath (he w) (u w) (v w) z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2)| ≤
        K * ‖alphaPath (he w) (u w) (v w) z t y‖ * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) ∧
      |metricLaplacian (he w) (fun t y => ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2) t y -
        (2 * gradientNorm (he w) (u w) (fun t => (z t).1)
            (betaPath (he w) (u w) (v w) z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2)| ≤
        K * ‖betaPath (he w) (u w) (v w) z t y‖ * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y +
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) := by
  obtain ⟨K, h₁⟩ := exists_hasCoefficientBound (he := he) hE hM hv hb
  obtain ⟨K₂, hK₂, h₂⟩ := exists_abs_pathLaplacian_sub_le_family (he := he) hE hdir hn hM hv hv1 hb
  refine ⟨20 * |K| + 8 * |K| ^ 2 + K₂, by positivity, fun w hw r z t y hz => ?_⟩
  have hB := h₁ w hw
  have h3 := abs_metricLaplacian_alphaPath_sub_le (he := he w) (hdir w) (hn w) (hv.contMDiff w)
    (hv1 w) hB hz
  have h4 := abs_metricLaplacian_betaPath_sub_le (he := he w) (hdir w) (hn w) (hv.contMDiff w) hB
    hz.smooth t y
  have h5 := (h₂ w hw r z t y hz).2
  rw [abs_of_nonneg hB.nonneg]
  have hK := hB.nonneg
  set m := ‖alphaPath (he w) (u w) (v w) z t y‖
  set s := ‖betaPath (he w) (u w) (v w) z t y‖
  have hA := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := alphaPath (he w) (u w) (v w) z) t y
  have hb0 := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := betaPath (he w) (u w) (v w) z) t y
  set A := gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y
  set B := gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y
  have hm : 0 ≤ m := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  refine ⟨h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hK₂) hm) (by positivity)), ?_⟩
  have h6 := (abs_sub_le _ _ _).trans (add_le_add h4 h5)
  refine h6.trans ?_
  have h7 : 0 ≤ (20 * K + 8 * K ^ 2) * (s * (‖(z t).2 y‖ + A)) := by positivity
  have h8 : 0 ≤ (14 * K + 8 * K ^ 2) * (s * B) := by positivity
  linarith

end Family

include hdir hn hv hv1 in
/-- **The Laplacians of the squares of the lengths of the parts of a solution**, for the metric. -/
theorem exists_abs_metricLaplacian_sub_le [CompactSpace Y]
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ K, 0 ≤ K ∧ ∀ r z t y, IsPathAt he u v b r z t y →
      |metricLaplacian he (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath he u v z t y‖ ^ 2)| ≤
        K * ‖alphaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) ∧
      |metricLaplacian he (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath he u v z t y‖ ^ 2)| ≤
        K * ‖betaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
  obtain ⟨K, hK, h⟩ := exists_abs_metricLaplacian_sub_le_family (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb)
  exact ⟨K, hK, h 0 rfl⟩

end SeibergWitten.LargeField
