/-
The Laplacian of the length of a path of one-forms.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.LargeField.Metric
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The Laplacian of the length of a path of one-forms

The formula of Bochner for one-forms on a three-manifold, proved with Clifford elements: the twice
iterated Dirac operator on them is the Laplacian up to a term of order zero, and on one-forms it is
given by the exterior derivative and the codifferential.

## Main result

* `SeibergWitten.LargeField.exists_sum_mul_le_smoothNorm_mul`: the Laplacian of the length.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The length of a path of Clifford elements, smoothed at its zeros. -/
def smoothNorm {Y : Type*} (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℝ := √(1 + ‖f t y‖ ^ 2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p q : Y → ℍ[ℝ]} {w : Y → Fin 3 → ℝ}

/-- The rule of Leibniz for Clifford elements. -/
theorem unitDeriv_mul (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (i : Option (Fin 3)) (y : Y) : unitDeriv he i (fun y => p y * q y) y =
      unitDeriv he i p y * q y + p y * unitDeriv he i q y := by
  cases i with
  | none => simp [unitDeriv]
  | some i =>
    have h1 := frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (hp.mdifferentiableAt (x := y) (by simp)) (hq.mdifferentiableAt (x := y) (by simp))
    simp only [ContinuousLinearMap.mul_apply'] at h1
    rw [unitDeriv, unitDeriv, unitDeriv, h1]
    noncomm_ring

/-- The connection on Clifford elements is metric. -/
theorem frameDeriv_inner_eq (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (i : Fin 3) (y : Y) :
    frameDeriv e i (fun y => ⟪p y, q y⟫) y =
      ⟪unitDeriv he (some i) p y, q y⟫ + ⟪p y, unitDeriv he (some i) q y⟫ := by
  have h1 := frameDeriv_fun_bilin e i (innerSL ℝ)
    (hp.mdifferentiableAt (x := y) (by simp)) (hq.mdifferentiableAt (x := y) (by simp))
  have h2 := leftForm_re (he := he) (some i) y
  refine h1.trans ?_
  change ⟪frameDeriv e i p y, q y⟫ + ⟪p y, frameDeriv e i q y⟫ = _
  rw [unitDeriv, unitDeriv, inner_add_left, inner_add_right]
  have h3 : ⟪leftForm he (some i) y * p y - p y * leftForm he (some i) y, q y⟫ +
      ⟪p y, leftForm he (some i) y * q y - q y * leftForm he (some i) y⟫ = 0 := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, star_sub, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, h2]
    ring
  linarith

/-- The curvature of the connection on Clifford elements. -/
theorem unitDeriv_sub_comm (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (k : Fin 3) (y : Y) :
    unitDeriv he (some (k + 1)) (unitDeriv he (some (k + 2)) q) y =
      unitDeriv he (some (k + 2)) (unitDeriv he (some (k + 1)) q) y +
        ∑ m, structureFunction he (k + 1) (k + 2) m y • unitDeriv he (some m) q y +
        ⁅leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k, q y⁆ := by
  have hL (j : Fin 3) := contMDiff_leftForm (he := he) (some j)
  have hm {p q : Y → ℍ[ℝ]} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
      (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (i : Fin 3) :
      frameDeriv e i (fun y => p y * q y) y =
        p y * frameDeriv e i q y + frameDeriv e i p y * q y := by
    rw [add_comm]
    exact frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (hp.mdifferentiableAt (x := y) (by simp)) (hq.mdifferentiableAt (x := y) (by simp))
  have hs {p q : Y → ℍ[ℝ]} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
      (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  have hd (i j : Fin 3) : unitDeriv he (some i) (unitDeriv he (some j) q) y =
      frameDeriv e i (frameDeriv e j q) y + (leftForm he (some j) y * frameDeriv e i q y +
        frameDeriv e i (leftForm he (some j)) y * q y - (q y * frameDeriv e i
          (leftForm he (some j)) y + frameDeriv e i q y * leftForm he (some j) y)) +
      (leftForm he (some i) y * unitDeriv he (some j) q y -
        unitDeriv he (some j) q y * leftForm he (some i) y) := by
    have h1 := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hq
    have h2 := congrFun (congrFun (pathDeriv_add (e := e) (isSmoothFunctionFamily_const (P := ℝ) h1)
      ((isSmoothFunctionFamily_const (hs (hL j) hq)).sub
        (isSmoothFunctionFamily_const (hs hq (hL j)))) (some i)) 0) y
    have h3 := congrFun (congrFun (pathDeriv_sub (e := e)
      (isSmoothFunctionFamily_const (P := ℝ) (hs (hL j) hq))
        (isSmoothFunctionFamily_const (hs hq (hL j))) (some i)) 0) y
    have h4 : frameDeriv e i (unitDeriv he (some j) q) y = _ := h2.trans (congrArg _ h3)
    rw [unitDeriv, h4]
    simp only [pathDeriv, ContinuousLinearMap.mul_apply', hm (hL j) hq, hm hq (hL j)]
  have hS (i j : Fin 3) : frameDeriv e i (leftForm he (some j)) y =
      (1 / 2 : ℝ) • frameDeriv e i (spinCoeff he j) y :=
    frameDeriv_clm_apply e i ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((contMDiff_spinCoeff (he := he) j).mdifferentiableAt (x := y) (by simp))
  have h1 := sub_eq_iff_eq_add.1 (frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hq y)
  rw [hd, hd, h1, hS, hS, leftCurvature]
  simp only [unitDeriv, leftForm, Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_sub,
    sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, mul_assoc]
  module

/-- The products of units with imaginary quaternions. -/
theorem sum_units_mul_imQ (d : Fin 3 → Fin 3 → ℝ) :
    ∑ k : Fin 3, imQ (Pi.single k 1) * imQ (d k) = -((∑ k, d k k : ℝ) : ℍ[ℝ]) +
      ∑ k : Fin 3, (d (k + 1) (k + 2) - d (k + 2) (k + 1)) • imQ (Pi.single k 1) := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK, e11, e12, e21, e22] <;> ring

/-- **The Dirac operator on one-forms** is given by the codifferential and the exterior
derivative. -/
theorem sum_units_mul_unitDeriv_imQ (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (y : Y) :
    ∑ k : Fin 3, imQ (Pi.single k 1) * unitDeriv he (some k) (fun y => imQ (w y)) y =
      (FrameHodge.codifferential he (fun i y => w y i) y : ℍ[ℝ]) +
        imQ fun k => frameCurl he (fun i y => w y i) k y := by
  have h1 (k : Fin 3) : unitDeriv he (some k) (fun y => imQ (w y)) y =
      imQ (fun j => frameDeriv e k (fun y => w y j) y) +
        ∑ j : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y * (w y j : ℍ[ℝ]) := by
    have h2 : frameDeriv e k (fun y => imQ (w y)) y =
        imQ (fun j => frameDeriv e k (fun y => w y j) y) := by
      refine (frameDeriv_clm_apply e k imQCLM (hw.mdifferentiableAt (x := y) (by simp))).trans
        (congrArg imQ (funext fun j => ?_))
      exact (frameDeriv_clm_apply e k
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
        (hw.mdifferentiableAt (x := y) (by simp))).symm
    rw [unitDeriv, h2, ← sum_smul_units (w y)]
    simp only [unitDeriv, frameDeriv_fun_const, zero_add, Quaternion.mul_coe_eq_smul, smul_sub,
      Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  have h2 := sum_units_mul_unitDeriv (he := he) y fun j => (w y j : ℍ[ℝ])
  have h3 := sum_units_mul_imQ fun k j => frameDeriv e k (fun y => w y j) y
  simp only [mul_add, Finset.sum_add_distrib] at h2
  rw [← sum_smul_units fun k => frameCurl he (fun i y => w y i) k y]
  simp only [h1, mul_add, Finset.sum_add_distrib, h3, eq_sub_of_add_eq h2,
    FrameHodge.codifferential, frameCurl]
  have h4 (c : Fin 3 → ℝ) : ∑ m, c m • (w y m : ℍ[ℝ]) = ((∑ m, c m * w y m : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [Fin.sum_univ_three]
  simp only [h4, Quaternion.mul_coe_eq_smul, sub_smul, Finset.sum_sub_distrib, Quaternion.coe_neg,
    Quaternion.coe_add]
  module

/-- The derivative of a finite sum of Clifford elements. -/
theorem unitDeriv_sum {ι : Type*} (s : Finset ι) {q : ι → Y → ℍ[ℝ]}
    (hq : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (q j)) (i : Option (Fin 3)) (y : Y) :
    unitDeriv he i (fun y => ∑ j ∈ s, q j y) y = ∑ j ∈ s, unitDeriv he i (q j) y := by
  cases i with
  | none => simp [unitDeriv]
  | some i =>
    have h1 : frameDeriv e i (fun y => ∑ j ∈ s, q j y) y = ∑ j ∈ s, frameDeriv e i (q j) y :=
      frameDeriv_finsetSum e i s fun j _ => (hq j).mdifferentiableAt (by simp)
    simp only [unitDeriv, h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]

/-- **The square of the Dirac operator on Clifford elements.** -/
theorem sum_units_mul_unitDeriv_sum (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (y : Y) :
    ∑ k : Fin 3, imQ (Pi.single k 1) * unitDeriv he (some k)
        (fun y => ∑ j : Fin 3, imQ (Pi.single j 1) * unitDeriv he (some j) q y) y =
      -∑ j, (unitDeriv he (some j) (unitDeriv he (some j) q) y +
        frameDivergence he j y • unitDeriv he (some j) q y) +
      ∑ k : Fin 3, imQ (Pi.single k 1) * ⁅leftCurvature (fun i j m => structureFunction he i j m y)
        (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k, q y⁆ := by
  have hd (j : Fin 3) := contMDiff_unitDeriv (he := he) (some j) hq
  have hε (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : Y => imQ (Pi.single j 1) :=
    contMDiff_const
  have hm (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y => imQ (Pi.single j 1) * unitDeriv he (some j) q y :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hε j) (hd j)
  have h1 (k : Fin 3) : unitDeriv he (some k)
      (fun y => ∑ j : Fin 3, imQ (Pi.single j 1) * unitDeriv he (some j) q y) y =
      ∑ j : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y *
        unitDeriv he (some j) q y +
      ∑ j : Fin 3, imQ (Pi.single j 1) * unitDeriv he (some k) (unitDeriv he (some j) q) y := by
    rw [unitDeriv_sum _ hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => unitDeriv_mul (hε j) (hd j) _ y
  have h2 := sum_units_mul_unitDeriv (he := he) y fun j => unitDeriv he (some j) q y
  have h3 := sum_units_mul_add_trace fun i j => unitDeriv he (some i) (unitDeriv he (some j) q) y
  simp only [unitDeriv_sub_comm hq, add_assoc, add_sub_cancel_left] at h3
  simp only [mul_add, Finset.sum_add_distrib] at h2 h3
  simp only [h1, mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum] at h2 h3 ⊢
  linear_combination (norm := module) h2 + h3

/-- The derivative of the sum of a real function and a Clifford element. -/
theorem unitDeriv_coe_add {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (i : Fin 3) (y : Y) :
    unitDeriv he (some i) (fun y => (g y : ℍ[ℝ]) + q y) y =
      ((frameDeriv e i g y : ℝ) : ℍ[ℝ]) + unitDeriv he (some i) q y := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (g y : ℍ[ℝ]) :=
    (algebraMapCLM ℝ ℍ[ℝ]).contMDiff.comp hg
  have h2 := frameDeriv_fun_add e i (h1.mdifferentiableAt (x := y) (by simp))
    (hq.mdifferentiableAt (x := y) (by simp))
  have h3 : frameDeriv e i (fun y => (g y : ℍ[ℝ])) y = ((frameDeriv e i g y : ℝ) : ℍ[ℝ]) :=
    frameDeriv_clm_apply e i (algebraMapCLM ℝ ℍ[ℝ]) (hg.mdifferentiableAt (x := y) (by simp))
  rw [unitDeriv, unitDeriv, h2, h3, mul_add, add_mul, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul]
  abel

/-- The scalar product of imaginary quaternions. -/
theorem inner_imQ (a b : Fin 3 → ℝ) : ⟪imQ a, imQ b⟫ = ∑ k, a k * b k := by
  simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three]

/-- The codifferential of a smooth form is smooth. -/
theorem contMDiff_codifferential (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (FrameHodge.codifferential he fun i y => w y i) := by
  have h (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => w y i := contMDiff_pi_space.1 hw i
  exact (ContMDiff.sum fun i _ => (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i) (h i)).add
      ((contMDiff_frameDivergence he i).mul (h i))).neg

/-- **The Laplacian of a one-form** in the direction of the form, by the codifferential and the
exterior derivative. -/
theorem inner_sum_unitDeriv_unitDeriv (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (y : Y) :
    ⟪imQ (w y), ∑ j, (unitDeriv he (some j) (unitDeriv he (some j) fun y => imQ (w y)) y +
        frameDivergence he j y • unitDeriv he (some j) (fun y => imQ (w y)) y)⟫ =
      ⟪imQ (w y), ∑ k : Fin 3, imQ (Pi.single k 1) *
        ⁅leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k, imQ (w y)⁆⟫ -
      ∑ k, w y k * (frameDeriv e k (FrameHodge.codifferential he fun i y => w y i) y +
        frameCurl he (fun i => frameCurl he (fun i y => w y i) i) k y) := by
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (w y) := imQCLM.contMDiff.comp hw
  have hc := FrameHodge.contMDiff_frameCurl_pi he hw
  have h1 := sum_units_mul_unitDeriv_sum (he := he) hq y
  simp only [sum_units_mul_unitDeriv_imQ hw] at h1
  have hδ := contMDiff_codifferential (he := he) hw
  have h2 (k : Fin 3) := unitDeriv_coe_add (he := he) hδ
    (q := fun y => imQ fun k => frameCurl he (fun i y => w y i) k y) (imQCLM.contMDiff.comp hc) k y
  have h3 := sum_units_mul_unitDeriv_imQ (he := he) hc y
  have h4 := sum_smul_units fun k =>
    frameDeriv e k (FrameHodge.codifferential he fun i y => w y i) y
  simp only [h2, mul_add, Finset.sum_add_distrib, h3, Quaternion.mul_coe_eq_smul, h4] at h1
  rw [← Finset.sum_add_distrib, ← sub_eq_iff_eq_add, ← neg_inj, neg_neg] at h1
  rw [← h1]
  have h5 (a : Fin 3 → ℝ) (c : ℝ) : ⟪imQ a, (c : ℍ[ℝ])⟫ = 0 := by
    simp [Quaternion.inner_def, imQ_re]
  simp only [inner_neg_right, inner_sub_right, inner_add_right, inner_imQ, mul_add, h5,
    Finset.sum_add_distrib]
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
variable (e) in
/-- The derivative of the square of the length in the direction of the time. -/
theorem pathDeriv_none_norm_sq {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) :
    (pathDeriv e none fun t y => ‖f t y‖ ^ 2) = fun t y => 2 * ⟪f t y, pathDeriv e none f t y⟫ := by
  simp only [← real_inner_self_eq_norm_sq]
  refine (pathDeriv_bilin (e := e) (innerSL ℝ) hf hf none).trans
    (funext fun t => funext fun y => ?_)
  change ⟪pathDeriv e none f t y, f t y⟫ + ⟪f t y, pathDeriv e none f t y⟫ = _
  rw [real_inner_comm (f t y), two_mul]

/-- The derivative of the square of the length along the frame. -/
theorem pathDeriv_some_norm_sq {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (j : Fin 3) :
    (pathDeriv e (some j) fun t y => ‖f t y‖ ^ 2) =
      fun t y => 2 * ⟪f t y, unitDeriv he (some j) (f t) y⟫ := funext fun t => funext fun y => by
  have h := frameDeriv_inner_eq (he := he) (hf.contMDiff t) (hf.contMDiff t) j y
  simp only [real_inner_self_eq_norm_sq] at h
  refine h.trans ?_
  rw [real_inner_comm (f t y), two_mul]

/-- **The Laplacian of the square of the length** of a path of Clifford elements. -/
theorem metricLaplacian_norm_sq_clifford {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (t : ℝ)
    (y : Y) : metricLaplacian he (fun t y => ‖f t y‖ ^ 2) t y =
      2 * (‖pathDeriv e none f t y‖ ^ 2 + ∑ j, ‖unitDeriv he (some j) (f t) y‖ ^ 2) +
        2 * ⟪f t y, pathDeriv e none (pathDeriv e none f) t y +
          ∑ j, (unitDeriv he (some j) (unitDeriv he (some j) (f t)) y +
            frameDivergence he j y • unitDeriv he (some j) (f t) y)⟫ := by
  have h0 : pathDeriv e none (pathDeriv e none fun t y => ‖f t y‖ ^ 2) t y =
      2 * ‖pathDeriv e none f t y‖ ^ 2 +
        2 * ⟪f t y, pathDeriv e none (pathDeriv e none f) t y⟫ := by
    have hf' := hf.pathDeriv he none
    have h3 := congrFun (congrFun (pathDeriv_bilin (e := e) (innerSL ℝ) hf hf' none) t) y
    have h4 : IsSmoothFunctionFamily fun t y => ⟪f t y, pathDeriv e none f t y⟫ :=
      isSmoothFunctionFamily_bilin (innerSL ℝ) hf hf'
    rw [pathDeriv_none_norm_sq e hf, pathDeriv_const_mul 2 h4]
    refine (congrArg (2 * ·) h3).trans ?_
    change 2 * (⟪pathDeriv e none f t y, pathDeriv e none f t y⟫ +
      ⟪f t y, pathDeriv e none (pathDeriv e none f) t y⟫) = _
    rw [real_inner_self_eq_norm_sq, mul_add]
  have hs := hf.contMDiff t
  have h1 (j : Fin 3) : frameDeriv e j (fun y => ‖f t y‖ ^ 2) =
      fun y => 2 * ⟪f t y, unitDeriv he (some j) (f t) y⟫ :=
    congrFun (pathDeriv_some_norm_sq (he := he) hf j) t
  have h2 (j : Fin 3) : pathDeriv e (some j) (pathDeriv e (some j) fun t y => ‖f t y‖ ^ 2) t y =
      2 * ‖unitDeriv he (some j) (f t) y‖ ^ 2 +
        2 * ⟪f t y, unitDeriv he (some j) (unitDeriv he (some j) (f t)) y⟫ := by
    have hd := contMDiff_unitDeriv (he := he) (some j) hs
    have h3 := frameDeriv_clm_apply e j ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((contMDiff_bilin (innerSL ℝ) hs hd).mdifferentiableAt (x := y) (by simp))
    refine (congrArg (frameDeriv e j · y) (h1 j)).trans (h3.trans ?_)
    change 2 * frameDeriv e j (fun y => ⟪f t y, unitDeriv he (some j) (f t) y⟫) y = _
    rw [frameDeriv_inner_eq (he := he) hs hd, real_inner_self_eq_norm_sq, mul_add]
  rw [metricLaplacian, pathLaplacian, Fintype.sum_option, h0]
  simp only [h1, h2, inner_add_right, inner_sum, real_inner_smul_right, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have h4 : ∑ j, frameDivergence he j y * (2 * ⟪f t y, unitDeriv he (some j) (f t) y⟫) =
      2 * ∑ j, frameDivergence he j y * ⟪f t y, unitDeriv he (some j) (f t) y⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [h4]
  ring

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
theorem smoothNorm_sq (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    smoothNorm f t y ^ 2 = 1 + ‖f t y‖ ^ 2 := Real.sq_sqrt (by positivity)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
theorem smoothNorm_pos (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : 0 < smoothNorm f t y :=
  Real.sqrt_pos.2 (by positivity)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_smoothNorm {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily (smoothNorm f) := fun p =>
  (Real.contDiffAt_sqrt (by positivity)).contMDiffAt.comp p
    ((contMDiff_const.add (isSmoothFunctionFamily_norm_sq hf)) p)

/-- **The Laplacian of the length** of a path of Clifford elements. -/
theorem inner_le_smoothNorm_mul {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    ⟪f t y, pathDeriv e none (pathDeriv e none f) t y +
      ∑ j, (unitDeriv he (some j) (unitDeriv he (some j) (f t)) y +
        frameDivergence he j y • unitDeriv he (some j) (f t) y)⟫ ≤
      smoothNorm f t y * metricLaplacian he (smoothNorm f) t y := by
  have hN := isSmoothFunctionFamily_smoothNorm hf
  have hf2 := isSmoothFunctionFamily_norm_sq hf
  have hφ : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 := by fun_prop
  have hφ1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have hφ2 : deriv (fun x : ℝ => 2 * x) = fun _ => 2 := by
    funext x
    simp
  have h1 := metricLaplacian_comp he hφ hN t y
  have h2 (i : Option (Fin 3)) := congrFun (congrFun (pathDeriv_comp (e := e) hφ hN i) t) y
  simp only [hφ1, hφ2, smoothNorm_sq] at h1 h2
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (1 : ℝ) := contMDiff_const
  have h3 (i : Option (Fin 3)) : pathDeriv e i (fun t y => 1 + ‖f t y‖ ^ 2) t y =
      pathDeriv e i (fun t y => ‖f t y‖ ^ 2) t y := by
    rw [pathDeriv_add hc hf2, pathDeriv_const]
    exact zero_add _
  have h4 {D : ℍ[ℝ]} {d : ℝ} (h : 2 * ⟪f t y, D⟫ = 2 * smoothNorm f t y * d) : d ^ 2 ≤ ‖D‖ ^ 2 := by
    have h5 := abs_real_inner_le_norm (f t y) D
    have h6 := smoothNorm_sq f t y
    have h7 := smoothNorm_pos f t y
    have h8 : ⟪f t y, D⟫ ^ 2 ≤ ‖f t y‖ ^ 2 * ‖D‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    have h9 : ⟪f t y, D⟫ = smoothNorm f t y * d := by linarith
    rw [h9, mul_pow] at h8
    have h10 : ‖f t y‖ ^ 2 * ‖D‖ ^ 2 ≤ smoothNorm f t y ^ 2 * ‖D‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans_eq h6.symm)
          (sq_nonneg _)
    exact le_of_mul_le_mul_left (h8.trans h10) (pow_pos h7 2)
  have h5 : ∑ i, pathDeriv e i (smoothNorm f) t y ^ 2 ≤
      ‖pathDeriv e none f t y‖ ^ 2 + ∑ j, ‖unitDeriv he (some j) (f t) y‖ ^ 2 := by
    rw [Fintype.sum_option]
    refine add_le_add (h4 ?_) (Finset.sum_le_sum fun j _ => h4 ?_)
    · rw [← h2, h3, pathDeriv_none_norm_sq e hf]
    · rw [← h2, h3, pathDeriv_some_norm_sq (he := he) hf]
  rw [metricLaplacian_add he hc hf2, metricLaplacian_const, zero_add,
    metricLaplacian_norm_sq_clifford hf] at h1
  linarith

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a combination of functions. -/
theorem frameDeriv_add_mul {c d : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ d) (r : ℝ) (i : Fin 3) (y : Y) :
    frameDeriv e i (fun y => c y + r * d y) y = frameDeriv e i c y + r * frameDeriv e i d y := by
  have hd' := hd.mdifferentiableAt (x := y) (by simp)
  have h1 : frameDeriv e i (fun y => r * d y) y = r * frameDeriv e i d y :=
    frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ ℝ) hd'
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => r * d y) y :=
    (mdifferentiableAt_const (c := r)).mul hd'
  rw [frameDeriv_fun_add e i (hc.mdifferentiableAt (by simp)) h2, h1]

/-- The exterior derivative of a combination of one-forms. -/
theorem frameCurl_add_mul {c d : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (r : ℝ) (k : Fin 3) (y : Y) :
    frameCurl he (fun i y => c y i + r * d y i) k y =
      frameCurl he (fun i y => c y i) k y + r * frameCurl he (fun i y => d y i) k y := by
  simp only [frameCurl, frameDeriv_add_mul (contMDiff_pi_space.1 hc _) (contMDiff_pi_space.1 hd _),
    mul_add, Finset.sum_add_distrib, mul_left_comm _ r, ← Finset.mul_sum]
  ring

/-- The codifferential of a combination of one-forms. -/
theorem codifferential_add_mul {c d : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (r : ℝ) (y : Y) :
    FrameHodge.codifferential he (fun i y => c y i + r * d y i) y =
      FrameHodge.codifferential he (fun i y => c y i) y +
        r * FrameHodge.codifferential he (fun i y => d y i) y := by
  simp only [FrameHodge.codifferential, frameDeriv_add_mul (contMDiff_pi_space.1 hc _)
    (contMDiff_pi_space.1 hd _), mul_add, Finset.sum_add_distrib, mul_left_comm _ r,
    ← Finset.mul_sum]
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
variable (e) in
/-- The derivative of a path of one-forms in the direction of the time. -/
theorem pathDeriv_none_imQ {g : ℝ → Y → Fin 3 → ℝ} (hg : IsSmoothFunctionFamily g) (t : ℝ) (y : Y) :
    pathDeriv e none (fun t y => imQ (g t y)) t y = imQ fun k => deriv (fun s => g s y k) t := by
  have h := (hg.differentiableAt y t).hasDerivAt
  refine ((imQCLM.hasFDerivAt.comp_hasDerivAt t h).deriv).trans (congrArg imQ (funext fun k => ?_))
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
    k).hasFDerivAt.comp_hasDerivAt t h).deriv.symm

/-- **The Laplacian of the length of a path of one-forms** that solves an equation of first
order. -/
theorem sum_mul_le_smoothNorm_mul {K : ℝ} (h : ∀ k y, ‖leftCurvature
      (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) k‖ ≤ K) {w U : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) (hU : IsSmoothFunctionFamily U)
    (heq : ∀ t y k, deriv (fun s => w s y k) t = U t y k - frameCurl he (fun i y => w t y i) k y)
    (t : ℝ) (y : Y) :
    ∑ k, w t y k * (deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y) ≤
      smoothNorm (fun t y => imQ (w t y)) t y *
        metricLaplacian he (smoothNorm fun t y => imQ (w t y)) t y + 6 * K * ‖imQ (w t y)‖ ^ 2 := by
  have hf : IsSmoothFunctionFamily fun t y => imQ (w t y) := hw.clm_comp imQCLM
  have hws := hw.contMDiff t
  have h1 := inner_le_smoothNorm_mul (he := he) hf t y
  rw [inner_add_right, inner_sum_unitDeriv_unitDeriv hws] at h1
  have hi {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (k : Fin 3) :
      IsSmoothFunctionFamily fun t y => w t y k :=
    hw.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have h2 : pathDeriv e none (pathDeriv e none fun t y => imQ (w t y)) t y =
      imQ fun k => deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y +
        frameCurl he (fun i => frameCurl he (fun i y => w t y i) i) k y := by
    have hw' : IsSmoothFunctionFamily fun t y k => deriv (fun s => w s y k) t :=
      contMDiff_pi_space.2 fun k => (hi hw k).deriv
    have h5 : (pathDeriv e none fun t y => imQ (w t y)) =
        fun t y => imQ fun k => deriv (fun s => w s y k) t :=
      funext fun t => funext fun y => pathDeriv_none_imQ e hw t y
    rw [h5, pathDeriv_none_imQ e hw']
    refine congrArg imQ (funext fun k => ?_)
    have h6 := FrameHodge.contMDiff_frameCurl_pi he hws
    have h7 : DifferentiableAt ℝ (fun s => frameCurl he (fun i y => w s y i) k y) t := by
      have h8 : (fun s => frameCurl he (fun i y => w s y i) k y) =
          fun s => U s y k - deriv (fun r => w r y k) s := funext fun s => by rw [heq]; ring
      rw [h8]
      exact ((hi hU k).differentiableAt y t).sub ((hi hw k).deriv.differentiableAt y t)
    simp only [heq]
    rw [deriv_fun_sub ((hi hU k).differentiableAt y t) h7, deriv_frameCurl hw]
    simp only [heq, sub_eq_add_neg, ← neg_one_mul (frameCurl he _ _ _)]
    rw [frameCurl_add_mul (hU.contMDiff t) h6]
    ring
  have h4 : ‖∑ k : Fin 3, imQ (Pi.single k 1) *
      ⁅leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) k, imQ (w t y)⁆‖ ≤
      3 * (2 * K * ‖imQ (w t y)‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * K * ‖imQ (w t y)‖)
      fun k _ => ?_).trans_eq (by simp))
    have h5 := mul_le_mul_of_nonneg_right (h k y) (norm_nonneg (imQ (w t y)))
    rw [norm_mul, norm_imQ (by simp), one_mul, Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖imQ (w t y)‖]
    linarith
  have h5 := (abs_le.1 (abs_real_inner_le_norm (imQ (w t y)) (∑ k : Fin 3, imQ (Pi.single k 1) *
    ⁅leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k, imQ (w t y)⁆))).1
  have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (imQ (w t y)))
  rw [h2, inner_imQ] at h1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 ⊢
  linarith

/-- The Laplacian of the length of a path of one-forms on a closed manifold. -/
theorem exists_sum_mul_le_smoothNorm_mul [CompactSpace Y] : ∃ C, 0 ≤ C ∧
    ∀ w U : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily w → IsSmoothFunctionFamily U →
    (∀ t y k, deriv (fun s => w s y k) t = U t y k - frameCurl he (fun i y => w t y i) k y) →
    ∀ t y, ∑ k, w t y k * (deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y) ≤
      smoothNorm (fun t y => imQ (w t y)) t y *
        metricLaplacian he (smoothNorm fun t y => imQ (w t y)) t y + C * ‖imQ (w t y)‖ ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_continuous
    fun k => (contMDiff_leftCurvature (he := he) k).continuous
  exact ⟨6 * K, by positivity, fun w U hw hU heq => sum_mul_le_smoothNorm_mul h hw hU heq⟩

end SeibergWitten.LargeField
