import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The invariant geometry on the base of Seifert blocks

The base of Seifert blocks is the plane without `0` and `1`, with the cusps at `∞`, `0` and `1`.
Near the `i`-th cusp the connection form is `α i / β i` times the angular form and the density of
the metric is that of a cone of angle `2π / β i`; a cut-off joins them to the form `0` and to the
flat metric.  With these values both extend smoothly over the solid tori.

## Main results

* `Manifold3.SeifertBlocks.connectionForm`, `Manifold3.SeifertBlocks.baseDensity`: the form and
  the density, smooth away from `0` and `1`.
* `Manifold3.SeifertBlocks.connectionForm_cusp`, `Manifold3.SeifertBlocks.baseDensity_mul_cusp`:
  their values near a cusp in a logarithmic coordinate.
* `Manifold3.SeifertBlocks.chartMetric`, `Manifold3.SeifertBlocks.coreMetric`: the metric with
  fibres of length `2π ε` in the coordinates of the chart and of a solid torus.
* `Manifold3.SeifertBlocks.exists_cuspTransition`: the change of coordinates at a cusp takes the
  one to the other.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The point with the coordinate `ξ` at the `i`-th of the cusps `∞`, `0`, `1`. -/
def cusp : Fin 3 → ℂ → ℂ :=
  ![fun ξ => 4 / ξ, fun ξ => ξ / 4, fun ξ => 1 + ξ / 4]

/-- The centre of the `i`-th cusp; the cusp `∞` is seen from `0`. -/
def puncture : Fin 3 → ℂ :=
  ![0, 0, 1]

/-- The exponent of `z - puncture i` in the coordinate of the `i`-th cusp. -/
def cuspSign : Fin 3 → ℝ :=
  ![-1, 1, 1]

/-- The absolute value of the coordinate of the `i`-th cusp. -/
def cuspRadius (i : Fin 3) (z : ℂ) : ℝ :=
  ![4 / ‖z‖, 4 * ‖z‖, 4 * ‖z - 1‖] i

/-- The cut-off of the `i`-th cusp: `1` up to the radius `1/2`, `0` from the radius `3/4` on. -/
def cuspWeight (i : Fin 3) (z : ℂ) : ℝ :=
  Real.smoothTransition (3 - 4 * cuspRadius i z)

/-- The horizontal part of the connection form. -/
def connectionForm (α β : Fin 3 → ℤ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑ i, (cuspWeight i z * ((α i : ℝ) / β i) * cuspSign i) •
    Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (z - puncture i)⁻¹)

/-- The density of the cone metric at the `i`-th cusp. -/
def cuspDensity (β : Fin 3 → ℤ) (i : Fin 3) (z : ℂ) : ℝ :=
  Real.exp (Real.log (cuspRadius i z) / β i) / ((β i : ℝ) * ‖z - puncture i‖)

/-- The density of the metric of the base. -/
def baseDensity (β : Fin 3 → ℤ) (z : ℂ) : ℝ :=
  (∑ i, cuspWeight i z * cuspDensity β i z) + (1 - ∑ i, cuspWeight i z)

variable {α β : Fin 3 → ℤ} {i j : Fin 3} {z : ℂ}

/-- A point other than `0` and `1` is no centre of a cusp. -/
theorem sub_puncture_ne_zero (h0 : z ≠ 0) (h1 : z ≠ 1) (i : Fin 3) : z - puncture i ≠ 0 := by
  fin_cases i <;> simpa [puncture, sub_eq_zero]

/-- The cusp coordinate of a point other than `0` and `1` does not vanish. -/
theorem cuspRadius_pos (h0 : z ≠ 0) (h1 : z ≠ 1) (i : Fin 3) : 0 < cuspRadius i z := by
  have := sub_ne_zero.2 h1
  fin_cases i <;> simp [cuspRadius] <;> positivity

/-- The cusps are disjoint. -/
theorem one_le_cuspRadius (h0 : z ≠ 0) (hi : cuspRadius i z < 1) (hij : j ≠ i) :
    1 ≤ cuspRadius j z := by
  have h := norm_pos_iff.2 h0
  have t1 : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
  have t2 : (1 : ℝ) ≤ ‖z - 1‖ + ‖z‖ := by
    simpa [norm_sub_rev, add_comm] using norm_add_le (1 - z) z
  fin_cases i <;> fin_cases j <;> simp [cuspRadius] at hi hij ⊢
  all_goals first
    | linarith
    | (rw [le_div_iff₀ h]; linarith)
    | (rw [div_lt_one h] at hi; linarith)

/-- The cut-off vanishes from the radius `3/4` on. -/
theorem cuspWeight_eq_zero (h : 3 / 4 ≤ cuspRadius i z) : cuspWeight i z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is `1` up to the radius `1/2`. -/
theorem cuspWeight_eq_one (h : cuspRadius i z ≤ 1 / 2) : cuspWeight i z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Inside a cusp only its cut-off is left. -/
theorem cuspWeight_eq_zero_of_ne (h0 : z ≠ 0) (hi : cuspRadius i z < 1) (hij : j ≠ i) :
    cuspWeight j z = 0 :=
  cuspWeight_eq_zero (by linarith [one_le_cuspRadius h0 hi hij])

/-- Near a cusp the connection form is `α i / β i` times the angular form. -/
theorem connectionForm_cusp (h0 : z ≠ 0) (h1 : z ≠ 1) (hr : cuspRadius i z ≤ 1 / 2) (η : ℂ) :
    connectionForm α β z ((z - puncture i) * cuspSign i * η) = (α i : ℝ) / β i * η.im := by
  rw [connectionForm, sum_apply, Finset.sum_eq_single i
    (fun j _ hj => by simp [cuspWeight_eq_zero_of_ne h0 (by linarith) hj]) (by simp),
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (sub_puncture_ne_zero h0 h1 i), one_mul,
    cuspWeight_eq_one hr, smul_eq_mul, Complex.imCLM_apply, Complex.im_ofReal_mul]
  fin_cases i <;> simp [cuspSign]

/-- Near a cusp the metric is the cone metric. -/
theorem baseDensity_mul_cusp (h0 : z ≠ 0) (h1 : z ≠ 1) {ρ : ℝ} (hρ : cuspRadius i z = Real.exp ρ)
    (hr : Real.exp ρ ≤ 1 / 2) (η : ℂ) :
    baseDensity β z * ‖(z - puncture i) * cuspSign i * η‖ = Real.exp (ρ / β i) / β i * ‖η‖ := by
  have hw : ∀ f : Fin 3 → ℝ, (∑ j, cuspWeight j z * f j) = f i := fun f => by
    rw [Finset.sum_eq_single i
      (fun j _ hj => by simp [cuspWeight_eq_zero_of_ne h0 (hρ ▸ (by linarith : Real.exp ρ < 1)) hj])
      (by simp), cuspWeight_eq_one (hρ.le.trans hr), one_mul]
  have hs : ‖((cuspSign i : ℝ) : ℂ)‖ = 1 := by fin_cases i <;> simp [cuspSign]
  have hn : ‖z - puncture i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_puncture_ne_zero h0 h1 i)
  have h1' := hw fun _ => 1
  simp only [mul_one] at h1'
  rw [baseDensity, hw, h1', sub_self, add_zero, cuspDensity, hρ, Real.log_exp, norm_mul, norm_mul,
    hs, mul_one]
  field_simp

/-- The cusp coordinates are smooth away from `0` and `1` in absolute value. -/
theorem contDiffAt_cuspRadius (h0 : z ≠ 0) (h1 : z ≠ 1) (i : Fin 3) :
    ContDiffAt ℝ ∞ (cuspRadius i) z := by
  have h : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z := contDiffAt_id.norm ℝ h0
  have h' : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y - 1‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h1)
  fin_cases i
  · exact contDiffAt_const.div h (norm_ne_zero_iff.2 h0)
  · exact contDiffAt_const.mul h
  · exact contDiffAt_const.mul h'

/-- The cut-offs are smooth away from `0` and `1`. -/
theorem contDiffAt_cuspWeight (h0 : z ≠ 0) (h1 : z ≠ 1) (i : Fin 3) :
    ContDiffAt ℝ ∞ (cuspWeight i) z := by
  refine Real.smoothTransition.contDiff.contDiffAt.comp z (contDiffAt_const.sub
    (contDiffAt_const.mul ?_))
  exact contDiffAt_cuspRadius h0 h1 i

/-- The density is smooth away from `0` and `1`. -/
theorem contDiffAt_baseDensity (hβ : ∀ i, β i ≠ 0) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (baseDensity β) z := by
  have hd : ∀ i, ContDiffAt ℝ ∞ (cuspDensity β i) z := fun i =>
    ((((contDiffAt_cuspRadius h0 h1 i).log (cuspRadius_pos h0 h1 i).ne').div_const _).exp).div
      (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ
        (sub_puncture_ne_zero h0 h1 i)))
      (mul_ne_zero (Int.cast_ne_zero.2 (hβ i)) (norm_ne_zero_iff.2 (sub_puncture_ne_zero h0 h1 i)))
  exact (ContDiffAt.sum fun i _ => (contDiffAt_cuspWeight h0 h1 i).mul (hd i)).add
    (contDiffAt_const.sub (ContDiffAt.sum fun i _ => contDiffAt_cuspWeight h0 h1 i))

/-- The connection form is smooth away from `0` and `1`. -/
theorem contDiffAt_connectionForm (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (connectionForm α β) z :=
  ContDiffAt.sum fun i _ =>
    (((contDiffAt_cuspWeight h0 h1 i).mul contDiffAt_const).mul contDiffAt_const).smul
      (contDiffAt_const.clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp z
        ((contDiffAt_id.sub contDiffAt_const).inv (sub_puncture_ne_zero h0 h1 i))))

/-- The density is positive. -/
theorem baseDensity_pos (hβ : ∀ i, 0 < β i) (h0 : z ≠ 0) (h1 : z ≠ 1) : 0 < baseDensity β z := by
  have hd : ∀ i, 0 < cuspDensity β i z := fun i =>
    div_pos (Real.exp_pos _) (mul_pos (Int.cast_pos.2 (hβ i))
      (norm_pos_iff.2 (sub_puncture_ne_zero h0 h1 i)))
  by_cases h : ∃ i, cuspRadius i z < 1
  · obtain ⟨i, hi⟩ := h
    have hw : ∀ f : Fin 3 → ℝ, (∑ j, cuspWeight j z * f j) = cuspWeight i z * f i := fun f =>
      Finset.sum_eq_single i (fun j _ hj => by simp [cuspWeight_eq_zero_of_ne h0 hi hj]) (by simp)
    have h1' := hw fun _ => 1
    simp only [mul_one] at h1'
    rw [baseDensity, hw, h1']
    rcases (Real.smoothTransition.nonneg (3 - 4 * cuspRadius i z)).eq_or_lt with h | h
    · rw [cuspWeight, ← h]
      norm_num
    · have := mul_pos h (hd i)
      have := Real.smoothTransition.le_one (3 - 4 * cuspRadius i z)
      rw [cuspWeight]
      linarith
  · simp only [not_exists, not_lt] at h
    simp [baseDensity, fun i => cuspWeight_eq_zero (z := z) (i := i) (by linarith [h i])]

/-- The connection form in the coordinates of the chart. -/
def chartForm (α β : Fin 3 → ℤ) (z : ℂ) : ℝ × ℂ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℂ + (connectionForm α β z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The connection form in the coordinates of the `i`-th solid torus. -/
def coreForm (β : Fin 3 → ℤ) (i : Fin 3) : ℝ × ℂ →L[ℝ] ℝ :=
  (-(β i : ℝ)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ

/-- The horizontal part of a vector in the coordinates of the `i`-th solid torus. -/
def coreHorizontal (β b : Fin 3 → ℤ) (i : Fin 3) (w : ℂ) : ℝ × ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.snd ℝ ℝ ℂ +
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (((b i : ℝ) / β i : ℝ) * Complex.I * w)

/-- The curvature of the connection form for the metric of the base. -/
def baseCurvature (α β : Fin 3 → ℤ) (z : ℂ) : ℝ :=
  (fderiv ℝ (connectionForm α β) z 1 Complex.I - fderiv ℝ (connectionForm α β) z Complex.I 1) /
    baseDensity β z ^ 2

/-- The curvature is smooth away from `0` and `1`. -/
theorem contDiffAt_baseCurvature (hβ : ∀ i, 0 < β i) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (baseCurvature α β) z := by
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (connectionForm α β)) z :=
    (contDiffAt_connectionForm h0 h1).fderiv_right le_rfl
  exact (((hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).div
      ((contDiffAt_baseDensity (fun i => (hβ i).ne') h0 h1).pow 2)
      (pow_pos (baseDensity_pos hβ h0 h1) 2).ne'

/-- The inner product of the plane as a real bilinear form. -/
def planeInner : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  innerSL ℝ

/-- The values of the inner product of the plane. -/
@[simp] theorem planeInner_apply (z w : ℂ) : planeInner z w = inner ℝ z w :=
  rfl

/-- The metric with fibres of length `2π ε` in the coordinates of the chart. -/
def chartMetric (α β : Fin 3 → ℤ) (ε : ℝ) (z : ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ :=
  ε ^ 2 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (chartForm α β z) (chartForm α β z) +
    baseDensity β z ^ 2 •
      planeInner.bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℂ) (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The metric with fibres of length `2π ε` in the coordinates of the `i`-th solid torus. -/
def coreMetric (β b : Fin 3 → ℤ) (i : Fin 3) (ε : ℝ) (w : ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ :=
  ε ^ 2 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coreForm β i) (coreForm β i) +
    planeInner.bilinearComp (coreHorizontal β b i w) (coreHorizontal β b i w)

/-- The cusp coordinate of a point given by it. -/
theorem cuspRadius_cusp {ξ : ℂ} (i : Fin 3) : cuspRadius i (cusp i ξ) = ‖ξ‖ := by
  fin_cases i <;> simp [cuspRadius, cusp] <;> field_simp

/-- A point with a small cusp coordinate is neither `0` nor `1`. -/
theorem cusp_ne {ξ : ℂ} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ < 1) (i : Fin 3) :
    cusp i ξ ≠ 0 ∧ cusp i ξ ≠ 1 := by
  have h4 : ξ ≠ 4 := fun h => by norm_num [h] at h1
  have h4' : ξ ≠ -4 := fun h => by norm_num [h] at h1
  fin_cases i <;> simp [cusp, h0, div_eq_one_iff_eq, h4, h4.symm]
  intro h
  exact h4' (by linear_combination 4 * h)

/-- The derivative of the point in its cusp coordinate. -/
theorem hasDerivAt_cusp {ξ : ℂ} (h0 : ξ ≠ 0) (i : Fin 3) :
    HasDerivAt (cusp i) ((cusp i ξ - puncture i) * cuspSign i / ξ) ξ := by
  fin_cases i
  · refine ((hasDerivAt_inv h0).const_mul (4 : ℂ)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp [cusp, puncture, cuspSign]
      field_simp
    · exact Eventually.of_forall fun y => by simp [cusp, div_eq_mul_inv]
  · refine ((hasDerivAt_id ξ).div_const 4).congr_deriv ?_
    simp [cusp, puncture, cuspSign]
    field_simp
  · refine (((hasDerivAt_id ξ).div_const 4).const_add 1).congr_deriv ?_
    simp [cusp, puncture, cuspSign]
    field_simp

/-- **The change of coordinates at a cusp.** Near a point `(t, w)` of a solid torus with
`0 < |w| < 1/2` the gluing is a smooth map, which pulls the connection form and the metric of the
chart back to those of the torus. -/
theorem exists_cuspTransition {a b : Fin 3 → ℤ} (hdet : ∀ i, α i * b i - β i * a i = 1)
    (hβ : ∀ i, 0 < β i) (i : Fin 3) {t : ℝ} {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ < 1 / 2) :
    ∃ (κ : ℝ × ℂ → ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℂ),
      (∀ᶠ q : ℝ × ℂ in 𝓝 (t, w), ∃ u θ : ℝ,
        u < 0 ∧ q.2 = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∧
          κ q = ((α i : ℝ) * θ + (a i : ℝ) * q.1, cusp i (Complex.exp
            ((((β i : ℝ) * u : ℝ) : ℂ) -
              (((β i : ℝ) * θ + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I)))) ∧
      HasFDerivAt κ D (t, w) ∧ (κ (t, w)).2 ≠ 0 ∧ (κ (t, w)).2 ≠ 1 ∧
      (chartForm α β (κ (t, w)).2).comp D = coreForm β i ∧
      ∀ ε, (chartMetric α β ε (κ (t, w)).2).bilinearComp D D = coreMetric β b i ε w := by
  set ζ₀ := Complex.log w
  let L : ℂ → ℂ := fun y => ζ₀ + Complex.log (y / w)
  let κ : ℝ × ℂ → ℝ × ℂ := fun q => ((α i : ℝ) * (L q.2).im + (a i : ℝ) * q.1,
    cusp i (Complex.exp ((((β i : ℝ) * (L q.2).re : ℝ) : ℂ) -
      (((β i : ℝ) * (L q.2).im + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I)))
  set ξ := Complex.exp ((((β i : ℝ) * ζ₀.re : ℝ) : ℂ) -
      (((β i : ℝ) * ζ₀.im + (b i : ℝ) * t : ℝ) : ℂ) * Complex.I) with hξ
  have hLw : L w = ζ₀ := by simp [L, hw]
  have hκ : κ (t, w) = ((α i : ℝ) * ζ₀.im + (a i : ℝ) * t, cusp i ξ) := by
    simp only [κ, hLw, ξ]
  have hβ1 : (1 : ℝ) ≤ β i := by exact_mod_cast hβ i
  have hρ : ‖ξ‖ = Real.exp ((β i : ℝ) * ζ₀.re) := by
    rw [hξ, Complex.norm_exp]
    simp
  have hn : Real.exp ζ₀.re = ‖w‖ := by
    rw [← Complex.norm_exp, Complex.exp_log hw]
  have hu : ζ₀.re < 0 := Real.exp_lt_one_iff.1 (by linarith [hn])
  have hr : Real.exp ((β i : ℝ) * ζ₀.re) ≤ 1 / 2 :=
    (Real.exp_le_exp.2 (by nlinarith)).trans (hn.le.trans hw'.le)
  obtain ⟨hz0, hz1⟩ := cusp_ne (Complex.exp_ne_zero _) (show ‖ξ‖ < 1 by linarith) i
  have hcr : cuspRadius i (cusp i ξ) = Real.exp ((β i : ℝ) * ζ₀.re) := by
    rw [cuspRadius_cusp, hρ]
  have hL : HasFDerivAt L (ContinuousLinearMap.mul ℝ ℂ w⁻¹) w := by
    have h0 : HasDerivAt (fun y => Complex.log (y / w)) w⁻¹ w := by
      simpa [hw] using ((hasDerivAt_id w).div_const w).clog (by simp [hw])
    have h : HasDerivAt L w⁻¹ w := h0.const_add ζ₀
    exact (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  have hsnd := hL.comp (t, w) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, w) : ℝ × ℂ)))
  have hre := Complex.reCLM.hasFDerivAt.comp (t, w) hsnd
  have him := Complex.imCLM.hasFDerivAt.comp (t, w) hsnd
  have hfst := hasFDerivAt_fst (p := ((t, w) : ℝ × ℂ)) (𝕜 := ℝ)
  have hA := ((him.const_mul (α i : ℝ)).add (hfst.const_mul (a i : ℝ)))
  have hB := (Complex.ofRealCLM.hasFDerivAt.comp (t, w) (hre.const_mul (β i : ℝ))).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp (t, w)
      ((him.const_mul (β i : ℝ)).add (hfst.const_mul (b i : ℝ)))).mul_const Complex.I)
  have hC : HasFDerivAt (cusp i) _ ξ :=
    (hasDerivAt_cusp (Complex.exp_ne_zero _) i).hasFDerivAt.restrictScalars ℝ
  have hexp : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp ((((β i : ℝ) * (L q.2).re : ℝ) : ℂ) -
      (((β i : ℝ) * (L q.2).im + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I)) _ (t, w) := hB.cexp
  have hpt : (fun q : ℝ × ℂ => Complex.exp ((((β i : ℝ) * (L q.2).re : ℝ) : ℂ) -
      (((β i : ℝ) * (L q.2).im + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I)) (t, w) = ξ := by
    simp only [hLw, hξ]
  have hC' := hC
  rw [← hpt] at hC'
  have hDraw : HasFDerivAt κ _ (t, w) := hA.prodMk (hC'.comp (t, w) hexp)
  set z := cusp i ξ with hz
  set c := (z - puncture i) * cuspSign i with hc
  have hne : (β i : ℝ) ≠ 0 := by positivity
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast hdet i
  obtain ⟨D, hD, hD1, hD2⟩ : ∃ D : ℝ × ℂ →L[ℝ] ℝ × ℂ, HasFDerivAt κ D (t, w) ∧
      (∀ q, (D q).1 = (α i : ℝ) * (w⁻¹ * q.2).im + (a i : ℝ) * q.1) ∧
      ∀ q, (D q).2 = c * ((((β i : ℝ) * (w⁻¹ * q.2).re : ℝ) : ℂ) -
        (((β i : ℝ) * (w⁻¹ * q.2).im + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I) := by
    refine ⟨_, hDraw, fun q => ?_, fun q => ?_⟩
    · simp
    · simp [hLw, hc, hz, hξ]
      field_simp
  refine ⟨κ, D, ?_, hD, ?_, ?_, ?_, fun ε => ?_⟩
  · have hc : ContinuousAt (fun q : ℝ × ℂ => (L q.2).re) (t, w) :=
      hre.continuousAt
    have hne : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, w), q.2 ≠ 0 :=
      continuousAt_snd.eventually_ne hw
    filter_upwards [hne, hc.eventually_lt_const (show (L w).re < 0 by rw [hLw]; exact hu)]
      with q hq hq'
    refine ⟨_, (L q.2).im, hq', ?_, rfl⟩
    rw [Complex.re_add_im, Complex.exp_add, Complex.exp_log hw,
      Complex.exp_log (div_ne_zero hq hw), mul_div_cancel₀ _ hw]
  · rw [hκ]; exact hz0
  · rw [hκ]; exact hz1
  all_goals
    have hκ2 : (κ (t, w)).2 = z := by rw [hκ]
    rw [hκ2]
    have hf : ∀ q, chartForm α β z (D q) = coreForm β i q := fun q => by
      simp only [chartForm, coreForm, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul,
        hD1, hD2, hc]
      rw [connectionForm_cusp hz0 hz1 (hcr.le.trans hr)]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, Complex.ofReal_re, zero_sub, add_zero]
      field_simp
      linear_combination -q.1 * hd
  · exact ContinuousLinearMap.ext hf
  · refine ContinuousLinearMap.ext fun q => ContinuousLinearMap.ext fun q' => ?_
    have hin : ∀ c x y : ℂ, inner ℝ (c * x) (c * y) = ‖c‖ ^ 2 * (inner ℝ x y : ℝ) :=
      fun c x y => by
        simp only [Complex.inner, map_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
    have hlc : baseDensity β z * ‖c‖ = ‖w‖ / β i := by
      have h := baseDensity_mul_cusp (β := β) hz0 hz1 hcr hr 1
      rwa [mul_one, norm_one, mul_one, mul_div_cancel_left₀ _ hne, hn, ← hc] at h
    have hη : ∀ q : ℝ × ℂ, coreHorizontal β b i w q =
        w * ((w⁻¹ * q.2) + (((b i : ℝ) / β i * q.1 : ℝ) : ℂ) * Complex.I) := fun q => by
      simp [coreHorizontal]
      field_simp
    simp only [chartMetric, coreMetric, ContinuousLinearMap.bilinearComp_apply, add_apply,
      smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, planeInner_apply,
      ContinuousLinearMap.coe_snd', hf, hη, hD2, hin]
    rw [← mul_assoc (baseDensity β z ^ 2), ← mul_pow, hlc]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    field_simp
    ring

end Manifold3.SeifertBlocks
