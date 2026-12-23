/-
A chart of the flat brane about a tangency to the field.
-/
import Canon.Lemmas.SkeinCount.Tangency.Disc
import Canon.Lemmas.SkeinCount.FlatChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chart of a tangency

On `N (|z₁|² + (Im z₃)⁴) < 1`, with `k = (1 - N (|z₁|² + (Im z₃)⁴))^(-1/2)`, the map is
`(k² z₁, k³ (z₂ + 2 N s Im z₁ (Re z₃)² i z₃), k z₃)`.  It is a chart of the flat brane identifying
this set with the model, and carries the disc of parameter `s` near `1` to the tangency of
parameter `s`.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Tangency

/-- The size which the chart sends to infinity. -/
def tube (x : Fin 3 → ℂ) : ℝ :=
  scaleN * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 2).im ^ 4)

/-- The domain of the chart. -/
def region : Set (Fin 3 → ℂ) :=
  {x | tube x < 1}

/-- The weighted scaling. -/
def stretchBy (k : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(k ^ 2) • x 0, (k ^ 3) • x 1, k • x 2]

/-- The shear absorbing the factor of the disc. -/
def shear (s : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![x 0, x 1 + (2 * scaleN * s * (x 0).im * (x 2).re ^ 2) • (Complex.I * x 2), x 2]

/-- The inverse shear. -/
def unshear (s : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  shear (-s) x

/-- The chart. -/
def chart (s : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  stretchBy (Real.sqrt (1 - tube x))⁻¹ (shear s x)

/-- The scale of the inverse. -/
def shrink (y : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (2 / (1 + Real.sqrt (1 + 4 * tube y)))

/-- The inverse of the chart. -/
def chartInv (s : ℝ) (y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  unshear s (stretchBy (shrink y) y)

@[simp] theorem ofReal_pow_re (r : ℝ) (n : ℕ) : ((r : ℂ) ^ n).re = r ^ n := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

@[simp] theorem ofReal_pow_im (r : ℝ) (n : ℕ) : ((r : ℂ) ^ n).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

theorem tube_nonneg (x : Fin 3 → ℂ) : 0 ≤ tube x :=
  mul_nonneg (by norm_num [scaleN]) (by positivity)

theorem tube_stretchBy (k : ℝ) (x : Fin 3 → ℂ) : tube (stretchBy k x) = k ^ 4 * tube x := by
  simp [tube, stretchBy]
  ring

theorem tube_shear (s : ℝ) (x : Fin 3 → ℂ) : tube (shear s x) = tube x := by
  simp [tube, shear]

theorem shear_shear (s t : ℝ) (x : Fin 3 → ℂ) : shear s (shear t x) = shear (s + t) x := by
  funext k
  fin_cases k <;> simp [shear, Complex.real_smul]
  ring

theorem shear_zero (x : Fin 3 → ℂ) : shear 0 x = x := by
  funext k
  fin_cases k <;> simp [shear]

theorem stretchBy_stretchBy (a b : ℝ) (x : Fin 3 → ℂ) :
    stretchBy a (stretchBy b x) = stretchBy (a * b) x := by
  funext k
  fin_cases k <;> simp [stretchBy, mul_pow, mul_assoc]

theorem stretchBy_one (x : Fin 3 → ℂ) : stretchBy 1 x = x := by
  funext k
  fin_cases k <;> simp [stretchBy]

theorem tube_zero : tube 0 = 0 := by
  simp [tube]

theorem shrink_aux (y : Fin 3 → ℂ) :
    0 < shrink y ∧ 1 - shrink y ^ 4 * tube y = shrink y ^ 2 := by
  have h : 0 ≤ 1 + 4 * tube y := by linarith [tube_nonneg y]
  set S := Real.sqrt (1 + 4 * tube y) with hS
  have hS2 : S ^ 2 = 1 + 4 * tube y := Real.sq_sqrt h
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hu : 0 < 2 / (1 + S) := by positivity
  refine ⟨Real.sqrt_pos.2 hu, ?_⟩
  have h2 : shrink y ^ 2 = 2 / (1 + S) := Real.sq_sqrt hu.le
  rw [show shrink y ^ 4 = (shrink y ^ 2) ^ 2 by ring, h2]
  field_simp
  linarith

theorem chartInv_mem (s : ℝ) (y : Fin 3 → ℂ) : chartInv s y ∈ region := by
  show tube (chartInv s y) < 1
  obtain ⟨h1, h2⟩ := shrink_aux y
  rw [chartInv, unshear, tube_shear, tube_stretchBy]
  nlinarith [sq_pos_of_pos h1]

theorem chart_chartInv (s : ℝ) (y : Fin 3 → ℂ) : chart s (chartInv s y) = y := by
  obtain ⟨h1, h2⟩ := shrink_aux y
  rw [chart, chartInv, unshear, tube_shear, shear_shear, add_neg_cancel, shear_zero,
    tube_stretchBy, h2, Real.sqrt_sq h1.le, stretchBy_stretchBy, inv_mul_cancel₀ h1.ne',
    stretchBy_one]

theorem shrink_chart (s : ℝ) {x : Fin 3 → ℂ} (hx : x ∈ region) :
    shrink (chart s x) = Real.sqrt (1 - tube x) := by
  have h : 0 < 1 - tube x := sub_pos.2 hx
  have h0 := tube_nonneg x
  have hk : (Real.sqrt (1 - tube x))⁻¹ ^ 4 = ((1 - tube x) ^ 2)⁻¹ := by
    rw [inv_pow, show Real.sqrt (1 - tube x) ^ 4 = (Real.sqrt (1 - tube x) ^ 2) ^ 2 by ring,
      Real.sq_sqrt h.le]
  have hs : 1 + 4 * (((1 - tube x) ^ 2)⁻¹ * tube x) = ((1 + tube x) / (1 - tube x)) ^ 2 := by
    field_simp
    ring
  rw [shrink, chart, tube_stretchBy, tube_shear, hk, hs, Real.sqrt_sq (by positivity)]
  congr 1
  field_simp
  ring

theorem chartInv_chart (s : ℝ) {x : Fin 3 → ℂ} (hx : x ∈ region) : chartInv s (chart s x) = x := by
  have h : 0 < 1 - tube x := sub_pos.2 hx
  rw [chartInv, shrink_chart s hx, chart, stretchBy_stretchBy,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', stretchBy_one, unshear, shear_shear, neg_add_cancel,
    shear_zero]

theorem contDiff_tube : ContDiff ℝ ∞ tube :=
  contDiff_const.mul ((((Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 3))).pow 2).add
    ((Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 3))).pow 2)).add
      ((Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ (2 : Fin 3))).pow 4))

theorem isOpen_region : IsOpen region :=
  isOpen_lt contDiff_tube.continuous continuous_const

theorem contDiff_shear : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℂ) => shear q.1 q.2 := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℂ) => q.2 k := fun k =>
    (contDiff_apply ℝ ℂ k).comp contDiff_snd
  have h1 := (hc 1).add (((((contDiff_const (c := 2 * scaleN)).mul contDiff_fst).mul
    (Complex.imCLM.contDiff.comp (hc 0))).mul ((Complex.reCLM.contDiff.comp (hc 2)).pow 2)).smul
      ((contDiff_const (c := Complex.I)).mul (hc 2)))
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact hc 0
  · exact h1
  · exact hc 2

theorem contDiff_stretchBy : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℂ) => stretchBy q.1 q.2 := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℂ) => q.2 k := fun k =>
    (contDiff_apply ℝ ℂ k).comp contDiff_snd
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact (contDiff_fst.pow 2).smul (hc 0)
  · exact (contDiff_fst.pow 3).smul (hc 1)
  · exact contDiff_fst.smul (hc 2)

/-- The chart is smooth in the parameter and the point together. -/
theorem contDiffAt_chart_joint {s : ℝ} {x : Fin 3 → ℂ} (hx : x ∈ region) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => chart q.1 q.2) (s, x) := by
  have h : 0 < 1 - tube x := sub_pos.2 hx
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => (Real.sqrt (1 - tube q.2))⁻¹) (s, x) :=
    ((contDiffAt_const.sub (contDiff_tube.contDiffAt.comp (s, x) contDiffAt_snd)).sqrt h.ne').inv
      (Real.sqrt_pos.2 h).ne'
  exact contDiff_stretchBy.contDiffAt.comp (s, x) (hk.prodMk contDiff_shear.contDiffAt)

theorem contDiffAt_chart (s : ℝ) {x : Fin 3 → ℂ} (hx : x ∈ region) :
    ContDiffAt ℝ ∞ (chart s) x := by
  have h := (contDiffAt_chart_joint hx).comp x
    ((contDiffAt_const (c := s)).prodMk (contDiffAt_id (n := ∞) (x := x)))
  exact h

theorem contDiffAt_chartInv (s : ℝ) (y : Fin 3 → ℂ) : ContDiffAt ℝ ∞ (chartInv s) y := by
  have h : 0 < 1 + 4 * tube y := by linarith [tube_nonneg y]
  have hr : ContDiffAt ℝ ∞ shrink y :=
    (contDiffAt_const.div (contDiffAt_const.add
      (((contDiffAt_const.add (contDiffAt_const.mul contDiff_tube.contDiffAt)).sqrt h.ne')))
      (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne').sqrt
        (div_pos two_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))).ne'
  exact contDiff_shear.contDiffAt.comp y ((contDiffAt_const (c := -s)).prodMk
    (contDiff_stretchBy.contDiffAt.comp y (hr.prodMk contDiffAt_id)))

/-- At the origin the chart has the identity as derivative. -/
theorem hasFDerivAt_chart_zero (s : ℝ) :
    HasFDerivAt (chart s) (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) 0 := by
  have hk : HasFDerivAt (fun x : Fin 3 → ℂ => (Real.sqrt (1 - tube x))⁻¹)
      (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := by
    have hp : ∀ (L : (Fin 3 → ℂ) →L[ℝ] ℝ) (n : ℕ), 2 ≤ n →
        HasFDerivAt (fun x => L x ^ n) (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := fun L n hn =>
      ((L.hasFDerivAt (x := (0 : Fin 3 → ℂ))).pow n).congr_fderiv
        (by simp [zero_pow (by omega : n - 1 ≠ 0)])
    have ht : HasFDerivAt tube (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 :=
      ((((hp (Complex.reCLM.comp (ContinuousLinearMap.proj 0)) 2 le_rfl).add
        (hp (Complex.imCLM.comp (ContinuousLinearMap.proj 0)) 2 le_rfl)).add
          (hp (Complex.imCLM.comp (ContinuousLinearMap.proj 2)) 4 (by norm_num))).const_mul
            scaleN).congr_fderiv (by simp)
    have hd : DifferentiableAt ℝ (fun r : ℝ => (Real.sqrt (1 - r))⁻¹) 0 :=
      (((differentiableAt_const _).sub differentiableAt_id).sqrt (by norm_num)).inv (by norm_num)
    exact ((tube_zero.symm ▸ hd).hasDerivAt.comp_hasFDerivAt 0 ht).congr_fderiv (by simp)
  have hx : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 3 → ℂ => x k)
      (ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℝ] ℂ) 0 :=
    fun k => hasFDerivAt_apply k 0
  have hc : HasFDerivAt (fun x : Fin 3 → ℂ => shear s x 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℂ) →L[ℝ] ℂ) 0 := by
    have hcoef : DifferentiableAt ℝ
        (fun x : Fin 3 → ℂ => 2 * scaleN * s * (x 0).im * (x 2).re ^ 2) 0 := by fun_prop
    refine ((hx 1).add (hcoef.hasFDerivAt.smul ((hx 2).const_mul Complex.I))).congr_fderiv ?_
    simp
  refine hasFDerivAt_pi'.2 fun k => ?_
  fin_cases k
  · exact ((hk.pow 2).smul (hx 0)).congr_fderiv (by ext1 v; simp [tube_zero])
  · exact ((hk.pow 3).smul hc).congr_fderiv (by ext1 v; simp [tube_zero, shear])
  · exact (hk.smul (hx 2)).congr_fderiv (by ext1 v; simp [tube_zero])

theorem chart_im_two (s : ℝ) (x : Fin 3 → ℂ) :
    (chart s x 2).im = (Real.sqrt (1 - tube x))⁻¹ * (x 2).im := by
  simp only [chart]
  generalize (Real.sqrt (1 - tube x))⁻¹ = k
  simp [stretchBy, shear]

theorem chart_im_zero (s : ℝ) (x : Fin 3 → ℂ) :
    (chart s x 0).im = (Real.sqrt (1 - tube x))⁻¹ ^ 2 * (x 0).im := by
  simp only [chart]
  generalize (Real.sqrt (1 - tube x))⁻¹ = k
  simp [stretchBy, shear]

theorem chart_im_one (s : ℝ) {x : Fin 3 → ℂ} (h : (x 0).im = 0) :
    (chart s x 1).im = (Real.sqrt (1 - tube x))⁻¹ ^ 3 * (x 1).im := by
  simp only [chart]
  generalize (Real.sqrt (1 - tube x))⁻¹ = k
  simp [stretchBy, shear, h]

/-- The chart opens the region to the whole space. -/
theorem isOpening (s : ℝ) : Flat.IsOpening region (chart s) (chartInv s) := by
  have hs {x : Fin 3 → ℂ} (hx : x ∈ region) : Real.sqrt (1 - tube x) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 hx)).ne'
  have hc {x : Fin 3 → ℂ} (hx : x ∈ region) :
      (chart s x 0).im = 0 ∧ (chart s x 1).im = 0 ↔ (x 0).im = 0 ∧ (x 1).im = 0 := by
    rw [show (chart s x 0).im = 0 ↔ (x 0).im = 0 by simp [chart_im_zero, hs hx]]
    exact and_congr_right fun h => by simp [chart_im_one s h, hs hx]
  refine ⟨isOpen_region, tube_zero.trans_lt one_pos, fun x hx => contDiffAt_chart s hx,
    contDiff_iff_contDiffAt.2 (contDiffAt_chartInv s), chartInv_mem s,
    fun x hx => chartInv_chart s hx, chart_chartInv s, hasFDerivAt_chart_zero s, fun x hx => ?_,
    fun x hx => hc hx, fun m hm =>
      ⟨(Real.sqrt (1 - tube (Flat.real m)))⁻¹, inv_ne_zero (hs hm), fun t => ?_⟩⟩
  · have h (y : Fin 3 → ℂ) :
        (∀ k, (y k).im = 0) ↔ ((y 0).im = 0 ∧ (y 1).im = 0) ∧ (y 2).im = 0 := by
      simp [Fin.forall_fin_succ, and_assoc]
    rw [h, h, hc hx]
    simp [chart_im_two, hs hx]
  · have hz : tube (Flat.real (m + t • Flat.field)) = tube (Flat.real m) := by
      simp [tube, Flat.real_apply, Flat.field]
    rw [chart, chart, hz]
    generalize (Real.sqrt (1 - tube (Flat.real m)))⁻¹ = k
    funext i
    fin_cases i <;>
      simp [stretchBy, shear, Flat.real_apply, Flat.field, Complex.real_smul]
    ring

/-- The chart is an adapted chart of the flat brane. -/
theorem isAdaptedChart (s τ : ℝ) : Flat.brane.IsAdaptedChart τ region (chart s) :=
  (isOpening s).isAdaptedChart τ

end SkeinsOnBranes.Tangency
