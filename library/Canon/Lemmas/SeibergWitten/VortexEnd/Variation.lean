/-
The variations of the section along polynomials, on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Adjoint
import Canon.Lemmas.SeibergWitten.VortexEnd.ModeGauge

/-!
# Variations of the section on an end

The variation `mode` of the section `P exp g` along a polynomial is the product of the polynomial
with `exp g`, up to a change of gauge along a function with support near the zeros. On an end with
many sheets the polynomial does not depend on the point of the cylinder. So the derivative of the
scalar product of the variation with a field is given by the adjoint of the linearised equation.

## Main definitions

* `SeibergWitten.VortexEnd.modeShift`: the change of gauge that follows the zeros.

## Main results

* `SeibergWitten.VortexEnd.mode_eq`: the variation in terms of a change of gauge.
* `SeibergWitten.VortexEnd.IsEndPair.baseBar_variation`: its derivative along the cylinder.
* `SeibergWitten.VortexEnd.IsSheets.wirtinger_integral_mode`: the derivative of the scalar product.
-/

open Complex Filter MeasureTheory Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

section

variable {κ ρ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ}

/-- A quotient by the polynomials is smooth if it is cut off near their zeros. -/
theorem IsSheets.contDiffOn_cutoff_mul_div (ha : IsSheets τ φ S a)
    (hg : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2) {p | S < p.1.re}) (R : ℂ[X]) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (cutoff (endSection (sheetPolynomial ρ a) g p.1 p.2) : ℂ) *
        (R.eval p.2 / (sheetPolynomial ρ a p.1).eval p.2)) {p | S < p.1.re} ∧
      ∀ b z, S < b.re → wirtingerBar
          (fun c => (cutoff (endSection (sheetPolynomial ρ a) g c z) : ℂ) *
            (R.eval z / (sheetPolynomial ρ a c).eval z)) b =
        wirtingerBar (fun c => (cutoff (endSection (sheetPolynomial ρ a) g c z) : ℂ)) b *
          (R.eval z / (sheetPolynomial ρ a b).eval z) := by
  obtain ⟨hP, hP'⟩ := ha.eval_sheetPolynomial ρ
  set α := endSection (sheetPolynomial ρ a) g with hα0
  have hα : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => α p.1 p.2) {p | S < p.1.re} :=
    hP.mul (ofRealCLM.contDiff.comp_contDiffOn hg.exp)
  have hχ : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (cutoff (α p.1 p.2) : ℂ)) {p | S < p.1.re} :=
    (ofRealCLM.contDiff.comp contDiff_cutoff).comp_contDiffOn hα
  have h0 {b z : ℂ} (hb : S < b.re) (hz : (sheetPolynomial ρ a b).eval z = 0) :
      (fun p : ℂ × ℂ => (cutoff (α p.1 p.2) : ℂ) *
        (R.eval p.2 / (sheetPolynomial ρ a p.1).eval p.2)) =ᶠ[𝓝 (b, z)] fun _ => 0 := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖α p.1 p.2‖ ^ 2) (b, z) :=
      (hα.continuousOn.continuousAt ((isOpen_end S).mem_nhds hb)).norm.pow 2
    filter_upwards [h1.eventually_le_const (u := 1 / 4) (by
      simp only [hα0, endSection, hz]; norm_num)] with w hw
    rw [cutoff_eq_zero hw, ofReal_zero, zero_mul]
  refine ⟨fun p hp => ?_, fun b z hb => ?_⟩
  · by_cases hz : (sheetPolynomial ρ a p.1).eval p.2 = 0
    · exact (contDiffAt_const.congr_of_eventuallyEq (h0 hp hz)).contDiffWithinAt
    · have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => R.eval p.2 :=
        ((R.differentiable.contDiff (n := ∞)).restrict_scalars ℝ).comp contDiff_snd
      simp only [div_eq_mul_inv]
      exact (hχ p hp).mul (h1.contDiffWithinAt.mul ((hP p hp).inv hz))
  · by_cases hz : (sheetPolynomial ρ a b).eval z = 0
    · have h1 := (Continuous.prodMk_left z).continuousAt.eventually (h0 hb hz)
      rw [(wirtinger_congr h1).2, (wirtinger_zero b).2, hz, div_zero, mul_zero]
    · have h1 : DifferentiableAt ℂ (fun c => R.eval z / (sheetPolynomial ρ a c).eval z) b :=
        (differentiableAt_const _).div (hP' b z hb) hz
      rw [(wirtinger_mul (differentiableAt_fiber_base (f := fun b z => (cutoff (α b z) : ℂ)) hχ hb
        z).2 (h1.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt h1).2, mul_zero, add_zero]

/-- The variation along a polynomial is the polynomial up to a change of gauge. -/
theorem mode_eq (hκ : 0 < κ) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (P R : ℂ[X]) (z : ℂ) :
    mode κ P g R z = !₂[-2 * wirtingerBar (fun z => -(I / √(2 * κ)) *
        ((cutoff (P.eval z * Real.exp (g z)) : ℂ) * (R.eval z / P.eval z))) z,
      R.eval z * Real.exp (g z) + -(I * √(2 * κ)) * (P.eval z * Real.exp (g z) *
        (-(I / √(2 * κ)) * ((cutoff (P.eval z * Real.exp (g z)) : ℂ) *
          (R.eval z / P.eval z))))] := by
  have hc : (√(2 * κ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨h1, h2⟩ := contDiff_cutoff_mul_div hg P R
  rw [(wirtinger_const_mul _ (h1.differentiable (by simp) z)).2, h2]
  have h4 : (cutoff (P.eval z * Real.exp (g z)) : ℂ) * R.eval z =
      P.eval z * (cutoff (P.eval z * Real.exp (g z)) * (R.eval z / P.eval z)) := by
    by_cases hz : P.eval z = 0
    · rw [hz, zero_mul, zero_mul, cutoff_eq_zero (by norm_num), ofReal_zero, zero_mul]
    · field_simp
  have h6 : I * √(2 * κ) * (I / √(2 * κ)) = -1 := by
    field_simp
    exact I_sq
  ext i
  fin_cases i
  · simp only [mode, Matrix.cons_val_zero, Fin.zero_eta]
    ring
  · simp only [mode, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one]
    linear_combination (-(Real.exp (g z) : ℂ)) * h4 - (P.eval z * Real.exp (g z) *
      ((cutoff (P.eval z * Real.exp (g z)) : ℂ) * (R.eval z / P.eval z))) * h6

end

variable {κ ρ τ φ S : ℝ} {m : ℤ} {g : ℂ → ℂ → ℝ} {α : ℂ → ℂ → ℂ}
  {r u x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {b : ℂ}

/-- The variations of the section along functions and polynomials are smooth. -/
theorem IsEndPair.contDiffOn_variation (h : IsEndPair τ φ S m g α) {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) {R : ℂ[X]}
    (hx : ∀ b z, x b z = !₂[-2 * wirtingerBar (f b) z,
      R.eval z * Real.exp (g b z) + -(I * √(2 * κ)) * (α b z * f b z)]) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) {p | S < p.1.re} := by
  have hR : ContDiff ℝ ∞ fun p : ℂ × ℂ => R.eval p.2 :=
    ((R.differentiable.contDiff (n := ∞)).restrict_scalars ℝ).comp contDiff_snd
  simp only [hx]
  exact contDiffOn_pair (contDiffOn_const.mul (contDiffOn_wirtinger_fiber (isOpen_end S) hf).1.2)
    ((hR.contDiffOn.mul (ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real.exp)).add
      (contDiffOn_const.mul (h.contDiffOn_section.mul hf)))

/-- The derivatives of the variations of the section along functions and polynomials. -/
theorem IsEndPair.baseBar_variation (h : IsEndPair τ φ S m g α) {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) (hb : S < b.re) {R : ℂ[X]}
    (hx : ∀ b z, x b z = !₂[-2 * wirtingerBar (f b) z,
      R.eval z * Real.exp (g b z) + -(I * √(2 * κ)) * (α b z * f b z)]) (z : ℂ) :
    baseBar g x b z = adjointLinearised κ (realConnection (g b)) (α b)
        (fun z => !₂[2 * wirtingerBar (fun c => f c z) b, 0]) z ∧
      linearised κ (realConnection (g b)) (α b) (x b) z 1 = 0 := by
  obtain rfl : x = fun b z => !₂[-2 * wirtingerBar (f b) z,
    R.eval z * Real.exp (g b z) + -(I * √(2 * κ)) * (α b z * f b z)] := funext₂ hx
  have hΩ := isOpen_end S
  have h0 := contDiffOn_wirtinger_fiber hΩ hf
  have hα := differentiableAt_fiber_base h.contDiffOn_section hb z
  have hd := differentiableAt_fiber_base hf hb z
  have hg := differentiableAt_fiber_base h.contDiffOn_real hb z
  have h1 := h.dbar_base b z hb
  have h2 := h.dbar_fiber b z hb
  have h3 := dbar_realConnection (P := fun _ => R.eval z) hg.2 (differentiableAt_const _)
  have h4 := dbar_realConnection hg.1 (R.differentiableAt (x := z))
  have hR : DifferentiableAt ℝ (fun c => R.eval z * (Real.exp (g c z) : ℂ)) b :=
    (ofRealCLM.differentiableAt.comp b hg.2.exp).const_mul _
  have hR' : DifferentiableAt ℝ (fun w => R.eval w * (Real.exp (g b w) : ℂ)) z :=
    (R.differentiableAt.restrictScalars ℝ).mul (ofRealCLM.differentiableAt.comp z hg.1.exp)
  have hm := (hα.1.fun_mul hd.1).const_mul (-(I * √(2 * κ)))
  have hm' := (hα.2.fun_mul hd.2).const_mul (-(I * √(2 * κ)))
  rw [adjointLinearised_pair_zero]
  simp only [dbar] at h1 h2 h3 h4
  constructor
  · ext i
    fin_cases i
    · simp only [baseBar, Matrix.cons_val_zero, Fin.zero_eta]
      rw [(wirtinger_const_mul _ (differentiableAt_fiber_base
          (f := fun b w => wirtingerBar (f b) w) h0.1.2 hb z).2).2,
        (wirtinger_const_mul _ (differentiableAt_fiber_base
          (f := fun b w => wirtingerBar (fun c => f c w) b) h0.2.2 hb z).1).2,
        (wirtinger_comm hΩ hf hb).2.2]
      ring
    · simp only [baseBar, Matrix.cons_val_one, Matrix.cons_val_zero, dbar, Fin.mk_one]
      rw [(wirtinger_add hR hm').2, (wirtinger_const_mul _ (hα.2.fun_mul hd.2)).2,
        (wirtinger_mul hα.2 hd.2).2]
      linear_combination h3 + (-(I * √(2 * κ)) * f b z) * h1
  · simp only [linearised, Matrix.cons_val_zero, Matrix.cons_val_one, dbar]
    rw [(wirtinger_add hR' hm).2, (wirtinger_const_mul _ (hα.1.fun_mul hd.1)).2,
      (wirtinger_mul hα.1 hd.1).2]
    linear_combination h4 + (-(I * √(2 * κ)) * f b z) * h2

/-- **The derivative of the part along a variation** of the section. -/
theorem IsEndPair.wirtinger_integral_inner (h : IsEndPair τ φ S m g α) {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re})
    (hr : IsEndField τ φ S 1 m r) (hu : IsEndField τ φ S 0 (m + 1) u) (hu0 : ∀ b z, u b z 0 = 0)
    (hb : S < b.re) {R : ℂ[X]} {M : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hM : ∀ b z, M b z = !₂[-2 * wirtingerBar (f b) z,
      R.eval z * Real.exp (g b z) + -(I * √(2 * κ)) * (α b z * f b z)]) :
    2 * wirtinger (fun c => ∫ z, inner ℂ (M c z) (r c z)) b =
      (∫ z, inner ℂ (!₂[2 * wirtingerBar (fun c => f c z) b, 0] : EuclideanSpace ℂ (Fin 2))
        (linearised κ (realConnection (g b)) (α b) (r b) z)) -
      ∫ z, inner ℂ (M b z) ((ρ : ℂ) • adjointLinearised κ (realConnection (g b)) (α b) (u b) z -
        baseDel g r b z) := by
  have hMs := h.contDiffOn_variation hf hM
  have hM0 := contDiff_fiber hMs hb
  have hv : ContDiff ℝ ∞ fun z =>
      (!₂[2 * wirtingerBar (fun c => f c z) b, 0] : EuclideanSpace ℂ (Fin 2)) :=
    contDiff_fiber (contDiffOn_pair (contDiffOn_const.mul
      (contDiffOn_wirtinger_fiber (isOpen_end S) hf).2.2) contDiffOn_const) hb
  have hq : ContDiff ℝ ∞ (realConnection (g b)) := contDiff_fiber h.contDiffOn_connection.1 hb
  have hα : ContDiff ℝ ∞ (α b) := contDiff_fiber h.contDiffOn_section hb
  have hs {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ S k l x) :
      ContDiff ℝ ∞ (x b) ∧ HasCompactSupport (x b) :=
    ⟨contDiff_fiber hx.contDiff.contDiffOn hb, hx.hasEndSupport.hasCompactSupport b⟩
  have hvar := h.baseBar_variation hf hb hM
  obtain ⟨S', N, hS, h0⟩ := hr.eq_zero
  have s1 : HasEndSupport S fun p : ℂ × ℂ => inner ℂ (M p.1 p.2) (r p.1 p.2) :=
    ⟨S', N, hS, fun p hp => by simp [h0 p.1 p.2 hp]⟩
  rw [(s1.wirtinger_integral (s1.contDiff (hMs.inner ℂ hr.contDiff.contDiffOn)) b).1]
  have h1 (z : ℂ) : 2 * wirtinger (fun c => inner ℂ (M c z) (r c z)) b =
      inner ℂ (adjointLinearised κ (realConnection (g b)) (α b)
        (fun z => !₂[2 * wirtingerBar (fun c => f c z) b, 0]) z) (r b z) +
      inner ℂ (M b z) (baseDel g r b z) := by
    rw [← (hvar z).1]
    have hd {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
        (hx : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) {p | S < p.1.re}) (i : Fin 2) :
        DifferentiableAt ℝ (fun c => x c z i) b :=
      ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
        ℝ).differentiableAt.comp b (differentiableAt_fiber_base hx hb z).2
    exact (wirtinger_inner g (hd hMs) (hd hr.contDiff.contDiffOn)).1
  simp only [h1]
  have hi {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x)
      (hy : ContDiff ℝ ∞ y ∧ HasCompactSupport y) : Integrable fun z => inner ℂ (x z) (y z) :=
    (hx.continuous.inner hy.1.continuous).integrable_of_hasCompactSupport
      (hy.2.mono fun z (hz : inner ℂ (x z) (y z) ≠ 0) h0 => hz (by rw [h0, inner_zero_right]))
  have hd := (h.isEndField_base hr).1
  have h2 : ∫ z, inner ℂ (adjointLinearised κ (realConnection (g b)) (α b)
      (fun z => !₂[2 * wirtingerBar (fun c => f c z) b, 0]) z) (r b z) =
      ∫ z, inner ℂ (!₂[2 * wirtingerBar (fun c => f c z) b, 0] : EuclideanSpace ℂ (Fin 2))
        (linearised κ (realConnection (g b)) (α b) (r b) z) := by
    have h3 := congrArg conj (PlaneVortex.integral_inner_linearised (κ := κ) hq hα (hs hr).1 hv
      (.inl (hs hr).2))
    simpa only [← integral_conj, inner_conj_symm] using h3.symm
  have h3 : ∫ z, inner ℂ (M b z)
      (adjointLinearised κ (realConnection (g b)) (α b) (u b) z) = 0 := by
    rw [← PlaneVortex.integral_inner_linearised hq hα hM0 (hs hu).1 (.inr (hs hu).2)]
    simp [PiLp.inner_apply, Fin.sum_univ_two, hu0, (hvar _).2]
  have hD := h.isEndField_adjointLinearised (κ := κ) hu
  simp only [inner_sub_right, inner_smul_right]
  rw [integral_add (hi (contDiff_adjointLinearised hq hα hv) (hs hr)) (hi hM0 (hs hd)),
    integral_sub ((hi hM0 (hs hD)).const_mul _) (hi hM0 (hs hd)), integral_const_mul, h2, h3,
    mul_zero, zero_sub, sub_neg_eq_add]

/-- The variations along polynomials are smooth. -/
theorem IsSheets.contDiffOn_mode {m : ℕ} {a : Fin m → ℂ → ℂ} {ε : ℝ} (ha : IsSheets τ φ S a)
    (hκ : 0 < κ) (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (R : ℂ[X]) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => mode κ (sheetPolynomial ρ a p.1) (g p.1) R p.2)
      {p | S < p.1.re} := by
  have h1 := contDiffOn_const.mul (ha.contDiffOn_cutoff_mul_div hg.contDiffOn R (ρ := ρ)).1
    (f := fun _ => -(I / √(2 * κ) : ℂ))
  set P := sheetPolynomial ρ a
  refine ((ha.isEndPair hg).contDiffOn_variation (κ := κ) (R := R) (f := fun b z =>
    -(I / √(2 * κ)) * (cutoff (endSection P g b z) * (R.eval z / (P b).eval z))) h1
      fun b z => rfl).congr fun p hp => ?_
  exact mode_eq hκ (contDiff_fiber hg.contDiffOn hp) (P p.1) R p.2

/-- The infinitesimal change of gauge that follows the zeros if the point of the cylinder moves. -/
def modeShift (κ ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) (R : ℂ[X]) (b z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[-(2 * I / (ρ * √(2 * κ))) * (wirtingerBar (fun c => (cutoff (endSection P g c z) : ℂ)) b *
    (R.eval z / (P b).eval z)), 0]

/-- **The derivative of the part along a polynomial** in terms of the adjoint equation. -/
theorem IsSheets.wirtinger_integral_mode {m : ℕ} {a : Fin m → ℂ → ℂ} {ε : ℝ}
    (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hρ : ρ ≠ 0)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : IsEndField τ φ S 1 m r)
    (hu : IsEndField τ φ S 0 (m + 1) u) (hu0 : ∀ b z, u b z 0 = 0) (hb : S < b.re) (R : ℂ[X]) :
    Continuous (modeShift κ ρ (sheetPolynomial ρ a) g R b) ∧
      2 * wirtinger (fun c =>
          ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a c) (g c) R z) (r c z)) b =
        (∫ z, inner ℂ (modeShift κ ρ (sheetPolynomial ρ a) g R b z)
          (adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z)) -
        ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b) R z)
          (adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z) := by
  obtain ⟨hf, hf'⟩ := ha.contDiffOn_cutoff_mul_div hg.contDiffOn R (ρ := ρ)
  have hp := ha.isEndPair hg
  set P := sheetPolynomial ρ a
  set f : ℂ → ℂ → ℂ := fun b z =>
    -(I / √(2 * κ)) * (cutoff (endSection P g b z) * (R.eval z / (P b).eval z))
  have h1 (z : ℂ) : (!₂[(ρ : ℂ)⁻¹ * (2 * wirtingerBar (fun c => f c z) b), 0] :
      EuclideanSpace ℂ (Fin 2)) = modeShift κ ρ P g R b z := by
    have h2 := (wirtinger_const_mul (-(I / √(2 * κ))) (differentiableAt_fiber_base (f := fun b z =>
      (cutoff (endSection P g b z) : ℂ) * (R.eval z / (P b).eval z)) hf hb z).2).2
    rw [hf' b z hb] at h2
    rw [modeShift, show wirtingerBar (fun c => f c z) b = _ from h2]
    exact congrArg (fun c => (!₂[c, 0] : EuclideanSpace ℂ (Fin 2))) (by ring)
  constructor
  · rw [← funext h1]
    have h5 : ContDiff ℝ ∞ fun z => wirtingerBar (fun c => f c z) b :=
      contDiff_fiber (contDiffOn_wirtinger_fiber (isOpen_end S) (contDiffOn_const.mul hf)).2.2 hb
    exact (contDiff_pair (contDiff_const.mul (contDiff_const.mul h5)) contDiff_const).continuous
  set M : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b z => !₂[-2 * wirtingerBar (f b) z,
    R.eval z * Real.exp (g b z) + -(I * √(2 * κ)) * (endSection P g b z * f b z)]
  have hM {c : ℂ} (hc : S < c.re) (z : ℂ) : mode κ (P c) (g c) R z = M c z :=
    mode_eq hκ (contDiff_fiber hg.contDiffOn hc) (P c) R z
  have h3 : (fun c => ∫ z, inner ℂ (mode κ (P c) (g c) R z) (r c z)) =ᶠ[𝓝 b]
      fun c => ∫ z, inner ℂ (M c z) (r c z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with c hc
    simp only [hM hc]
  have h4 (z : ℂ) : inner ℂ (!₂[2 * wirtingerBar (fun c => f c z) b, 0] : EuclideanSpace ℂ (Fin 2))
      (linearised κ (realConnection (g b)) (endSection P g b) (r b) z) =
        inner ℂ (modeShift κ ρ P g R b z) (adjointSecond κ ρ P g r u b z) := by
    have h5 : baseBar g u b z 0 = 0 := by simp [baseBar, hu0, wirtinger_zero]
    simp only [← h1, adjointSecond, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h5, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_inv₀, conj_ofReal, map_zero, mul_zero, sub_zero]
    have := ofReal_ne_zero.2 hρ
    field_simp
  rw [(wirtinger_congr h3).1, hp.wirtinger_integral_inner (M := M) (ρ := ρ)
    (contDiffOn_const.mul hf) hr hu hu0 hb fun b z => rfl]
  simp only [hM hb, h4]
  rfl

end SeibergWitten.VortexEnd
