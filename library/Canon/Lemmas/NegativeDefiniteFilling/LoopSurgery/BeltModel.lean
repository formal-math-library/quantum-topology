/-
The complex structures of a tube about a sphere that come from the constant one about a loop.
-/
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.TubeVector
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Complex structures about a sphere

The exchange `(a, θ) ↦ (a / |a|, |a| θ)` spoils a constant structure on the sphere `|a| = 0`.
On `|a| = r ≤ 1` the constant structure of `e₀` is replaced by that of the vector `e` obtained
from `e₀` by the dilation with ratio `r` away from `u = a / |a|` on the sphere, squeezed by `r` in
the directions orthogonal to `u`.  The exchange carries it to a structure which is continuous
up to the sphere at all of its points but `e₀`.

## Main definitions

* `FloerAnalysis.LoopSurgery.tilt e₀ r u`: the vector `e`.
* `FloerAnalysis.LoopSurgery.collapsedStructure e₀ r u`: the squeezed structure about the loop.
* `FloerAnalysis.LoopSurgery.beltStructure e₀ (u, z)`: the structure about the sphere.

## Main results

* `FloerAnalysis.LoopSurgery.beltStructure_polarDiff`: the exchange carries one to the other.
* `FloerAnalysis.LoopSurgery.beltStructure_sq`: the latter squares to `-1` on tangent vectors.
-/

open Module Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.LoopSurgery

/-- The rotation of the plane by a quarter turn. -/
def planeTurn : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[-y 1, y 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

theorem planeTurn_apply (y : Vec2) : planeTurn y = !₂[-y 1, y 0] := rfl

@[simp] theorem planeTurn_planeTurn (y : Vec2) : planeTurn (planeTurn y) = -y := by
  ext i
  fin_cases i <;> simp [planeTurn_apply]

@[simp] theorem inner_planeTurn_self (y : Vec2) : ⟪y, planeTurn y⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, planeTurn_apply]
  ring

/-- A quarter turn keeps the inner product. -/
@[simp] theorem inner_planeTurn_planeTurn (y y' : Vec2) :
    ⟪planeTurn y, planeTurn y'⟫ = ⟪y, y'⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, planeTurn_apply]
  ring

/-- A unit vector and its quarter turn are a frame of the plane. -/
theorem eq_inner_smul_add {η : Vec2} (hη : ‖η‖ = 1) (y : Vec2) :
    y = ⟪η, y⟫ • η + ⟪planeTurn η, y⟫ • planeTurn η := by
  have h : η 0 * η 0 + η 1 * η 1 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq η
    rw [hη, Fin.sum_univ_two, one_pow] at this
    linarith [sq (η 0), sq (η 1)]
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, planeTurn_apply]
  · linear_combination -(y 0) * h
  · linear_combination -(y 1) * h

/-- The denominator of the dilation with ratio whose square is `m`. -/
def tiltDen (e₀ : Vec3) (m : ℝ) (u : Vec3) : ℝ := m * (1 + ⟪u, e₀⟫) + (1 - ⟪u, e₀⟫)

/-- The component of the dilated vector along `u`. -/
def tiltAxis (e₀ : Vec3) (m : ℝ) (u : Vec3) : ℝ :=
  (m * (1 + ⟪u, e₀⟫) - (1 - ⟪u, e₀⟫)) / tiltDen e₀ m u

/-- The component of the dilated vector orthogonal to `u`, divided by the ratio. -/
def tiltSide (e₀ : Vec3) (m : ℝ) (u : Vec3) : Vec3 :=
  (2 / tiltDen e₀ m u) • (e₀ - ⟪u, e₀⟫ • u)

/-- The dilation of `e₀` away from `u` with ratio `r`. -/
def tilt (e₀ : Vec3) (r : ℝ) (u : Vec3) : Vec3 :=
  tiltAxis e₀ (r ^ 2) u • u + r • tiltSide e₀ (r ^ 2) u

/-- Multiplication by `r` orthogonally to `u`, and by `r⁻¹` along the loop. -/
def squeeze (r : ℝ) (u : Vec3) : TubeVector →L[ℝ] TubeVector :=
  ContinuousLinearMap.prod
    (r • ContinuousLinearMap.fst ℝ Vec3 ℝ +
      ((1 - r) • (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).smulRight u)
    (r⁻¹ • ContinuousLinearMap.snd ℝ Vec3 ℝ)

/-- The squeezed structure of the dilated vector. -/
def collapsedStructure (e₀ : Vec3) (r : ℝ) (u : Vec3) : TubeVector →L[ℝ] TubeVector :=
  (squeeze r u).comp ((standardStructure (tilt e₀ r u)).comp (squeeze r⁻¹ u))

/-- The differential of the exchange at `|a| = r`, in the frame given by `u` and `η`. -/
def polarDiff (r : ℝ) (u : Vec3) (η : Vec2) : TubeVector →L[ℝ] Vec3 × Vec2 :=
  ContinuousLinearMap.prod
    (r⁻¹ • (ContinuousLinearMap.fst ℝ Vec3 ℝ -
      ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).smulRight u))
    (((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).smulRight η +
      (r • ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (planeTurn η))

/-- The structure about the sphere at `(u, z)`. -/
def beltStructure (e₀ : Vec3) (p : Vec3 × Vec2) : Vec3 × Vec2 →L[ℝ] Vec3 × Vec2 :=
  let u := p.1
  let z := p.2
  let c := tiltAxis e₀ (‖z‖ ^ 2) u
  let f := tiltSide e₀ (‖z‖ ^ 2) u
  ContinuousLinearMap.prod
    (c • (crossBilin u).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Vec3 Vec2) +
      ((innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ Vec3 Vec2)).smulRight (crossBilin f u) -
      ((innerSL ℝ (planeTurn z)).comp (ContinuousLinearMap.snd ℝ Vec3 Vec2)).smulRight f)
    (c • planeTurn.comp (ContinuousLinearMap.snd ℝ Vec3 Vec2) +
      ((innerSL ℝ u).comp
          ((crossBilin f).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ Vec3 Vec2))).smulRight z +
      ((innerSL ℝ f).comp (ContinuousLinearMap.fst ℝ Vec3 Vec2)).smulRight (planeTurn z))

theorem squeeze_apply (r : ℝ) (u : Vec3) (v : TubeVector) :
    squeeze r u v = (r • v.1 + ((1 - r) * ⟪u, v.1⟫) • u, r⁻¹ * v.2) := by
  simp [squeeze]

theorem polarDiff_apply (r : ℝ) (u : Vec3) (η : Vec2) (v : TubeVector) :
    polarDiff r u η v =
      (r⁻¹ • (v.1 - ⟪u, v.1⟫ • u), ⟪u, v.1⟫ • η + (r * v.2) • planeTurn η) := by
  simp [polarDiff]

theorem beltStructure_apply (e₀ u : Vec3) (z : Vec2) (v : Vec3 × Vec2) :
    beltStructure e₀ (u, z) v =
      (tiltAxis e₀ (‖z‖ ^ 2) u • crossBilin u v.1 +
          ⟪z, v.2⟫ • crossBilin (tiltSide e₀ (‖z‖ ^ 2) u) u -
          ⟪planeTurn z, v.2⟫ • tiltSide e₀ (‖z‖ ^ 2) u,
        tiltAxis e₀ (‖z‖ ^ 2) u • planeTurn v.2 +
          ⟪u, crossBilin (tiltSide e₀ (‖z‖ ^ 2) u) v.1⟫ • z +
          ⟪tiltSide e₀ (‖z‖ ^ 2) u, v.1⟫ • planeTurn z) := by
  simp [beltStructure]

variable {e₀ u : Vec3}

theorem inner_self_of_norm_one (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

/-- The side component is orthogonal to `u`. -/
theorem inner_tiltSide (hu : ‖u‖ = 1) (m : ℝ) : ⟪u, tiltSide e₀ m u⟫ = 0 := by
  simp [tiltSide, inner_sub_right, real_inner_smul_right, hu]

/-- The denominator is positive off `m = 0`, `u = e₀`. -/
theorem tiltDen_pos (he : ‖e₀‖ = 1) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m)
    (h : m ≠ 0 ∨ u ≠ e₀) : 0 < tiltDen e₀ m u := by
  have h1 := abs_le.1 (abs_real_inner_le_norm u e₀)
  rw [hu, he, one_mul] at h1
  unfold tiltDen
  rcases (sub_nonneg.2 h1.2).eq_or_lt' with hc | hc
  · have hc' : ⟪u, e₀⟫ = 1 := (sub_eq_zero.1 hc).symm
    have hue : u = e₀ := (inner_eq_one_iff_of_norm_eq_one hu he).1 hc'
    have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm (h.resolve_right (not_not.2 hue)))
    rw [hc']
    linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hm (by linarith [h1.1])) hc

/-- The dilated vector is a unit vector. -/
theorem norm_tilt (he : ‖e₀‖ = 1) (hu : ‖u‖ = 1) {r : ℝ} (hd : tiltDen e₀ (r ^ 2) u ≠ 0) :
    ‖tilt e₀ r u‖ = 1 := by
  have h : ⟪tilt e₀ r u, tilt e₀ r u⟫ = 1 := by
    have hue : ⟪e₀, u⟫ = ⟪u, e₀⟫ := real_inner_comm _ _
    simp only [tilt, tiltSide, tiltAxis, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, inner_self_of_norm_one hu,
      inner_self_of_norm_one he, hue]
    field_simp
    unfold tiltDen
    ring
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- At ratio one the vector is not moved. -/
theorem tilt_one (e₀ u : Vec3) : tilt e₀ 1 u = e₀ := by
  simp only [tilt, tiltAxis, tiltSide, tiltDen, one_pow, one_mul, one_smul]
  have h : (1 : ℝ) + ⟪u, e₀⟫ + (1 - ⟪u, e₀⟫) = 2 := by ring
  rw [h, show (1 : ℝ) + ⟪u, e₀⟫ - (1 - ⟪u, e₀⟫) = 2 * ⟪u, e₀⟫ by ring, div_self two_ne_zero,
    one_smul, mul_div_cancel_left₀ _ two_ne_zero]
  abel

/-- At ratio one the structure is the constant one. -/
theorem collapsedStructure_one (e₀ u : Vec3) :
    collapsedStructure e₀ 1 u = standardStructure e₀ := by
  ext v <;> simp [collapsedStructure, squeeze_apply, tilt_one]

/-- Squeezing by inverse ratios cancels. -/
theorem squeeze_squeeze_inv (hu : ‖u‖ = 1) {r : ℝ} (hr : r ≠ 0) (v : TubeVector) :
    squeeze r⁻¹ u (squeeze r u v) = v := by
  simp only [squeeze_apply, inner_add_right, real_inner_smul_right, inner_self_of_norm_one hu,
    inv_inv, smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul, mul_one]
  refine Prod.ext ?_ (mul_inv_cancel_left₀ hr _)
  show v.1 + _ + _ = v.1
  rw [add_assoc, ← add_smul]
  suffices h : r⁻¹ * ((1 - r) * ⟪u, v.1⟫) +
      (1 - r⁻¹) * (r * ⟪u, v.1⟫ + (1 - r) * ⟪u, v.1⟫) = 0 by
    rw [h, zero_smul, add_zero]
  field_simp
  ring

/-- The squeezed structure squares to `-1`. -/
theorem collapsedStructure_sq (he : ‖e₀‖ = 1) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (v : TubeVector) : collapsedStructure e₀ r u (collapsedStructure e₀ r u v) = -v := by
  have hd : tiltDen e₀ (r ^ 2) u ≠ 0 :=
    (tiltDen_pos he hu (sq_nonneg r) (Or.inl (pow_ne_zero 2 hr.ne'))).ne'
  have h := squeeze_squeeze_inv hu (inv_ne_zero hr.ne')
  rw [inv_inv] at h
  simp only [collapsedStructure, ContinuousLinearMap.comp_apply,
    squeeze_squeeze_inv hu hr.ne', standardStructure_sq (norm_tilt he hu hd), map_neg, h]

/-- A squeeze followed by the differential at that ratio is the differential at ratio one. -/
theorem polarDiff_squeeze (hu : ‖u‖ = 1) {r : ℝ} (hr : r ≠ 0) (η : Vec2) (v : TubeVector) :
    polarDiff r u η (squeeze r u v) = polarDiff 1 u η v := by
  have h : ⟪u, r • v.1 + ((1 - r) * ⟪u, v.1⟫) • u⟫ = ⟪u, v.1⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_self_of_norm_one hu]
    ring
  simp only [polarDiff_apply, squeeze_apply, h, inv_one, one_smul, one_mul,
    mul_inv_cancel_left₀ hr]
  refine Prod.ext ?_ rfl
  show r⁻¹ • _ = _
  rw [show r • v.1 + ((1 - r) * ⟪u, v.1⟫) • u - ⟪u, v.1⟫ • u = r • (v.1 - ⟪u, v.1⟫ • u) by module,
    smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- A vector of which the cross product with `u` vanishes is along `u`. -/
theorem eq_inner_smul_of_cross_eq_zero (hu : ‖u‖ = 1) {w : Vec3} (h : crossBilin u w = 0) :
    w = ⟪u, w⟫ • u := by
  have := crossBilin_crossBilin u w
  rw [h, map_zero, inner_self_of_norm_one hu, one_smul] at this
  exact (sub_eq_zero.1 this.symm).symm

/-- The product of two vectors orthogonal to `u` is along `u`. -/
theorem crossBilin_of_orthogonal (hu : ‖u‖ = 1) {f q : Vec3} (hf : ⟪u, f⟫ = 0) (hq : ⟪u, q⟫ = 0) :
    crossBilin f q = ⟪u, crossBilin f q⟫ • u := by
  refine eq_inner_smul_of_cross_eq_zero hu ?_
  have h : crossBilin u (crossBilin f q) = ⟪u, q⟫ • f - ⟪u, f⟫ • q := by
    rw [inner_eq_dotProduct, inner_eq_dotProduct]
    ext i
    fin_cases i <;> simp [crossBilin, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [h, hf, hq, zero_smul, zero_smul, sub_zero]

/-- The two structures agree in the frame of ratio one. -/
theorem beltStructure_polarDiff_one (hu : ‖u‖ = 1) {η : Vec2} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (w : TubeVector) :
    beltStructure e₀ (u, r • η) (polarDiff 1 u η w) =
      polarDiff 1 u η (standardStructure (tilt e₀ r u) w) := by
  have hη1 : ⟪η, η⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  have hηJ : ⟪planeTurn η, η⟫ = 0 := (real_inner_comm _ _).trans (inner_planeTurn_self η)
  have hz : ‖r • η‖ ^ 2 = r ^ 2 := by rw [norm_smul, hη, mul_one, Real.norm_of_nonneg hr]
  set f := tiltSide e₀ (r ^ 2) u
  set c := tiltAxis e₀ (r ^ 2) u
  have hf : ⟪u, f⟫ = 0 := inner_tiltSide hu _
  obtain ⟨p, τ⟩ := w
  set σ := ⟪u, p⟫ with hσ
  set q := p - σ • u
  have hq : ⟪u, q⟫ = 0 := by
    simp [q, hσ, inner_sub_right, real_inner_smul_right, hu]
  have hp : p = q + σ • u := by simp [q]
  have hfq := crossBilin_of_orthogonal hu hf hq
  have hfu : ⟪u, crossBilin f u⟫ = 0 := by
    rw [inner_eq_dotProduct, crossBilin_ofLp, dot_cross_self]
  have htilt : crossBilin (tilt e₀ r u) p =
      c • crossBilin u q + (r * ⟪u, crossBilin f q⟫) • u + (r * σ) • crossBilin f u := by
    rw [tilt, hp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, crossBilin_self,
      smul_zero, smul_add, smul_smul]
    rw [mul_smul r ⟪u, crossBilin f q⟫, ← hfq]
    module
  have hX : ⟪u, crossBilin (tilt e₀ r u) p - τ • tilt e₀ r u⟫ =
      r * ⟪u, crossBilin f q⟫ - τ * c := by
    rw [htilt, show tilt e₀ r u = c • u + r • f from rfl]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_crossBilin_self,
      inner_self_of_norm_one hu, hfu, hf, mul_zero, add_zero, zero_add, mul_one]
  have hfp : ⟪tilt e₀ r u, p⟫ = c * σ + r * ⟪f, q⟫ := by
    have hfu' : ⟪f, u⟫ = 0 := (real_inner_comm _ _).trans hf
    rw [show tilt e₀ r u = c • u + r • f from rfl, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ← hσ, hp,
      inner_add_right, real_inner_smul_right, hfu', mul_zero, add_zero]
  simp only [beltStructure_apply, polarDiff_apply, standardStructure_apply, inv_one, one_smul,
    one_mul, hz, map_smul, hX, hfp, ← hσ]
  simp only [real_inner_smul_left, inner_add_right, real_inner_smul_right, hη1, hηJ,
    inner_planeTurn_self, inner_planeTurn_planeTurn, mul_zero, mul_one, add_zero, zero_add,
    map_add, map_smul, planeTurn_planeTurn, smul_add, smul_smul, smul_neg]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [htilt, show tilt e₀ r u = c • u + r • f from rfl]
    show c • crossBilin u q + (σ * r) • crossBilin f u - (τ * r) • f = _
    module
  · show (c * σ) • planeTurn η + -((c * τ) • η) + (⟪u, crossBilin f q⟫ * r) • η +
      (⟪f, q⟫ * r) • planeTurn η = _
    module

/-- **The exchange carries the squeezed structure to the one about the sphere.** -/
theorem beltStructure_polarDiff (hu : ‖u‖ = 1) {η : Vec2} (hη : ‖η‖ = 1) {r : ℝ} (hr : 0 < r)
    (v : TubeVector) :
    beltStructure e₀ (u, r • η) (polarDiff r u η v) =
      polarDiff r u η (collapsedStructure e₀ r u v) := by
  have hv : squeeze r u (squeeze r⁻¹ u v) = v := by
    have := squeeze_squeeze_inv hu (inv_ne_zero hr.ne') v
    rwa [inv_inv] at this
  conv_lhs => rw [← hv]
  rw [polarDiff_squeeze hu hr.ne', beltStructure_polarDiff_one hu hη hr.le,
    collapsedStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    polarDiff_squeeze hu hr.ne']

/-- The structure about the sphere keeps the tangent vectors. -/
theorem inner_beltStructure (hu : ‖u‖ = 1) (z : Vec2) (v : Vec3 × Vec2) :
    ⟪u, (beltStructure e₀ (u, z) v).1⟫ = 0 := by
  have hfu : ⟪u, crossBilin (tiltSide e₀ (‖z‖ ^ 2) u) u⟫ = 0 := by
    rw [inner_eq_dotProduct, crossBilin_ofLp, dot_cross_self]
  simp [beltStructure_apply, inner_sub_right, inner_add_right, real_inner_smul_right, hfu,
    inner_tiltSide hu]

/-- **The structure about the sphere squares to `-1` on tangent vectors.** -/
theorem beltStructure_sq (he : ‖e₀‖ = 1) (hu : ‖u‖ = 1) {z : Vec2} (h : z ≠ 0 ∨ u ≠ e₀)
    {v : Vec3 × Vec2} (hv : ⟪u, v.1⟫ = 0) :
    beltStructure e₀ (u, z) (beltStructure e₀ (u, z) v) = -v := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hc : tiltAxis e₀ 0 u = -1 := by
      have hd := (tiltDen_pos he hu le_rfl (Or.inr (h.resolve_left (· rfl)))).ne'
      simp only [tiltAxis, tiltDen, zero_mul, zero_sub, zero_add] at hd ⊢
      rw [neg_div, div_self hd]
    simp [beltStructure_apply, hc, crossBilin_crossBilin, hv, hu, Prod.ext_iff]
  · set η := ‖z‖⁻¹ • z
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hη : ‖η‖ = 1 := by simp [η, norm_smul, hn]
    have hzη : z = ‖z‖ • η := by simp [η, smul_smul, hn]
    let w : TubeVector := (v.1 + ⟪η, v.2⟫ • u, ⟪planeTurn η, v.2⟫)
    have hw : polarDiff 1 u η w = v := by
      have h1 : ⟪u, w.1⟫ = ⟪η, v.2⟫ := by
        simp [w, inner_add_right, real_inner_smul_right, hv, hu]
      rw [polarDiff_apply, h1, inv_one, one_smul, one_mul]
      exact Prod.ext (by simp [w]) (eq_inner_smul_add hη v.2).symm
    have hd : tiltDen e₀ (‖z‖ ^ 2) u ≠ 0 :=
      (tiltDen_pos he hu (sq_nonneg _) (Or.inl (pow_ne_zero 2 hn))).ne'
    rw [hzη, ← hw, beltStructure_polarDiff_one hu hη (norm_nonneg z),
      beltStructure_polarDiff_one hu hη (norm_nonneg z), standardStructure_sq (norm_tilt he hu hd),
      map_neg]

/-- The cross product is jointly continuous. -/
theorem continuous_crossBilin : Continuous fun p : Vec3 × Vec3 => crossBilin p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  simp only [cross_apply]
  fin_cases i <;> simp <;> fun_prop

private theorem continuousAt_beltFormula {Z : Type*} [TopologicalSpace Z] {q : Z} {c : Z → ℝ}
    {f u X : Z → Vec3} {z Y : Z → Vec2} (hc : ContinuousAt c q) (hf : ContinuousAt f q)
    (hu : ContinuousAt u q) (hz : ContinuousAt z q) (hX : ContinuousAt X q)
    (hY : ContinuousAt Y q) :
    ContinuousAt (fun q => (c q • crossBilin (u q) (X q) + ⟪z q, Y q⟫ • crossBilin (f q) (u q) -
          ⟪planeTurn (z q), Y q⟫ • f q,
        c q • planeTurn (Y q) + ⟪u q, crossBilin (f q) (X q)⟫ • z q +
          ⟪f q, X q⟫ • planeTurn (z q))) q := by
  have hJ : ∀ {g : Z → Vec2}, ContinuousAt g q → ContinuousAt (fun q => planeTurn (g q)) q :=
    fun hg => planeTurn.continuous.continuousAt.comp hg
  have hx : ∀ {g g' : Z → Vec3}, ContinuousAt g q → ContinuousAt g' q →
      ContinuousAt (fun q => crossBilin (g q) (g' q)) q := fun hg hg' =>
    continuous_crossBilin.continuousAt.comp₂ hg hg'
  have k1 : ContinuousAt (fun q => c q • crossBilin (u q) (X q)) q := hc.smul (hx hu hX)
  have k2 : ContinuousAt (fun q => ⟪z q, Y q⟫ • crossBilin (f q) (u q)) q :=
    (ContinuousAt.inner (𝕜 := ℝ) hz hY).smul (hx hf hu)
  have k3 : ContinuousAt (fun q => ⟪planeTurn (z q), Y q⟫ • f q) q :=
    (ContinuousAt.inner (𝕜 := ℝ) (hJ hz) hY).smul hf
  have k4 : ContinuousAt (fun q => c q • planeTurn (Y q)) q := hc.smul (hJ hY)
  have k5 : ContinuousAt (fun q => ⟪u q, crossBilin (f q) (X q)⟫ • z q) q :=
    (ContinuousAt.inner (𝕜 := ℝ) hu (hx hf hX)).smul hz
  have k6 : ContinuousAt (fun q => ⟪f q, X q⟫ • planeTurn (z q)) q :=
    (ContinuousAt.inner (𝕜 := ℝ) hf hX).smul (hJ hz)
  exact ((k1.add k2).sub k3).prodMk ((k4.add k5).add k6)

/-- The structure about the sphere is continuous off the zero of the denominator. -/
theorem continuousOn_beltStructure (e₀ : Vec3) :
    ContinuousOn (fun q : (Vec3 × Vec2) × (Vec3 × Vec2) => beltStructure e₀ q.1 q.2)
      {q | tiltDen e₀ (‖q.1.2‖ ^ 2) q.1.1 ≠ 0} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun q : (Vec3 × Vec2) × (Vec3 × Vec2) => q.1.1) q :=
    (continuous_fst.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun q : (Vec3 × Vec2) × (Vec3 × Vec2) => q.1.2) q :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hm := h2.norm.pow 2
  have hi := h1.inner (𝕜 := ℝ) (continuousAt_const (y := e₀))
  have hd := (hm.mul (hi.const_add 1)).add (hi.const_sub 1)
  have hc := ((hm.mul (hi.const_add 1)).sub (hi.const_sub 1)).div hd hq
  have hf := ((continuousAt_const (y := (2 : ℝ))).div hd hq).smul
    ((continuousAt_const (y := e₀)).sub (hi.smul h1))
  refine (continuousAt_beltFormula hc hf h1 h2 (continuous_fst.comp continuous_snd).continuousAt
    (continuous_snd.comp continuous_snd).continuousAt).congr
      (Filter.Eventually.of_forall fun x => ?_)
  exact (beltStructure_apply e₀ x.1.1 x.1.2 x.2).symm

end FloerAnalysis.LoopSurgery
