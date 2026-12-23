/-
The closed curves carried by the simple axes of a surface group in the modular group.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisCoord
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Hyperbolic
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Lift
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.GroupTheory.Archimedean

/-!
# The curves of the simple axes

The axis of a hyperbolic matrix `γ` of `SL(2, ℤ)` is the semicircle on which the binary form of
`γ` vanishes, read at the points of the upper half-plane.  In a coordinate of the half-plane in
which the axis is the imaginary axis, every matrix commuting with `γ` is a dilation, so periodic
curves with one deck matrix are joined by straight segments, and the translations of the axis by
the matrices of a surface group form a cyclic group.  Two axes with a common point are equal or
cross; hence a simple axis projects to a simple closed curve, and axes that neither cross nor are
equal project to disjoint curves.

## Main results

* `Surface.commute_or_axesCross_of_mem_axisSet`: axes through one point.
* `Surface.IsModularUniformization.exists_axisLoop`: the simple closed curve of a simple axis.
* `Surface.IsModularUniformization.loopHomotopic_of_equivariant`: one deck matrix, one free
  homotopy class.
* `Surface.IsModularUniformization.not_loopHomotopic_const`: no such curve is null-homotopic.
* `Surface.IsModularUniformization.disjoint_image_axisSet`: disjoint curves.
-/

open scoped MatrixGroups UpperHalfPlane
open Set Function Topology

noncomputable section

namespace Surface

/-! ### Axes -/

/-- The points of the upper half-plane on the semicircle between the fixed points of a matrix. -/
def axisSet (γ : SL(2, ℤ)) : Set ℍ :=
  {z | (γ 1 0 : ℝ) * Complex.normSq z + ((γ 1 1 : ℝ) - γ 0 0) * z.re - γ 0 1 = 0}

/-- An integral matrix acts on the upper half-plane by the fractional linear formula. -/
theorem coe_smul_eq (k : SL(2, ℤ)) (z : ℍ) :
    ((k • z : ℍ) : ℂ) =
      (((k 0 0 : ℝ) : ℂ) * z + ((k 0 1 : ℝ) : ℂ)) / (((k 1 0 : ℝ) : ℂ) * z +
        ((k 1 1 : ℝ) : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

/-- The denominator of the fractional linear formula is non-zero. -/
theorem denom_ne_zero (k : SL(2, ℤ)) (z : ℍ) : ((k 1 0 : ℝ) : ℂ) * z + ((k 1 1 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have him : (k 1 0 : ℝ) * z.im = 0 := by simpa using congrArg Complex.im h
  have hre : (k 1 0 : ℝ) * z.re + k 1 1 = 0 := by simpa using congrArg Complex.re h
  have h0 : (k 1 0 : ℝ) = 0 := (mul_eq_zero.1 him).resolve_right z.im_ne_zero
  rw [h0, zero_mul, zero_add] at hre
  have hd : ((k 0 0 : ℝ) * k 1 1 - k 0 1 * k 1 0) = 1 := by exact_mod_cast det_entries k
  rw [h0, hre] at hd
  simp at hd

/-- Two axes through one point cross unless the matrices commute. -/
theorem commute_or_axesCross_of_mem_axisSet {γ δ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {z : ℍ}
    (hγ : z ∈ axisSet γ) (hδ : z ∈ axisSet δ) : Commute γ δ ∨ AxesCross γ δ := by
  by_cases h : AxesCross γ δ
  · exact .inr h
  left
  set T : ℤ := γ 1 0 * (δ 1 1 - δ 0 0) - δ 1 0 * (γ 1 1 - γ 0 0) with hT
  set P : ℤ := (γ 1 1 - γ 0 0) * -δ 0 1 - (δ 1 1 - δ 0 0) * -γ 0 1 with hP
  set Q : ℤ := γ 0 1 * -δ 1 0 - γ 1 0 * -δ 0 1 with hQ
  simp only [axisSet, mem_ofPred_eq] at hγ hδ
  have eQ : (Q : ℝ) = T * z.re := by
    rw [hQ, hT]; push_cast
    linear_combination (δ 1 0 : ℝ) * hγ - (γ 1 0 : ℝ) * hδ
  have eP : (P : ℝ) = T * Complex.normSq z := by
    rw [hP, hT]; push_cast
    linear_combination -((δ 1 1 : ℝ) - δ 0 0) * hγ + ((γ 1 1 : ℝ) - γ 0 0) * hδ
  have hres : 0 ≤ ((Q ^ 2 - T * P : ℤ) : ℝ) := by
    have h' : 0 ≤ axisResultant γ δ := not_lt.1 h
    have e : axisResultant γ δ = Q ^ 2 - T * P := by
      simp only [axisResultant, hQ, hT, hP]; ring
    rw [← e]
    exact_mod_cast h'
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have hT0 : (T : ℝ) = 0 := by
    push_cast at hres
    rw [eQ, eP, hns] at hres
    have h1 : ((T : ℝ) * z.im) ^ 2 ≤ 0 := by nlinarith
    have h2 : (T : ℝ) * z.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    exact (mul_eq_zero.1 h2).resolve_right z.im_ne_zero
  rw [hT0, zero_mul] at eQ eP
  have eT' : T = 0 := by exact_mod_cast hT0
  have eQ' : Q = 0 := by exact_mod_cast eQ
  refine commute_of_axisForm (n := δ 1 0) hc fun v => ?_
  simp only [axisForm_eq]
  linear_combination (v.1 * v.2) * eT' - v.2 ^ 2 * eQ'

/-- The axis of a conjugate is the image of the axis. -/
theorem smul_mem_axisSet_conj (k γ : SL(2, ℤ)) (z : ℍ) :
    k • z ∈ axisSet (k * γ * k⁻¹) ↔ z ∈ axisSet γ := by
  set A : ℝ := ((k 0 0 : ℤ) : ℝ)
  set B : ℝ := ((k 0 1 : ℤ) : ℝ)
  set C : ℝ := ((k 1 0 : ℤ) : ℝ)
  set D : ℝ := ((k 1 1 : ℤ) : ℝ)
  have hdet : A * D - B * C = 1 := by
    simp only [A, B, C, D]; exact_mod_cast det_entries k
  have e : ∀ i j, ((k * γ * k⁻¹ : SL(2, ℤ)) i j : ℝ) =
      ((k i 0 : ℝ) * γ 0 0 + k i 1 * γ 1 0) * (!![D, -B; -C, A] : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        ((k i 0 : ℝ) * γ 0 1 + k i 1 * γ 1 1) *
          (!![D, -B; -C, A] : Matrix (Fin 2) (Fin 2) ℝ) 1 j := fun i j => by
    fin_cases j <;>
    simp [A, B, C, D, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  set N : ℝ := Complex.normSq ((C : ℂ) * z + (D : ℂ))
  have hN : N ≠ 0 := (Complex.normSq_pos.2 (denom_ne_zero k z)).ne'
  have hns : Complex.normSq (k • z : ℍ) * N = Complex.normSq ((A : ℂ) * z + (B : ℂ)) := by
    rw [coe_smul_eq, Complex.normSq_div, div_mul_cancel₀ _ hN]
  have hre : (k • z).re * N = A * C * Complex.normSq z + (A * D + B * C) * z.re + B * D := by
    rw [← UpperHalfPlane.coe_re, coe_smul_eq, Complex.div_re, ← add_div, div_mul_cancel₀ _ hN]
    simp [A, B, C, D, Complex.normSq_apply]
    ring
  have hnum : Complex.normSq ((A : ℂ) * z + (B : ℂ)) =
      A ^ 2 * Complex.normSq z + 2 * A * B * z.re + B ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have hden : N = C ^ 2 * Complex.normSq z + 2 * C * D * z.re + D ^ 2 := by
    simp [N, Complex.normSq_apply]; ring
  rw [hnum] at hns
  have key : (((k * γ * k⁻¹ : SL(2, ℤ)) 1 0 : ℝ) * Complex.normSq (k • z : ℍ) +
      (((k * γ * k⁻¹ : SL(2, ℤ)) 1 1 : ℝ) - (k * γ * k⁻¹ : SL(2, ℤ)) 0 0) * (k • z).re -
        (k * γ * k⁻¹ : SL(2, ℤ)) 0 1) * N =
      (γ 1 0 : ℝ) * Complex.normSq z + ((γ 1 1 : ℝ) - γ 0 0) * z.re - γ 0 1 := by
    rw [e, e, e, e]
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.of_apply]
    linear_combination ((C * γ 0 0 + D * γ 1 0) * D + (C * γ 0 1 + D * γ 1 1) * -C) * hns +
      (((C * γ 0 0 + D * γ 1 0) * -B + (C * γ 0 1 + D * γ 1 1) * A) -
        ((A * γ 0 0 + B * γ 1 0) * D + (A * γ 0 1 + B * γ 1 1) * -C)) * hre -
      ((A * γ 0 0 + B * γ 1 0) * -B + (A * γ 0 1 + B * γ 1 1) * A) * hden +
      ((γ 1 0 : ℝ) * Complex.normSq z + ((γ 1 1 : ℝ) - γ 0 0) * z.re - γ 0 1) *
        (A * D - B * C + 1) * hdet
  simp only [axisSet, mem_ofPred_eq]
  rw [← key, mul_eq_zero, or_iff_left hN]

/-! ### The frame of an axis -/

/-- A coordinate in which the axis is the imaginary axis and every matrix commuting with the
given one is a dilation. -/
theorem exists_axisFrame {γ : SL(2, ℤ)} (h : 2 < |γ 0 0 + γ 1 1|) :
    ∃ φ : ℍ ≃ₜ ℍ, φ '' {w | w.re = 0} = axisSet γ ∧
      ∀ k, Commute k γ → ∃ μ : {x : ℝ // 0 < x}, ∀ w, k • φ w = φ (μ • w) := by
  have hc : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast (offDiag_ne_zero h).1
  set a : ℝ := ((γ 0 0 : ℤ) : ℝ)
  set b : ℝ := ((γ 0 1 : ℤ) : ℝ)
  set c : ℝ := ((γ 1 0 : ℤ) : ℝ)
  set d : ℝ := ((γ 1 1 : ℤ) : ℝ)
  have hdet : a * d - b * c = 1 := by simp only [a, b, c, d]; exact_mod_cast det_entries γ
  obtain ⟨r, s, hrs, hsum, hprod⟩ : ∃ r s : ℝ, s < r ∧ c * (r + s) = a - d ∧ c * (r * s) = -b :=
    ⟨_, _, axisLo_lt_axisHi h, axisHi_add_axisLo h, axisHi_mul_axisLo h⟩
  have him : ∀ w : ℍ, 0 < (((r : ℂ) * w + s) / ((w : ℂ) + 1)).im := fun w => by
    have hw : (w : ℂ) + 1 ≠ 0 := fun e => w.im_ne_zero (by simpa using congrArg Complex.im e)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hw)
    simp
    nlinarith [mul_pos (sub_pos.2 hrs) w.im_pos]
  have him' : ∀ z : ℍ, 0 < (((z : ℂ) - s) / ((r : ℂ) - z)).im := fun z => by
    have hz : (r : ℂ) - z ≠ 0 := fun e => z.im_ne_zero (by simpa using congrArg Complex.im e)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hz)
    simp
    nlinarith [mul_pos (sub_pos.2 hrs) z.im_pos]
  have hne₁ : ∀ w : ℍ, (w : ℂ) + 1 ≠ 0 := fun w e =>
    w.im_ne_zero (by simpa using congrArg Complex.im e)
  have hne₂ : ∀ z : ℍ, (r : ℂ) - z ≠ 0 := fun z e =>
    z.im_ne_zero (by simpa using congrArg Complex.im e)
  have hrs' : (r : ℂ) - s ≠ 0 := by exact_mod_cast sub_ne_zero.2 hrs.ne'
  let φ : ℍ ≃ₜ ℍ :=
    { toFun := fun w => UpperHalfPlane.mk (((r : ℂ) * w + s) / ((w : ℂ) + 1)) (him w)
      invFun := fun z => UpperHalfPlane.mk (((z : ℂ) - s) / ((r : ℂ) - z)) (him' z)
      left_inv := fun w => by
        ext1
        change ((((r : ℂ) * w + s) / ((w : ℂ) + 1)) - s) /
          ((r : ℂ) - ((r : ℂ) * w + s) / ((w : ℂ) + 1)) = w
        have h1 := hne₁ w
        rw [show ((r : ℂ) * w + s) / ((w : ℂ) + 1) - s = ((r : ℂ) - s) * w / ((w : ℂ) + 1) by
            field_simp; ring,
          show (r : ℂ) - ((r : ℂ) * w + s) / ((w : ℂ) + 1) = ((r : ℂ) - s) / ((w : ℂ) + 1) by
            field_simp; ring]
        field_simp
      right_inv := fun z => by
        ext1
        change ((r : ℂ) * (((z : ℂ) - s) / ((r : ℂ) - z)) + s) /
          (((z : ℂ) - s) / ((r : ℂ) - z) + 1) = z
        have h1 := hne₂ z
        rw [show (r : ℂ) * (((z : ℂ) - s) / ((r : ℂ) - z)) + s =
            ((r : ℂ) - s) * z / ((r : ℂ) - z) by field_simp; ring,
          show ((z : ℂ) - s) / ((r : ℂ) - z) + 1 = ((r : ℂ) - s) / ((r : ℂ) - z) by
            field_simp; ring]
        field_simp
      continuous_toFun := ((continuous_const.mul UpperHalfPlane.continuous_coe).add
        continuous_const).div (UpperHalfPlane.continuous_coe.add continuous_const) hne₁
          |>.upperHalfPlaneMk him
      continuous_invFun := (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (continuous_const.sub UpperHalfPlane.continuous_coe) hne₂ |>.upperHalfPlaneMk him' }
  refine ⟨φ, ?_, fun k hk => ?_⟩
  · rw [Homeomorph.image_eq_preimage_symm]
    ext z
    simp only [mem_preimage, mem_ofPred_eq, axisSet]
    change (((z : ℂ) - s) / ((r : ℂ) - z)).re = 0 ↔ _
    rw [Complex.div_re, ← add_div, div_eq_zero_iff, or_iff_left
      (Complex.normSq_pos.2 (hne₂ z)).ne', Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      zero_sub, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    constructor <;> intro hz
    · linear_combination -c * hz + (z.re : ℝ) * hsum - hprod
    · refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left hc
      linear_combination -hz + (z.re : ℝ) * hsum - hprod
  · obtain ⟨h1, h2⟩ := entries_of_commute hk.symm
    set A : ℝ := ((k 0 0 : ℤ) : ℝ)
    set B : ℝ := ((k 0 1 : ℤ) : ℝ)
    set C : ℝ := ((k 1 0 : ℤ) : ℝ)
    set D : ℝ := ((k 1 1 : ℤ) : ℝ)
    have h1' : c * B = C * b := by
      simp only [b, c, B, C]
      exact_mod_cast (by linear_combination -h1 : γ 1 0 * k 0 1 = k 1 0 * γ 0 1)
    have h2' : c * (D - A) = C * (d - a) := by
      simp only [a, c, d, A, C, D]
      exact_mod_cast (by linear_combination -h2 :
        γ 1 0 * (k 1 1 - k 0 0) = k 1 0 * (γ 1 1 - γ 0 0))
    have hdk : A * D - B * C = 1 := by simp only [A, B, C, D]; exact_mod_cast det_entries k
    have hroot : ∀ x, c * x * x + (d - a) * x - b = 0 → A * x + B = x * (C * x + D) :=
        fun x hx => by
      refine mul_left_cancel₀ hc ?_
      linear_combination -C * hx + h1' - x * h2'
    have hr := hroot r (by linear_combination r * hsum - hprod)
    have hs := hroot s (by linear_combination s * hsum - hprod)
    have hone : (C * r + D) * (C * s + D) = 1 := by
      refine mul_left_cancel₀ hc ?_
      linear_combination C * C * hprod + C * D * hsum + C * h1' + D * h2' + c * hdk
    have hs0 : C * s + D ≠ 0 := right_ne_zero_of_mul (hone.symm ▸ one_ne_zero)
    have hμ : 0 < (C * r + D) / (C * s + D) := by
      rw [div_eq_mul_inv, show (C * s + D)⁻¹ = C * r + D from inv_eq_of_mul_eq_one_left hone]
      exact mul_self_pos.2 (left_ne_zero_of_mul (hone.symm ▸ one_ne_zero))
    refine ⟨⟨_, hμ⟩, fun w => ?_⟩
    ext1
    rw [coe_smul_eq]
    show ((A : ℂ) * ((((r : ℂ) * w + s) / ((w : ℂ) + 1))) + (B : ℂ)) /
        ((C : ℂ) * (((r : ℂ) * w + s) / ((w : ℂ) + 1)) + (D : ℂ)) =
      ((r : ℂ) * (((C * r + D) / (C * s + D) : ℝ) • (w : ℂ)) + s) /
        ((((C * r + D) / (C * s + D) : ℝ) • (w : ℂ)) + 1)
    have hr' : (A : ℂ) * r + B = r * (C * r + D) := by exact_mod_cast hr
    have hs' : (A : ℂ) * s + B = s * (C * s + D) := by exact_mod_cast hs
    have hs0' : (C : ℂ) * s + D ≠ 0 := by exact_mod_cast hs0
    have h1w := hne₁ w
    rw [show (A : ℂ) * (((r : ℂ) * w + s) / ((w : ℂ) + 1)) + B =
        ((r : ℂ) * (C * r + D) * w + s * (C * s + D)) / ((w : ℂ) + 1) by
          field_simp
          linear_combination (w : ℂ) * hr' + hs',
      show (C : ℂ) * (((r : ℂ) * w + s) / ((w : ℂ) + 1)) + D =
        ((C * r + D) * w + (C * s + D)) / ((w : ℂ) + 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1w, Complex.real_smul]
    push_cast
    rw [show (r : ℂ) * (((C : ℂ) * r + D) / (C * s + D) * w) + s =
        ((r : ℂ) * (C * r + D) * w + s * (C * s + D)) / (C * s + D) by field_simp,
      show ((C : ℂ) * r + D) / (C * s + D) * w + 1 =
        (((C : ℂ) * r + D) * w + (C * s + D)) / (C * s + D) by field_simp,
      div_div_div_cancel_right₀ hs0']

/-! ### The group -/

variable {Γ : Subgroup SL(2, ℤ)}

/-- A matrix of the group which takes one point of a simple axis to another commutes with the
matrix of the axis. -/
theorem IsSimpleHyperbolic.commute_of_mem (hΓ : IsModularSurfaceGroup Γ) {γ : SL(2, ℤ)}
    (hγ : IsSimpleHyperbolic Γ γ) {k : SL(2, ℤ)} (hk : k ∈ Γ) {z : ℍ} (hz : z ∈ axisSet γ)
    (hkz : k • z ∈ axisSet γ) : Commute k γ := by
  have hcross := hγ.2.2 k hk
  set δ := k * γ * k⁻¹ with hδ
  have hδk : δ * k = k * γ := by rw [hδ, inv_mul_cancel_right]
  have hcomm : Commute γ δ :=
    (commute_or_axesCross_of_mem_axisSet (offDiag_ne_zero hγ.2.1).1 hkz
      ((smul_mem_axisSet_conj k γ z).2 hz)).resolve_right hcross
  obtain ⟨e01, e00⟩ := entries_of_commute hcomm
  have h1 : γ 1 0 * δ 0 1 = δ 1 0 * γ 0 1 := by linear_combination -e01
  have h2 : γ 1 0 * (δ 1 1 - δ 0 0) = δ 1 0 * (γ 1 1 - γ 0 0) := by linear_combination -e00
  have htr : δ 0 0 + δ 1 1 = γ 0 0 + γ 1 1 := trace_conj k γ
  have hc := (offDiag_ne_zero hγ.2.1).1
  have hγd := det_entries γ
  have hδd := det_entries δ
  -- the two forms agree up to sign
  have hsq : (δ 1 0) * δ 1 0 = γ 1 0 * γ 1 0 := by
    have hne : (γ 0 0 + γ 1 1) ^ 2 - 4 ≠ 0 := by
      nlinarith [hγ.2.1, sq_abs (γ 0 0 + γ 1 1), abs_nonneg (γ 0 0 + γ 1 1)]
    refine mul_right_cancel₀ hne ?_
    linear_combination -(γ 1 0 * (δ 1 1 - δ 0 0) + δ 1 0 * (γ 1 1 - γ 0 0)) * h2 -
      4 * γ 1 0 * δ 1 0 * h1 + γ 1 0 * γ 1 0 * ((δ 0 0 + δ 1 1) + (γ 0 0 + γ 1 1)) * htr -
      4 * (γ 1 0 * γ 1 0 * hδd - δ 1 0 * δ 1 0 * hγd)
  rcases mul_self_eq_mul_self_iff.1 hsq with e | e
  · -- the same matrix
    rw [e] at h1 h2
    have e1 : δ 0 1 = γ 0 1 := mul_left_cancel₀ hc h1
    have e2 : δ 1 1 - δ 0 0 = γ 1 1 - γ 0 0 := mul_left_cancel₀ hc h2
    have e3 : δ = γ := by
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> omega
    rw [e3] at hδk
    exact hδk.symm
  · -- the inverse, which needs a half turn
    rw [e] at h1 h2
    have e1 : δ 0 1 = -γ 0 1 := mul_left_cancel₀ hc (by linear_combination h1)
    have e2 : δ 1 1 - δ 0 0 = -(γ 1 1 - γ 0 0) := mul_left_cancel₀ hc (by linear_combination h2)
    have h10 : δ 1 0 * k 0 0 + δ 1 1 * k 1 0 = k 1 0 * γ 0 0 + k 1 1 * γ 1 0 := by
      have h := congrArg (fun m : SL(2, ℤ) => m 1 0) hδk
      simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hd11 : δ 1 1 = γ 0 0 := by omega
    rw [e, hd11] at h10
    have h0 : γ 1 0 * (k 0 0 + k 1 1) = 0 := by linear_combination -h10
    have := hΓ.two_le_abs_trace k hk
    rw [(mul_eq_zero.1 h0).resolve_left hc, abs_zero] at this
    norm_num at this

namespace IsModularUniformization

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- A simple axis projects to a simple closed curve; it is run through once by the powers, up to
sign, of one matrix. -/
theorem exists_axisLoop (hp : IsModularUniformization Γ p) {γ : SL(2, ℤ)}
    (hγ : IsSimpleHyperbolic Γ γ) :
    ∃ (L : ℝ → ℍ) (k : SL(2, ℤ)), Continuous L ∧ k ∈ Γ ∧ Commute k γ ∧
      2 < |k 0 0 + k 1 1| ∧ (∀ t, L (t + 1) = k • L t) ∧ range L = axisSet γ ∧
      range (p ∘ L) = p '' axisSet γ ∧
      (∀ s t, p (L s) = p (L t) → ∃ n : ℤ, t = s + n) ∧
      ∀ j ∈ Γ, Commute j γ → ∃ n : ℤ, j = k ^ n ∨ j = -k ^ n := by
  have hΓ := hp.isSurfaceGroup
  obtain ⟨φ, hφ, hdil⟩ := exists_axisFrame hγ.2.1
  set ℓ : ℝ → ℍ := fun t =>
    φ ((⟨Real.exp t, Real.exp_pos t⟩ : {x : ℝ // 0 < x}) • UpperHalfPlane.I) with hℓ
  have hℓc : Continuous ℓ := φ.continuous.comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (by
    have h : Continuous fun t : ℝ => (Real.exp t : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const
    simpa [Function.comp_def] using h))
  have hℓinj : Injective ℓ := fun s t h => by
    have := congrArg UpperHalfPlane.im (φ.injective h)
    simpa using this
  have hℓr : range ℓ = axisSet γ := by
    rw [← hφ]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, by simp, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Real.log w.im, congrArg φ (UpperHalfPlane.ext (Complex.ext ?_ ?_))⟩
    · simpa using (hw : w.re = 0).symm
    · simp [Real.exp_log w.im_pos]
  have htrans : ∀ j, Commute j γ → ∃ τ, ∀ t, j • ℓ t = ℓ (t + τ) := fun j hj => by
    obtain ⟨μ, hμ⟩ := hdil j hj
    refine ⟨Real.log μ, fun t => ?_⟩
    rw [hℓ, hμ]
    refine congrArg φ ?_
    rw [← mul_smul]
    congr 1
    exact Subtype.ext (by simp [Real.exp_add, Real.exp_log μ.2, mul_comm])
  let H : AddSubgroup ℝ :=
    { carrier := {τ | ∃ j ∈ Γ, Commute j γ ∧ ∀ t, j • ℓ t = ℓ (t + τ)}
      zero_mem' := ⟨1, one_mem Γ, Commute.one_left γ, fun t => by rw [one_smul, add_zero]⟩
      add_mem' := fun {σ τ} ⟨i, hi, hic, hiτ⟩ ⟨j, hj, hjc, hjτ⟩ =>
        ⟨i * j, mul_mem hi hj, hic.mul_left hjc, fun t => by
          rw [mul_smul, hjτ, hiτ, add_assoc, add_comm τ σ]⟩
      neg_mem' := fun {τ} ⟨j, hj, hjc, hjτ⟩ =>
        ⟨j⁻¹, inv_mem hj, hjc.inv_left, fun t => by
          rw [inv_smul_eq_iff, hjτ, neg_add_cancel_right]⟩ }
  -- the translations are isolated
  obtain ⟨U, hℓU, hUinj⟩ : ∃ U ∈ 𝓝 (ℓ 0), InjOn p U := by
    obtain ⟨e, he, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph (ℓ 0)
    exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hℓc.continuousAt.preimage_mem_nhds hℓU)
  have hisol : Disjoint (H : Set ℝ) (Ioo 0 ε) := by
    refine disjoint_left.2 fun τ hτH hτ => ?_
    obtain ⟨j, hj, -, hjτ⟩ : ∃ j ∈ Γ, Commute j γ ∧ ∀ t, j • ℓ t = ℓ (t + τ) := hτH
    have h1 : p (ℓ τ) = p (ℓ 0) := by
      rw [hp.eq_iff]
      exact ⟨j⁻¹, inv_mem hj, by rw [inv_smul_eq_iff, hjτ, zero_add]⟩
    have h2 := hℓinj (hUinj (hεU (by simp [abs_of_pos hτ.1, hτ.2]))
      (hεU (Metric.mem_ball_self hε)) h1)
    exact hτ.1.ne' h2
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hisol
  have hgen : ∀ τ ∈ H, ∃ n : ℤ, τ = n * b := fun τ hτ => by
    rw [hb, AddSubgroup.mem_closure_singleton] at hτ
    obtain ⟨n, rfl⟩ := hτ
    exact ⟨n, zsmul_eq_mul b n⟩
  obtain ⟨k, hkΓ, hkγ, hkb⟩ : b ∈ H := hb ▸ AddSubgroup.mem_closure_of_mem rfl
  have hb0 : b ≠ 0 := by
    rintro rfl
    obtain ⟨τ, hτ⟩ := htrans γ (Commute.refl γ)
    obtain ⟨n, rfl⟩ := hgen τ ⟨γ, hγ.1, Commute.refl γ, hτ⟩
    have h2 := hγ.2.1
    rcases hΓ.eq_one_or_neg_one_of_smul_eq hγ.1 (z := ℓ 0) (by simpa using hτ 0) with e | e <;>
      simp [e] at h2
  have hk2 : 2 < |k 0 0 + k 1 1| := hyperbolic_of_commute hγ.2.1 hkγ.symm <| by
    have hmove : k • ℓ 0 ≠ ℓ 0 := fun e => hb0 (by simpa using hℓinj ((hkb 0).symm.trans e))
    exact ⟨fun e => hmove (by rw [e, one_smul]),
      fun e => hmove (by rw [e, neg_modular_smul, one_smul])⟩
  have hpow : ∀ (n : ℤ) t, (k ^ n) • ℓ t = ℓ (t + n * b) := fun n => by
    induction n with
    | zero => simp
    | succ i ih =>
      intro t
      rw [zpow_add_one, mul_smul, hkb, ih]
      push_cast
      ring_nf
    | pred i ih =>
      intro t
      have h1 : k⁻¹ • ℓ t = ℓ (t - b) := by rw [inv_smul_eq_iff, hkb, sub_add_cancel]
      rw [zpow_sub_one, mul_smul, h1, ih]
      push_cast
      ring_nf
  refine ⟨fun t => ℓ (t * b), k, hℓc.comp (continuous_id.mul continuous_const), hkΓ, hkγ, hk2,
    fun t => by rw [hkb]; ring_nf, ?_, ?_, fun s t hst => ?_, fun j hj hjγ => ?_⟩
  · rw [← hℓr]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, rfl⟩) (range_subset_iff.2 fun t => ?_)
    exact ⟨t / b, by simp only [div_mul_cancel₀ t hb0]⟩
  · rw [range_comp, ← hℓr]
    congr 1
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, rfl⟩) (range_subset_iff.2 fun t => ?_)
    exact ⟨t / b, by simp only [div_mul_cancel₀ t hb0]⟩
  · obtain ⟨j, hj, hjst⟩ := (hp.eq_iff _ _).1 hst
    have hc := hγ.commute_of_mem hΓ hj (hℓr ▸ mem_range_self (s * b))
      (hjst ▸ hℓr ▸ mem_range_self (t * b))
    obtain ⟨τ, hτ⟩ := htrans j hc
    obtain ⟨n, rfl⟩ := hgen τ ⟨j, hj, hc, hτ⟩
    exact ⟨n, mul_right_cancel₀ hb0 (by rw [add_mul]; exact (hℓinj ((hτ _).symm.trans hjst)).symm)⟩
  · obtain ⟨τ, hτ⟩ := htrans j hjγ
    obtain ⟨n, rfl⟩ := hgen τ ⟨j, hj, hjγ, hτ⟩
    refine ⟨n, ?_⟩
    rcases hΓ.eq_one_or_neg_one_of_smul_eq (mul_mem (inv_mem (Subgroup.zpow_mem _ hkΓ n)) hj)
      (z := ℓ 0) (by rw [mul_smul, hτ, inv_smul_eq_iff, hpow]) with e | e
    · exact .inl (inv_mul_eq_one.1 e).symm
    · exact .inr (by rw [inv_mul_eq_iff_eq_mul] at e; rw [e]; simp)

/-- Periodic curves with one hyperbolic deck matrix project to freely homotopic curves. -/
theorem loopHomotopic_of_equivariant (hp : IsModularUniformization Γ p) {k : SL(2, ℤ)}
    (hk : k ∈ Γ) (hk2 : 2 < |k 0 0 + k 1 1|) {G G' : ℝ → ℍ} (hG : Continuous G)
    (hG' : Continuous G') (hGk : ∀ t, G (t + 1) = k • G t) (hG'k : ∀ t, G' (t + 1) = k • G' t) :
    LoopHomotopic (p ∘ G) (p ∘ G') := by
  obtain ⟨φ, -, hdil⟩ := exists_axisFrame hk2
  obtain ⟨μ, hμ⟩ := hdil k (Commute.refl k)
  set c : ℝ → ℝ := fun u => max 0 (min u 1)
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have him : ∀ x : ℝ × ℝ, 0 < ((1 - (c x.1 : ℂ)) * (φ.symm (G x.2) : ℂ) +
      (c x.1 : ℂ) * (φ.symm (G' x.2) : ℂ)).im := fun x => by
    simp
    rcases (hc x.1).2.eq_or_lt with h | h
    · rw [h]; simpa using (φ.symm (G' x.2)).im_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (φ.symm (G x.2)).im_pos)
        (mul_nonneg (hc x.1).1 (φ.symm (G' x.2)).im_pos.le)
  set K : ℝ × ℝ → ℍ := fun x => φ (UpperHalfPlane.mk _ (him x))
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hKc : Continuous K := by
    refine φ.continuous.comp (Continuous.upperHalfPlaneMk ?_ him)
    have h1 : Continuous fun x : ℝ × ℝ => ((c x.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hcc.comp continuous_fst)
    exact ((continuous_const.sub h1).mul (UpperHalfPlane.continuous_coe.comp
      (φ.symm.continuous.comp (hG.comp continuous_snd)))).add (h1.mul
        (UpperHalfPlane.continuous_coe.comp (φ.symm.continuous.comp (hG'.comp continuous_snd))))
  have hK1 : ∀ u t, K (u, t + 1) = k • K (u, t) := fun u t => by
    have hs : ∀ z : ℍ, φ.symm (k • z) = μ • φ.symm z := fun z => by
      rw [φ.symm_apply_eq, ← hμ, φ.apply_symm_apply]
    simp only [K, hμ]
    refine congrArg φ (UpperHalfPlane.ext ?_)
    simp only [UpperHalfPlane.coe_pos_real_smul, hGk, hG'k, hs,
      Complex.real_smul]
    ring
  refine ⟨p ∘ K, hp.isCoveringMap.continuous.comp hKc, fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · refine congrArg p ((congrArg φ (UpperHalfPlane.ext ?_)).trans (φ.apply_symm_apply _))
    simp [c]
  · refine congrArg p ((congrArg φ (UpperHalfPlane.ext ?_)).trans (φ.apply_symm_apply _))
    simp [c]
  · exact ((hp.eq_iff _ _).2 ⟨k, hk, (hK1 u t).symm⟩).symm

/-- A periodic curve whose deck matrix moves points is not freely homotopic to a constant. -/
theorem not_loopHomotopic_const (hp : IsModularUniformization Γ p) {k : SL(2, ℤ)} (hk : k ∈ Γ)
    (hk1 : k ≠ 1) (hk1' : k ≠ -1) {G : ℝ → ℍ} (hG : Continuous G)
    (hGk : ∀ t, G (t + 1) = k • G t) (x : S) : ¬ LoopHomotopic (p ∘ G) fun _ => x := by
  rintro ⟨H, hH, h0, h1, hper⟩
  let H' : C(unitInterval × ℝ, S) := ⟨fun q => H (q.1, q.2),
    hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hH'0 : ∀ t, H' (0, t) = p (G t) := fun t => h0 t
  set K := hp.isCoveringMap.liftHomotopy H' ⟨G, hG⟩ hH'0
  have hpK : ∀ q, p (K q) = H' q :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts H' ⟨G, hG⟩ hH'0)
  let K' : C(unitInterval × ℝ, ℍ) := ⟨fun q => k⁻¹ • K (q.1, q.2 + 1),
    (continuous_modular_smul k⁻¹).comp (K.continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const)))⟩
  have hK' : K' = K := (hp.isCoveringMap.eq_liftHomotopy_iff' (H := H') (f := ⟨G, hG⟩) hH'0 K').2
    ⟨funext fun q => by
      change p (k⁻¹ • K (q.1, q.2 + 1)) = H (q.1, q.2)
      rw [← hper q.1 q.2,
        show p (k⁻¹ • K (q.1, q.2 + 1)) = p (K (q.1, q.2 + 1)) from
          ((hp.eq_iff _ _).2 ⟨k⁻¹, inv_mem hk, rfl⟩).symm, hpK]
      rfl,
    fun t => by
      change k⁻¹ • K (0, t + 1) = G t
      rw [show K (0, t + 1) = G (t + 1) from
        hp.isCoveringMap.liftHomotopy_zero H' ⟨G, hG⟩ hH'0 _, hGk, inv_smul_smul]⟩
  have hconst : ∀ t, K (1, t) = K (1, 0) := fun t =>
    hp.isCoveringMap.const_of_comp (g := fun t => K (1, t))
      (K.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a b => ((hpK (1, a)).trans (h1 a)).trans ((hpK (1, b)).trans (h1 b)).symm) t 0
  have hfix : k⁻¹ • K (1, 0) = K (1, 0) := by
    have := DFunLike.congr_fun hK' (1, 0)
    change k⁻¹ • K (1, 0 + 1) = K (1, 0) at this
    rwa [hconst] at this
  rcases hp.isSurfaceGroup.eq_one_or_neg_one_of_smul_eq (inv_mem hk) hfix with e | e
  · exact hk1 (inv_eq_one.1 e)
  · exact hk1' (by rw [← inv_inv k, e, inv_eq_iff_mul_eq_one, neg_mul_neg, one_mul])

/-- Axes of which no translates cross or coincide project to disjoint curves. -/
theorem disjoint_image_axisSet (hp : IsModularUniformization Γ p) {γ δ : SL(2, ℤ)}
    (hγ : 2 < |γ 0 0 + γ 1 1|)
    (h : ∀ k ∈ Γ, ¬ AxesCross (k * γ * k⁻¹) δ ∧ ¬ Commute (k * γ * k⁻¹) δ) :
    Disjoint (p '' axisSet γ) (p '' axisSet δ) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨k, hk, hkz⟩ := (hp.eq_iff _ _).1 hwz.symm
  rcases commute_or_axesCross_of_mem_axisSet (offDiag_ne_zero (by rwa [trace_conj])).1
    ((smul_mem_axisSet_conj k γ z).2 hz)
    (hkz.symm ▸ hw) with h' | h'
  · exact (h k hk).2 h'
  · exact (h k hk).1 h'

end IsModularUniformization

end Surface
