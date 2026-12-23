import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Pairings
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deformed figure-eight tetrahedra of any shape

Riley's pair of a meridian eigenvalue `m` and a root `u` of `u² - k u + k`, `k = 3 - m² - m⁻²`,
gives four face pairings and null vectors for the cusps of the two tetrahedra, which the pairings
match up to scalar factors. The shapes of the tetrahedra are `w = 2 - m² - u` and `z` with
`z (1 - w) = m²`; the pair is positive when both lie in the upper half plane, and every solution
of `z (z - 1) w (w - 1) = 1` arises in this way.

## Main definitions

* `Canon.UpperHalfSpace3.FigureEight.Parameters`, with `IsRiley` and `IsPositive`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsRiley.pairing_mulVec`: the pairings match faces.
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsRiley.shift_pairingPerm`: the logarithms of the
  squared factors are differences of antisymmetric shifts on the edges.
* `Canon.UpperHalfSpace3.FigureEight.Parameters.exists_isPositive`: positive shapes give a pair.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt

/-- A meridian eigenvalue with a value of Riley's parameter. -/
structure Parameters where
  /-- The eigenvalue of the meridians. -/
  eigen : ℂ
  /-- Riley's parameter. -/
  root : ℂ

namespace Parameters

variable (P : Parameters)

/-- The coefficient `3 - m² - m⁻²` of Riley's equation. -/
def coefficient : ℂ := 3 - P.eigen ^ 2 - P.eigen⁻¹ ^ 2

/-- Riley's equation, with neither number zero. -/
structure IsRiley : Prop where
  eigen_ne_zero : P.eigen ≠ 0
  root_ne_zero : P.root ≠ 0
  root_sq : P.root ^ 2 - P.coefficient * P.root + P.coefficient = 0

/-- The shape `2 - m² - u` of the second tetrahedron. -/
def secondShape : ℂ := 2 - P.eigen ^ 2 - P.root

/-- The shape of the first tetrahedron. -/
def firstShape : ℂ := P.eigen ^ 2 / (1 - P.secondShape)

/-- The number `2 - m⁻² - u`, which occurs in the factors. -/
def corner : ℂ := 2 - P.eigen⁻¹ ^ 2 - P.root

/-- The image of the first meridian; the identity if the eigenvalue is zero. -/
def meridianMatrix : SL(2, ℂ) :=
  if h : P.eigen = 0 then 1 else ⟨!![P.eigen, 1; 0, P.eigen⁻¹], by simp [Matrix.det_fin_two, h]⟩

/-- The image of the second meridian; the identity if the eigenvalue is zero. -/
def secondMeridianMatrix : SL(2, ℂ) :=
  if h : P.eigen = 0 then 1
  else ⟨!![P.eigen, 0; P.root, P.eigen⁻¹], by simp [Matrix.det_fin_two, h]⟩

/-- The images of the four face pairings, indexed by the faces of the first tetrahedron. -/
def pairing : Fin 4 → SL(2, ℂ) :=
  ![P.secondMeridianMatrix * P.meridianMatrix⁻¹ * P.secondMeridianMatrix⁻¹,
    P.meridianMatrix⁻¹, 1, P.secondMeridianMatrix * P.meridianMatrix⁻¹]

/-- The deformed position of the cusp `0`: the other fixed point of the second meridian. -/
def originImage : ℂ := (P.eigen - P.eigen⁻¹) / P.root

/-- The null vectors of the cusps of the two tetrahedra. -/
def cusp : Fin 2 → Fin 4 → Fin 2 → ℂ :=
  ![![![1, 0], ![P.originImage, 1], ![P.eigen ^ 2 * P.originImage + P.eigen, 1],
      ![P.eigen / P.root, 1]],
    ![![1, 0], ![P.originImage, 1], ![P.eigen / P.root, 1],
      ![(1 - P.root) / (P.eigen * P.root), 1]]]

/-- The scalar by which a pairing stretches the null vector of a cusp; `1` off the face. -/
def factor : Fin 4 → Fin 4 → ℂ :=
  ![![1, P.corner / P.eigen, P.eigen ^ 2 * (P.eigen ^ 2 + P.root - 2) / P.root, P.eigen⁻¹],
    ![P.eigen⁻¹, 1, P.eigen, P.eigen],
    ![1, 1, 1, 1],
    ![P.root / P.eigen, P.corner, P.eigen ^ 2, 1]]

/-- The logarithm of the squared absolute value of a factor. -/
def logFactor (f q : Fin 4) : ℝ := Real.log (Complex.normSq (P.factor f q))

/-- The logarithmic shift of the weight of the cusp `q` against that of `r` in each tetrahedron. -/
def shift : Fin 2 → Fin 4 → Fin 4 → ℝ :=
  let a := Real.log (Complex.normSq P.eigen)
  let s := Real.log (Complex.normSq P.root)
  let p := Real.log (Complex.normSq P.corner)
  let q := Real.log (Complex.normSq P.secondShape)
  ![![![0, -s, 2 * a - s, 3 * a - s - p + q], ![s, 0, 2 * a, a],
      ![s - 2 * a, -(2 * a), 0, -p], ![s + p - q - 3 * a, -a, p, 0]],
    ![![0, -s, 3 * a - s - p + q, a - s - p + q], ![s, 0, a, -p],
      ![s + p - q - 3 * a, -a, 0, -a - p], ![s + p - q - a, p, a + p, 0]]]

/-- The shifts are antisymmetric. -/
theorem shift_neg (i : Fin 2) (k l : Fin 4) : P.shift i l k = -P.shift i k l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [shift] <;> ring

namespace IsRiley

variable {P} (hP : P.IsRiley)
include hP

/-- The entries of the first meridian's image. -/
theorem coe_meridianMatrix :
    (P.meridianMatrix : Matrix (Fin 2) (Fin 2) ℂ) = !![P.eigen, 1; 0, P.eigen⁻¹] := by
  simp [meridianMatrix, hP.eigen_ne_zero]

/-- The entries of the second meridian's image. -/
theorem coe_secondMeridianMatrix :
    (P.secondMeridianMatrix : Matrix (Fin 2) (Fin 2) ℂ) =
      !![P.eigen, 0; P.root, P.eigen⁻¹] := by
  simp [secondMeridianMatrix, hP.eigen_ne_zero]

/-- The product of the two corner numbers. -/
theorem secondShape_mul_corner : P.secondShape * P.corner = P.coefficient / P.root ^ 2 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  simp only [secondShape, corner, coefficient] at hr ⊢
  field_simp at hr ⊢
  grind

/-- Riley's coefficient is not zero. -/
theorem coefficient_ne_zero : P.coefficient ≠ 0 := fun h =>
  hP.root_ne_zero (sq_eq_zero_iff.1 (by simpa [h] using hP.root_sq))

/-- The second shape is not zero. -/
theorem secondShape_ne_zero : P.secondShape ≠ 0 := fun h =>
  div_ne_zero hP.coefficient_ne_zero (pow_ne_zero _ hP.root_ne_zero)
    (hP.secondShape_mul_corner.symm.trans (by simp [h]))

/-- The corner number is not zero. -/
theorem corner_ne_zero : P.corner ≠ 0 := fun h =>
  div_ne_zero hP.coefficient_ne_zero (pow_ne_zero _ hP.root_ne_zero)
    (hP.secondShape_mul_corner.symm.trans (by simp [h]))

/-- The factors are not zero. -/
theorem factor_ne_zero (f q : Fin 4) : P.factor f q ≠ 0 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hc := hP.corner_ne_zero
  have h2 : P.eigen ^ 2 + P.root - 2 ≠ 0 := fun h => hP.secondShape_ne_zero (by
    rw [secondShape]; linear_combination -h)
  fin_cases f <;> fin_cases q <;> simp [factor, hm, hu, hc, h2]

/-- Each pairing takes the cusps of its face to those of the other tetrahedron, up to factors. -/
theorem pairing_mulVec (f q : Fin 4) (hq : q ≠ f) :
    (P.pairing f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ P.cusp 0 q =
      P.factor f q • P.cusp 1 (pairingPerm f q) := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  rw [coefficient] at hr
  fin_cases f <;> fin_cases q <;> first | exact absurd rfl hq | skip
  all_goals
    ext i
    fin_cases i <;>
      simp [pairing, pairingPerm, factor, cusp, originImage, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, hP.coe_meridianMatrix, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, hP.coe_secondMeridianMatrix, corner] <;>
      (try field_simp) <;> grind

/-- The shifts of the two tetrahedra match along every face up to the factors of the pairing. -/
theorem shift_pairingPerm (f q r : Fin 4) (hq : q ≠ f) (hr : r ≠ f) :
    P.shift 1 (pairingPerm f q) (pairingPerm f r) =
      P.shift 0 q r + P.logFactor f q - P.logFactor f r := by
  have hm : Complex.normSq P.eigen ≠ 0 := (Complex.normSq_pos.2 hP.eigen_ne_zero).ne'
  have hu : Complex.normSq P.root ≠ 0 := (Complex.normSq_pos.2 hP.root_ne_zero).ne'
  have hc : Complex.normSq P.corner ≠ 0 := (Complex.normSq_pos.2 hP.corner_ne_zero).ne'
  have hw : Complex.normSq P.secondShape ≠ 0 :=
    (Complex.normSq_pos.2 hP.secondShape_ne_zero).ne'
  have h2 : Complex.normSq (P.eigen ^ 2 + P.root - 2) = Complex.normSq P.secondShape := by
    rw [← Complex.normSq_neg, secondShape]; congr 1; ring
  fin_cases f <;> fin_cases q <;> (try exact absurd rfl hq) <;>
    fin_cases r <;> (try exact absurd rfl hr) <;>
    simp [shift, pairingPerm, logFactor, factor, map_mul, map_div₀, map_pow, map_inv₀, h2,
      Real.log_mul, Real.log_div, Real.log_inv, Real.log_pow, hm, hu, hc, hw] <;> ring

/-- Riley's relation between the meridians. -/
theorem riley_relation :
    P.meridianMatrix * P.secondMeridianMatrix * P.meridianMatrix⁻¹ *
        P.secondMeridianMatrix⁻¹ * P.meridianMatrix =
      P.secondMeridianMatrix * P.meridianMatrix⁻¹ * P.secondMeridianMatrix⁻¹ *
        P.meridianMatrix * P.secondMeridianMatrix := by
  have hm := hP.eigen_ne_zero
  have hr := hP.root_sq
  rw [coefficient] at hr
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      hP.coe_meridianMatrix, hP.coe_secondMeridianMatrix, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    grind

/-- The number `1 - k + u` is `-k / u²`, so not zero. -/
theorem one_sub_coefficient_add_root_ne_zero : (1 : ℂ) - P.coefficient + P.root ≠ 0 := fun h => by
  refine div_ne_zero hP.coefficient_ne_zero (pow_ne_zero 2 hP.root_ne_zero) ?_
  have := hP.root_sq
  have hu := hP.root_ne_zero
  field_simp
  grind

/-- Any two cusps of a tetrahedron are distinct. -/
theorem cusp_independent (i : Fin 2) {k l : Fin 4} (hkl : k ≠ l) :
    P.cusp i k 0 * P.cusp i l 1 ≠ P.cusp i k 1 * P.cusp i l 0 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  have h1 := hP.one_sub_coefficient_add_root_ne_zero
  have h2 := hP.secondShape_ne_zero
  have h3 := hP.corner_ne_zero
  rw [secondShape] at h2
  rw [corner] at h3
  rw [coefficient] at hr h1
  intro h
  revert hkl h
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [cusp, originImage] <;> (try intro h) <;> field_simp at * <;> grind

end IsRiley

/-- Both tetrahedra are positively oriented. -/
structure IsPositive : Prop extends P.IsRiley where
  im_firstShape_pos : 0 < P.firstShape.im
  im_secondShape_pos : 0 < P.secondShape.im

/-- The shapes of a positive pair fit round the edges. -/
theorem IsPositive.shape_equation {P : Parameters} (hP : P.IsPositive) :
    P.firstShape * (P.firstShape - 1) * (P.secondShape * (P.secondShape - 1)) = 1 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  have h1 : 1 - P.secondShape ≠ 0 := fun h => hP.im_secondShape_pos.ne' (by
    rw [← sub_eq_zero.1 h, Complex.one_im])
  simp only [coefficient] at hr
  rw [firstShape]
  field_simp
  rw [secondShape]
  field_simp at hr
  grind

/-- Positive shapes which fit round the edges give a positive pair. -/
theorem exists_isPositive {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * (z - 1) * (w * (w - 1)) = 1) :
    ∃ P : Parameters, P.IsPositive ∧ P.firstShape = z ∧ P.secondShape = w ∧
      P.eigen ^ 2 = z * (1 - w) := by
  have hz0 : z ≠ 0 := fun e => hz.ne' (by simp [e])
  have hz1 : 1 - z ≠ 0 := fun e => hz.ne' (by rw [← sub_eq_zero.1 e, Complex.one_im])
  have hw1 : 1 - w ≠ 0 := fun e => hw.ne' (by rw [← sub_eq_zero.1 e, Complex.one_im])
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (z * (1 - w)) two_pos
  have hm0 : m ≠ 0 := fun e => mul_ne_zero hz0 hw1 (by rw [← hm, e]; simp)
  set P : Parameters := ⟨m, 2 - m ^ 2 - w⟩ with hPdef
  have hw' : P.secondShape = w := by simp [hPdef, secondShape]
  have hz' : P.firstShape = z := by
    rw [firstShape, hw', hm]
    exact mul_div_cancel_right₀ z hw1
  have hu : P.root ≠ 0 := fun e => by
    have e' : 2 - z * (1 - w) - w = 0 := by simpa [hPdef, hm] using e
    -- then the two shapes are `z` and `(2 - z) / (1 - z)`, and the equation makes `z` real
    have h' : z * (2 - z) = -(1 - z) := by
      have : w * (1 - z) = 2 - z := by linear_combination -e'
      have hw'' : (1 - w) * (1 - z) = -1 := by linear_combination -this
      linear_combination -(1 - z) * h + (1 - z) * z * w * hw'' - z * this
    have him := congrArg Complex.im h'
    have hre := congrArg Complex.re h'
    simp at him hre
    have hx : z.re = 3 / 2 := by nlinarith
    nlinarith
  have hR : P.IsRiley := by
    refine ⟨hm0, hu, ?_⟩
    simp only [hPdef, coefficient, inv_pow, hm]
    field_simp
    grind
  exact ⟨P, ⟨hR, hz' ▸ hz, hw' ▸ hw⟩, hz', hw', hm⟩

end Parameters

end Canon.UpperHalfSpace3.FigureEight

end
