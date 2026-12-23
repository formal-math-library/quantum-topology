import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.RCLike.Sqrt

/-!
# Feet frames of pairs of matrices

A pair of pants in a hyperbolic 3-manifold is a pair `(a, b)` of matrices of `SL(2, ℂ)`, its
cuffs having the negated traces `u₁ = -tr a`, `u₂ = -tr b`, `u₃ = -tr (a b)`. This file attaches
to such a pair a *foot frame*: a matrix `h`, unique up to sign, with `h⁻¹ a h` diagonal and
`h⁻¹ b h` of the form `!![p, q; -q, r]` for one chosen root `q`. It is the frame at the foot of
the seam from the axis of `a` to the axis of `b`. The two moves `(a, b) ↦ (a, (a b)⁻¹)` (half
way round the cuff) and `(a, b) ↦ (b, a)` (across the seam), and the reversal
`(a, b) ↦ (a⁻¹, b⁻¹)`, change the frame by explicit matrices.

## Main results

* `Hyperbolic.GoodPants.exists_isFrame`, `Hyperbolic.GoodPants.IsFrame.eq_or_eq_neg`: existence
  and uniqueness of the foot frame.
* `Hyperbolic.GoodPants.IsFrame.halfTurn`, `Hyperbolic.GoodPants.IsFrame.seam`,
  `Hyperbolic.GoodPants.IsFrame.reverse`: the frames of the three new pairs.
-/

open Complex Matrix MatrixGroups

noncomputable section

namespace Hyperbolic.GoodPants

/-- The translation by the complex distance `z` along the axis from `0` to `∞`. -/
def axisShift (z : ℂ) : SL(2, ℂ) :=
  ⟨!![exp (z / 2), 0; 0, exp (-(z / 2))], by simp [det_fin_two, ← Complex.exp_add]⟩

/-- The translation by the complex distance `w` along the axis from `-1` to `1`. -/
def seamShift (w : ℂ) : SL(2, ℂ) :=
  ⟨!![cosh (w / 2), sinh (w / 2); sinh (w / 2), cosh (w / 2)], by
    simpa [det_fin_two, sq] using cosh_sq_sub_sinh_sq (w / 2)⟩

/-- The half turn about the axis from `i` to `-i`. -/
def flip : SL(2, ℂ) :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

/-- The matrix of an axis translation. -/
theorem coe_axisShift (z : ℂ) :
    (axisShift z).1 = !![exp (z / 2), 0; 0, exp (-(z / 2))] := rfl

/-- The matrix of a seam translation. -/
theorem coe_seamShift (w : ℂ) :
    (seamShift w).1 = !![cosh (w / 2), sinh (w / 2); sinh (w / 2), cosh (w / 2)] := rfl

/-- The matrix of the flip. -/
theorem coe_flip : flip.1 = !![0, 1; -1, 0] := rfl

/-- The negated trace of a matrix of `SL(2, ℂ)`. -/
def negTrace (g : SL(2, ℂ)) : ℂ := -(g.1 0 0 + g.1 1 1)

/-- The root of `λ + λ⁻¹ = u` which is near `u` for large `u`. -/
def eigen (u : ℂ) : ℂ := u * (1 + (1 - 4 / u ^ 2).sqrt) / 2

/-- The symmetric polynomial of the three negated traces which is `-4` times the determinant
governing the right-angled hexagon. -/
def markov (u₁ u₂ u₃ : ℂ) : ℂ := u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₁ * u₂ * u₃ - 4

/-- The off-diagonal entry of the second matrix in the foot frame. -/
def offDiag (u₁ u₂ u₃ : ℂ) : ℂ :=
  -(markov u₁ u₂ u₃).sqrt / (eigen u₁ - (eigen u₁)⁻¹)

/-- Negated traces for which all six feet frames are defined. -/
structure IsGood (u₁ u₂ u₃ : ℂ) : Prop where
  ne_zero₁ : u₁ ≠ 0
  ne_zero₂ : u₂ ≠ 0
  ne_zero₃ : u₃ ≠ 0
  sq_ne₁ : u₁ ^ 2 ≠ 4
  sq_ne₂ : u₂ ^ 2 ≠ 4
  sq_ne₃ : u₃ ^ 2 ≠ 4
  markov_ne : markov u₁ u₂ u₃ ≠ 0

/-- `h` is a foot frame of the pair `(a, b)`. -/
structure IsFrame (a b h : SL(2, ℂ)) : Prop where
  diag : (h⁻¹ * a * h).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]
  upper : (h⁻¹ * b * h).1 0 1 = offDiag (negTrace a) (negTrace b) (negTrace (a * b))
  lower : (h⁻¹ * b * h).1 1 0 = -offDiag (negTrace a) (negTrace b) (negTrace (a * b))

variable {a b h h' g : SL(2, ℂ)} {u u₁ u₂ u₃ : ℂ}

/-- The square of the chosen square root is the number. -/
theorem sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  simp [Complex.sqrt]

/-- The chosen square root of a nonzero number is nonzero. -/
theorem sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : z.sqrt ≠ 0 := fun h =>
  hz (by rw [← sqrt_sq z, h]; simp)

/-- `eigen u` is a root of `λ² - u λ + 1`. -/
theorem eigen_root (hu : u ≠ 0) : eigen u ^ 2 - u * eigen u + 1 = 0 := by
  have h := sqrt_sq (1 - 4 / u ^ 2)
  have h' : u ^ 2 * (1 - 4 / u ^ 2).sqrt ^ 2 = u ^ 2 - 4 := by
    rw [h]; field_simp
  unfold eigen
  linear_combination h' / 4

/-- `eigen u` is nonzero. -/
theorem eigen_ne_zero (hu : u ≠ 0) : eigen u ≠ 0 := fun h => by
  simpa [h] using eigen_root hu

/-- `eigen u` and its inverse sum to `u`. -/
theorem eigen_add_inv (hu : u ≠ 0) : eigen u + (eigen u)⁻¹ = u := by
  have h := eigen_root hu
  have h0 := eigen_ne_zero hu
  field_simp
  linear_combination h

/-- The difference of the two roots squares to `u² - 4`. -/
theorem eigen_sub_inv_sq (hu : u ≠ 0) : (eigen u - (eigen u)⁻¹) ^ 2 = u ^ 2 - 4 := by
  have h := eigen_add_inv hu
  have h0 := mul_inv_cancel₀ (eigen_ne_zero hu)
  linear_combination (eigen u + (eigen u)⁻¹ + u) * h - 4 * h0

/-- The two roots differ when `u² ≠ 4`. -/
theorem eigen_sub_inv_ne_zero (hu : u ≠ 0) (hu' : u ^ 2 ≠ 4) :
    eigen u - (eigen u)⁻¹ ≠ 0 := fun h => by
  apply hu'
  have := eigen_sub_inv_sq hu
  rw [h] at this
  linear_combination -this

/-- Interchanging the second and third arguments fixes `markov`. -/
theorem markov_comm₂₃ (u₁ u₂ u₃ : ℂ) : markov u₁ u₃ u₂ = markov u₁ u₂ u₃ := by
  unfold markov; ring

/-- Interchanging the first two arguments fixes `markov`. -/
theorem markov_comm₁₂ (u₁ u₂ u₃ : ℂ) : markov u₂ u₁ u₃ = markov u₁ u₂ u₃ := by
  unfold markov; ring

/-- Interchanging the second and third arguments fixes `offDiag`. -/
theorem offDiag_comm₂₃ (u₁ u₂ u₃ : ℂ) : offDiag u₁ u₃ u₂ = offDiag u₁ u₂ u₃ := by
  rw [offDiag, offDiag, markov_comm₂₃]

/-- Good traces stay good when the first two are interchanged. -/
theorem IsGood.comm₁₂ (h : IsGood u₁ u₂ u₃) : IsGood u₂ u₁ u₃ :=
  ⟨h.2, h.1, h.3, h.5, h.4, h.6, by rw [markov_comm₁₂]; exact h.7⟩

/-- The off-diagonal entry is nonzero for good traces. -/
theorem IsGood.offDiag_ne_zero (h : IsGood u₁ u₂ u₃) : offDiag u₁ u₂ u₃ ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (sqrt_ne_zero h.markov_ne))
    (eigen_sub_inv_ne_zero h.ne_zero₁ h.sq_ne₁)

/-- The square of the off-diagonal entry. -/
theorem IsGood.offDiag_sq (h : IsGood u₁ u₂ u₃) :
    offDiag u₁ u₂ u₃ ^ 2 * (u₁ ^ 2 - 4) = markov u₁ u₂ u₃ := by
  rw [offDiag, div_pow, neg_sq, sqrt_sq, ← eigen_sub_inv_sq h.ne_zero₁,
    div_mul_cancel₀ _ (pow_ne_zero _ (eigen_sub_inv_ne_zero h.ne_zero₁ h.sq_ne₁))]

/-- The negated trace of a conjugate. -/
theorem negTrace_conj (g a : SL(2, ℂ)) : negTrace (g * a * g⁻¹) = negTrace a := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two, g.2]
  simp only [negTrace, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  linear_combination (-(a.1 0 0 + a.1 1 1)) * hd

/-- The negated trace of a product does not depend on the order. -/
theorem negTrace_mul_comm (a b : SL(2, ℂ)) : negTrace (a * b) = negTrace (b * a) := by
  simp only [negTrace, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A matrix and its inverse have the same negated trace. -/
theorem negTrace_inv (a : SL(2, ℂ)) : negTrace a⁻¹ = negTrace a := by
  simp [negTrace, SpecialLinearGroup.coe_inv, adjugate_fin_two, add_comm]

/-- Inverse-conjugation preserves the negated trace. -/
theorem negTrace_conj' (g a : SL(2, ℂ)) : negTrace (g⁻¹ * a * g) = negTrace a := by
  simpa using negTrace_conj g⁻¹ a

/-- In a foot frame the diagonal entries of the second matrix are fixed by the traces. -/
theorem IsFrame.diagonal_entries (hh : IsFrame a b h) :
    (h⁻¹ * b * h).1 0 0 * (eigen (negTrace a) - (eigen (negTrace a))⁻¹) =
        negTrace (a * b) + (eigen (negTrace a))⁻¹ * negTrace b ∧
      (h⁻¹ * b * h).1 1 1 * (eigen (negTrace a) - (eigen (negTrace a))⁻¹) =
        -(negTrace (a * b) + eigen (negTrace a) * negTrace b) := by
  have h2 : negTrace (h⁻¹ * b * h) = negTrace b := negTrace_conj' h b
  have h3 : negTrace ((h⁻¹ * a * h) * (h⁻¹ * b * h)) = negTrace (a * b) := by
    rw [show (h⁻¹ * a * h) * (h⁻¹ * b * h) = h⁻¹ * (a * b) * h by group, negTrace_conj']
  rw [negTrace] at h2 h3
  rw [SpecialLinearGroup.coe_mul (h⁻¹ * a * h), hh.diag] at h3
  generalize h⁻¹ * b * h = X at h2 h3 ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h3
  set l := eigen (negTrace a)
  exact ⟨by linear_combination h3 + l⁻¹ * h2, by linear_combination -h3 - l * h2⟩

/-- A matrix of `SL(2, ℂ)` commuting with a diagonal matrix of distinct entries is diagonal. -/
theorem eq_axisShift_of_commute {k : SL(2, ℂ)} {x y : ℂ} (hxy : x ≠ y)
    (hk : k.1 * !![x, 0; 0, y] = !![x, 0; 0, y] * k.1) : ∃ z, k = axisShift z := by
  have h01 := congrFun (congrFun hk 0) 1
  have h10 := congrFun (congrFun hk 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have e01 : k.1 0 1 = 0 := by
    have : k.1 0 1 * (y - x) = 0 := by linear_combination h01
    simpa [sub_ne_zero.2 (Ne.symm hxy)] using this
  have e10 : k.1 1 0 = 0 := by
    have : k.1 1 0 * (x - y) = 0 := by linear_combination h10
    simpa [sub_ne_zero.2 hxy] using this
  have hd : k.1 0 0 * k.1 1 1 = 1 := by
    have := k.2
    rw [det_fin_two, e01, zero_mul, sub_zero] at this
    exact this
  have h0 : k.1 0 0 ≠ 0 := fun h => by simp [h] at hd
  refine ⟨2 * log (k.1 0 0), SpecialLinearGroup.ext _ _ fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [coe_axisShift, e01, e10, Complex.exp_neg, exp_log h0]
  exact eq_inv_of_mul_eq_one_right hd

/-- The entries of the conjugate of a matrix by an axis translation. -/
theorem axisShift_conj (z : ℂ) (g : SL(2, ℂ)) :
    ((axisShift z)⁻¹ * g * axisShift z).1 =
      !![g.1 0 0, exp (-z) * g.1 0 1; exp z * g.1 1 0, g.1 1 1] := by
  have e1 : exp (-(z / 2)) * exp (z / 2) = 1 := by rw [← Complex.exp_add]; simp
  have e2 : exp (-z) = exp (-(z / 2)) * exp (-(z / 2)) := by rw [← Complex.exp_add]; ring_nf
  have e3 : exp z = exp (z / 2) * exp (z / 2) := by rw [← Complex.exp_add]; ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_axisShift, SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, e2, e3]
  · linear_combination g.1 0 0 * e1
  · ring
  · ring
  · linear_combination g.1 1 1 * e1

/-- The foot frame is unique up to sign. -/
theorem IsFrame.eq_or_eq_neg (hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b)))
    (hh : IsFrame a b h) (hh' : IsFrame a b h') : h' = h ∨ h' = -h := by
  set l := eigen (negTrace a)
  have hl : -l ≠ -l⁻¹ := fun e => eigen_sub_inv_ne_zero hg.1 hg.4 (by linear_combination -e)
  set k := h⁻¹ * h' with hk
  have hc : k.1 * !![-l, 0; 0, -l⁻¹] = !![-l, 0; 0, -l⁻¹] * k.1 := by
    have : k * (h'⁻¹ * a * h') = (h⁻¹ * a * h) * k := by rw [hk]; group
    have := congrArg Subtype.val this
    rwa [SpecialLinearGroup.coe_mul k, SpecialLinearGroup.coe_mul (h⁻¹ * a * h), hh.diag, hh'.diag] at this
  obtain ⟨z, hz⟩ := eq_axisShift_of_commute hl hc
  have hb : h'⁻¹ * b * h' = (axisShift z)⁻¹ * (h⁻¹ * b * h) * axisShift z := by
    rw [← hz, hk]; group
  have h01 := hh'.upper
  rw [hb, axisShift_conj] at h01
  simp [hh.upper] at h01
  have he : exp (-z) = 1 := by
    exact (mul_eq_right₀ hg.offDiag_ne_zero).1 h01
  have hsq : exp (z / 2) * exp (z / 2) = 1 := by
    rw [← Complex.exp_add]
    rw [Complex.exp_neg, inv_eq_one] at he
    ring_nf; ring_nf at he; exact he
  have hh2 : h' = h * axisShift z := by rw [← hz, hk]; group
  rcases mul_self_eq_one_iff.1 hsq with e | e
  · left
    rw [hh2, show axisShift z = 1 from SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [coe_axisShift, e, Complex.exp_neg], mul_one]
  · right
    rw [hh2, show axisShift z = -1 from SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [coe_axisShift, e, Complex.exp_neg], mul_neg, mul_one]

/-- A matrix with two distinct eigenvalues is diagonalised in `SL(2, ℂ)`. -/
theorem exists_conj_diag (hu : negTrace a ≠ 0) (hu' : negTrace a ^ 2 ≠ 4) :
    ∃ h : SL(2, ℂ),
      (h⁻¹ * a * h).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹] := by
  set l := eigen (negTrace a) with hl
  have hd := eigen_sub_inv_ne_zero hu hu'
  rw [← hl] at hd
  have hs := eigen_add_inv hu
  have hp := mul_inv_cancel₀ (eigen_ne_zero hu)
  rw [← hl] at hs hp
  unfold negTrace at hs
  have hdet : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 := by rw [← det_fin_two, a.2]
  suffices ∃ m : Matrix (Fin 2) (Fin 2) ℂ,
      m.det ≠ 0 ∧ a.1 * m = m * !![-l, 0; 0, -l⁻¹] by
    obtain ⟨m, hm, he⟩ := this
    let m' : Matrix (Fin 2) (Fin 2) ℂ := m * !![m.det⁻¹, 0; 0, 1]
    have hm' : m'.det = 1 := by simp [m', det_fin_two_of, hm]
    let hS : SL(2, ℂ) := ⟨m', hm'⟩
    have hcoe : hS.1 = m' := rfl
    refine ⟨hS, ?_⟩
    have he' : a.1 * m' = m' * !![-l, 0; 0, -l⁻¹] := by
      have hcomm : !![-l, 0; 0, -l⁻¹] * !![m.det⁻¹, 0; 0, 1] =
          !![m.det⁻¹, 0; 0, 1] * !![-l, 0; 0, -l⁻¹] := by
        simp [mul_comm]
      simp only [m', ← Matrix.mul_assoc, he]
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hcoe]
    rw [Matrix.mul_assoc, he', ← Matrix.mul_assoc, adjugate_mul, hm', one_smul, Matrix.one_mul]
  by_cases h01 : a.1 0 1 = 0
  · by_cases h10 : a.1 1 0 = 0
    · rcases mul_eq_zero.1 (show (a.1 0 0 + l) * (a.1 0 0 + l⁻¹) = 0 by
          linear_combination a.1 0 0 * hs + hp - hdet - a.1 1 0 * h01) with e | e
      · refine ⟨1, by simp, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
        · linear_combination e
        · linear_combination -e + hs
      · refine ⟨!![0, 1; 1, 0], by simp [det_fin_two_of], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination e
        · linear_combination -e + hs
    · refine ⟨!![-l - a.1 1 1, -l⁻¹ - a.1 1 1; a.1 1 0, a.1 1 0], ?_, ?_⟩
      · rw [det_fin_two_of]
        intro e
        exact mul_ne_zero h10 hd (by linear_combination -e)
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -(l * hs) + hp - hdet
        · linear_combination -(l⁻¹ * hs) + hp - hdet
        · ring
        · ring
  · refine ⟨!![a.1 0 1, a.1 0 1; -l - a.1 0 0, -l⁻¹ - a.1 0 0], ?_, ?_⟩
    · rw [det_fin_two_of]
      intro e
      exact mul_ne_zero h01 hd (by linear_combination e)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination -(l * hs) + hp - hdet
      · linear_combination -(l⁻¹ * hs) + hp - hdet

/-- Every pair with good traces has a foot frame. -/
theorem exists_isFrame (hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b))) :
    ∃ h, IsFrame a b h := by
  obtain ⟨g, hga⟩ := exists_conj_diag hg.1 hg.4
  set l := eigen (negTrace a) with hl
  set q := offDiag (negTrace a) (negTrace b) (negTrace (a * b)) with hqdef
  set X := g⁻¹ * b * g with hX
  have hq : q ≠ 0 := hg.offDiag_ne_zero
  have h2 : -(X.1 0 0 + X.1 1 1) = negTrace b := negTrace_conj' g b
  have h3 : negTrace (g⁻¹ * a * g * X) = negTrace (a * b) := by
    rw [show g⁻¹ * a * g * X = g⁻¹ * (a * b) * g by rw [hX]; group, negTrace_conj']
  rw [negTrace, SpecialLinearGroup.coe_mul (g⁻¹ * a * g) X, hga] at h3
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h3
  have hdet : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by rw [← det_fin_two, X.2]
  have hll := mul_inv_cancel₀ (eigen_ne_zero hg.1)
  have hsum := eigen_add_inv hg.1
  have hdiff := eigen_sub_inv_ne_zero hg.1 hg.4
  rw [← hl] at hll hsum hdiff
  have hprod : X.1 0 1 * X.1 1 0 = -q ^ 2 := by
    have hsq := hg.offDiag_sq
    rw [← eigen_sub_inv_sq hg.1, ← hl, ← hqdef, markov] at hsq
    refine mul_right_cancel₀ (pow_ne_zero 2 hdiff) ?_
    clear_value q
    rw [← h2, ← h3, ← hsum] at hsq
    linear_combination hsq - (l - l⁻¹) ^ 2 * hdet +
      (4 - (X.1 0 0 + X.1 1 1) ^ 2) * hll
  have h01 : X.1 0 1 ≠ 0 := fun e => hq (by simpa [e] using hprod)
  refine ⟨g * axisShift (log (X.1 0 1 / q)), ?_, ?_, ?_⟩
  · rw [show (g * axisShift (log (X.1 0 1 / q)))⁻¹ * a * (g * axisShift (log (X.1 0 1 / q))) =
      (axisShift (log (X.1 0 1 / q)))⁻¹ * (g⁻¹ * a * g) * axisShift (log (X.1 0 1 / q)) by group,
      axisShift_conj, hga]
    simp [← hl]
  all_goals
    rw [show (g * axisShift (log (X.1 0 1 / q)))⁻¹ * b * (g * axisShift (log (X.1 0 1 / q))) =
      (axisShift (log (X.1 0 1 / q)))⁻¹ * X * axisShift (log (X.1 0 1 / q)) by rw [hX]; group,
      axisShift_conj]
    simp [Complex.exp_neg, exp_log (div_ne_zero h01 hq), ← hqdef]
  · field_simp
  · field_simp
    linear_combination hprod

/-- The half length `log λ` of a cuff with negated trace `u`. -/
def halfLength (u : ℂ) : ℂ := log (eigen u)

/-- The exponential of the half length is the eigenvalue. -/
theorem exp_halfLength (hu : u ≠ 0) : exp (halfLength u) = eigen u :=
  exp_log (eigen_ne_zero hu)

/-- The negated traces of the pair moved half way round the first cuff. -/
theorem negTrace_halfTurn (a b : SL(2, ℂ)) :
    negTrace ((a * b)⁻¹) = negTrace (a * b) ∧ negTrace (a * (a * b)⁻¹) = negTrace b := by
  refine ⟨negTrace_inv _, ?_⟩
  rw [show a * (a * b)⁻¹ = a * b⁻¹ * a⁻¹ by group, negTrace_conj, negTrace_inv]

/-- Half way round the first cuff, the frame moves by the half length along the axis. -/
theorem IsFrame.halfTurn (hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b)))
    (hh : IsFrame a b h) :
    IsFrame a (a * b)⁻¹ (h * axisShift (halfLength (negTrace a))) := by
  set l := eigen (negTrace a)
  have hl : l ≠ 0 := eigen_ne_zero hg.1
  set k := axisShift (halfLength (negTrace a))
  have he : exp (halfLength (negTrace a)) = l := exp_halfLength hg.1
  obtain ⟨e1, e2⟩ := negTrace_halfTurn a b
  refine ⟨?_, ?_, ?_⟩
  · rw [show (h * k)⁻¹ * a * (h * k) = k⁻¹ * (h⁻¹ * a * h) * k by group,
      axisShift_conj, hh.diag]
    simp
  all_goals
    rw [e1, e2, offDiag_comm₂₃, show (h * k)⁻¹ * (a * b)⁻¹ * (h * k) =
      k⁻¹ * ((h⁻¹ * a * h) * (h⁻¹ * b * h))⁻¹ * k by group, axisShift_conj]
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two,
      SpecialLinearGroup.coe_mul (h⁻¹ * a * h), hh.diag]
    have u := hh.upper
    have v := hh.lower
    generalize h⁻¹ * b * h = X at u v ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, u, v, Complex.exp_neg, he, l]
  · exact inv_mul_cancel_left₀ hl _
  · exact mul_inv_cancel_left₀ hl _

/-- The complex length of the seam from the first to the second cuff. -/
def seamLength (u₁ u₂ u₃ : ℂ) : ℂ :=
  log ((u₁ * u₂ + 2 * u₃ + 2 * (markov u₁ u₂ u₃).sqrt) /
    ((eigen u₁ - (eigen u₁)⁻¹) * (eigen u₂ - (eigen u₂)⁻¹)))

/-- The hyperbolic functions of the seam length. -/
theorem IsGood.seamLength_eq (h : IsGood u₁ u₂ u₃) :
    cosh (seamLength u₁ u₂ u₃) * ((eigen u₁ - (eigen u₁)⁻¹) * (eigen u₂ - (eigen u₂)⁻¹)) =
        u₁ * u₂ + 2 * u₃ ∧
      sinh (seamLength u₁ u₂ u₃) * ((eigen u₁ - (eigen u₁)⁻¹) * (eigen u₂ - (eigen u₂)⁻¹)) =
        2 * (markov u₁ u₂ u₃).sqrt := by
  set D := (eigen u₁ - (eigen u₁)⁻¹) * (eigen u₂ - (eigen u₂)⁻¹) with hD
  set s := (markov u₁ u₂ u₃).sqrt with hs
  have hD0 : D ≠ 0 := mul_ne_zero (eigen_sub_inv_ne_zero h.1 h.4) (eigen_sub_inv_ne_zero h.2 h.5)
  have hprod : (u₁ * u₂ + 2 * u₃ + 2 * s) * (u₁ * u₂ + 2 * u₃ - 2 * s) = D ^ 2 := by
    have e1 := sqrt_sq (markov u₁ u₂ u₃)
    rw [← hs] at e1
    have e2 := eigen_sub_inv_sq h.1
    have e3 := eigen_sub_inv_sq h.2
    rw [hD, mul_pow, e2, e3]
    unfold markov at e1
    linear_combination -4 * e1
  have hne : u₁ * u₂ + 2 * u₃ + 2 * s ≠ 0 := fun e => by
    rw [e, zero_mul] at hprod
    exact pow_ne_zero 2 hD0 hprod.symm
  have he : exp (seamLength u₁ u₂ u₃) = (u₁ * u₂ + 2 * u₃ + 2 * s) / D :=
    exp_log (div_ne_zero hne hD0)
  have he' : exp (-seamLength u₁ u₂ u₃) = (u₁ * u₂ + 2 * u₃ - 2 * s) / D := by
    rw [Complex.exp_neg, he, inv_div, div_eq_div_iff hne hD0]
    linear_combination -hprod
  constructor
  · rw [Complex.cosh, he, he']; field_simp; ring
  · rw [Complex.sinh, he, he']; field_simp; ring

/-- Conjugating by a seam translation followed by the flip. -/
theorem seamShift_flip_conj (w : ℂ) (g : SL(2, ℂ)) :
    ((seamShift w * flip)⁻¹ * g * (seamShift w * flip)).1 =
      !![g.1 1 1 * cosh (w / 2) ^ 2 - g.1 0 0 * sinh (w / 2) ^ 2 +
            (g.1 1 0 - g.1 0 1) * (sinh (w / 2) * cosh (w / 2)),
          (g.1 0 0 - g.1 1 1) * (sinh (w / 2) * cosh (w / 2)) -
            g.1 1 0 * cosh (w / 2) ^ 2 + g.1 0 1 * sinh (w / 2) ^ 2;
        (g.1 1 1 - g.1 0 0) * (sinh (w / 2) * cosh (w / 2)) -
            g.1 0 1 * cosh (w / 2) ^ 2 + g.1 1 0 * sinh (w / 2) ^ 2,
          g.1 0 0 * cosh (w / 2) ^ 2 - g.1 1 1 * sinh (w / 2) ^ 2 +
            (g.1 0 1 - g.1 1 0) * (sinh (w / 2) * cosh (w / 2))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_seamShift, coe_flip, SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Across the seam, the frame moves by the seam length and turns round. -/
theorem IsFrame.seam (hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b)))
    (hh : IsFrame a b h) :
    IsFrame b a (h * (seamShift (seamLength (negTrace a) (negTrace b) (negTrace (a * b))) *
      flip)) := by
  obtain ⟨hc, hs⟩ := hg.seamLength_eq
  obtain ⟨ep, er⟩ := hh.diagonal_entries
  set u₁ := negTrace a with hu1
  set u₂ := negTrace b with hu2
  set u₃ := negTrace (a * b) with hu3
  set σ := seamLength u₁ u₂ u₃
  set l := eigen u₁ with hldef
  set m := eigen u₂ with hmdef
  have hl := eigen_sub_inv_ne_zero hg.1 hg.4
  have hm := eigen_sub_inv_ne_zero hg.2 hg.5
  have hls := eigen_add_inv hg.1
  have hms := eigen_add_inv hg.2
  rw [← hldef] at hl hls
  rw [← hmdef] at hm hms
  have hsh : sinh σ = 2 * (sinh (σ / 2) * cosh (σ / 2)) := by
    conv_lhs => rw [show σ = 2 * (σ / 2) by ring, Complex.sinh_two_mul]
    ring
  have hch : cosh σ = cosh (σ / 2) ^ 2 + sinh (σ / 2) ^ 2 := by
    conv_lhs => rw [show σ = 2 * (σ / 2) by ring, Complex.cosh_two_mul]
  have hone := cosh_sq_sub_sinh_sq (σ / 2)
  rw [hch] at hc
  rw [hsh] at hs
  set C := cosh (σ / 2)
  set S := sinh (σ / 2)
  set X := h⁻¹ * b * h with hX
  have hq : X.1 0 1 * (l - l⁻¹) = -(markov u₁ u₂ u₃).sqrt := by
    rw [hX, hh.upper, offDiag, div_mul_cancel₀ _ hl]
  have hq' : X.1 1 0 = -X.1 0 1 := by rw [hX, hh.upper, hh.lower]
  have hq2 : offDiag u₂ u₁ u₃ * (m - m⁻¹) = -(markov u₁ u₂ u₃).sqrt := by
    rw [offDiag, markov_comm₁₂, div_mul_cancel₀ _ hm]
  have hsq : X.1 0 1 ^ 2 * (u₁ ^ 2 - 4) = markov u₁ u₂ u₃ := by
    rw [hX, hh.upper]; exact hg.offDiag_sq
  have hpr : (X.1 0 0 - X.1 1 1) * (l - l⁻¹) = u₁ * u₂ + 2 * u₃ := by
    linear_combination ep - er + u₂ * hls
  have hSC : X.1 0 1 = -(S * C) * (m - m⁻¹) := by
    refine mul_right_cancel₀ hl ?_
    linear_combination hq + hs / 2
  have hCS : X.1 0 0 - X.1 1 1 = (C ^ 2 + S ^ 2) * (m - m⁻¹) := by
    refine mul_right_cancel₀ hl ?_
    linear_combination hpr - hc
  have htr : X.1 0 0 + X.1 1 1 = -u₂ := by
    have := negTrace_conj' h b
    rw [negTrace, ← hX, ← hu2] at this
    linear_combination -this
  have hY : (seamShift σ * flip)⁻¹ * (h⁻¹ * a * h) * (seamShift σ * flip) =
      (h * (seamShift σ * flip))⁻¹ * a * (h * (seamShift σ * flip)) := by group
  have hswap : negTrace (b * a) = u₃ := negTrace_mul_comm b a
  refine ⟨?_, ?_, ?_⟩
  · rw [show (h * (seamShift σ * flip))⁻¹ * b * (h * (seamShift σ * flip)) =
      (seamShift σ * flip)⁻¹ * X * (seamShift σ * flip) by rw [hX]; group,
      seamShift_flip_conj, hq']
    simp only [← hu2, ← hmdef]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (C ^ 2 - S ^ 2) / 2 * htr - (C ^ 2 + S ^ 2) / 2 * hCS -
        2 * S * C * hSC + (C ^ 2 - S ^ 2) / 2 * hms -
        ((m + m⁻¹) / 2 + (m - m⁻¹) * (C ^ 2 - S ^ 2 + 1) / 2) * hone
    · linear_combination (S * C) * hCS + (C ^ 2 + S ^ 2) * hSC
    · linear_combination -(S * C) * hCS - (C ^ 2 + S ^ 2) * hSC
    · linear_combination (C ^ 2 - S ^ 2) / 2 * htr + (C ^ 2 + S ^ 2) / 2 * hCS +
        2 * S * C * hSC + (C ^ 2 - S ^ 2) / 2 * hms -
        ((m + m⁻¹) / 2 - (m - m⁻¹) * (C ^ 2 - S ^ 2 + 1) / 2) * hone
  all_goals
    rw [hswap, ← hY, seamShift_flip_conj, hh.diag, ← hu1, ← hu2, ← hldef]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  · refine mul_right_cancel₀ hm ?_
    rw [hq2]
    linear_combination -hs / 2
  · refine mul_right_cancel₀ hm ?_
    rw [neg_mul, hq2]
    linear_combination hs / 2

/-- Reversing the pair turns the frame round about the seam. -/
theorem IsFrame.reverse (hh : IsFrame a b h) :
    IsFrame a⁻¹ b⁻¹ (h * (flip * axisShift (Real.pi * I))) := by
  have e1 : negTrace (a⁻¹ * b⁻¹) = negTrace (a * b) := by
    rw [show a⁻¹ * b⁻¹ = (b * a)⁻¹ by group, negTrace_inv, negTrace_mul_comm]
  have hk : ∀ X : SL(2, ℂ), ((flip * axisShift (Real.pi * I))⁻¹ * X⁻¹ *
      (flip * axisShift (Real.pi * I))).1 = !![X.1 0 0, -X.1 1 0; -X.1 0 1, X.1 1 1] := by
    intro X
    rw [show (flip * axisShift (Real.pi * I))⁻¹ * X⁻¹ * (flip * axisShift (Real.pi * I)) =
      (axisShift (Real.pi * I))⁻¹ * (flip⁻¹ * X⁻¹ * flip) * axisShift (Real.pi * I) by group,
      axisShift_conj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_flip, SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.exp_neg]
  have hconj : ∀ x : SL(2, ℂ), (h * (flip * axisShift (Real.pi * I)))⁻¹ * x⁻¹ *
      (h * (flip * axisShift (Real.pi * I))) = (flip * axisShift (Real.pi * I))⁻¹ *
        (h⁻¹ * x * h)⁻¹ * (flip * axisShift (Real.pi * I)) := fun x => by group
  refine ⟨?_, ?_, ?_⟩
  · rw [negTrace_inv, hconj, hk, hh.diag]
    simp
  all_goals
    rw [negTrace_inv, negTrace_inv, e1, hconj, hk]
    simp [hh.upper, hh.lower]

/-- Translating a frame by an isometry gives a frame of the conjugate pair. -/
theorem IsFrame.conj (g : SL(2, ℂ)) (hh : IsFrame a b h) :
    IsFrame (g * a * g⁻¹) (g * b * g⁻¹) (g * h) := by
  have e3 : negTrace (g * a * g⁻¹ * (g * b * g⁻¹)) = negTrace (a * b) := by
    rw [show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by group, negTrace_conj]
  have hc : ∀ x : SL(2, ℂ), (g * h)⁻¹ * (g * x * g⁻¹) * (g * h) = h⁻¹ * x * h :=
    fun x => by group
  refine ⟨?_, ?_, ?_⟩ <;> rw [hc]
  · rw [negTrace_conj]; exact hh.diag
  · rw [negTrace_conj, negTrace_conj, e3]; exact hh.upper
  · rw [negTrace_conj, negTrace_conj, e3]; exact hh.lower

/-- A foot frame read in a frame of the first matrix: the off-diagonal entry of the second
matrix gives the foot. -/
theorem IsFrame.foot (hh : IsFrame a b (g * axisShift u)) :
    (g⁻¹ * b * g).1 0 1 = exp u * offDiag (negTrace a) (negTrace b) (negTrace (a * b)) := by
  have h := hh.upper
  rw [show (g * axisShift u)⁻¹ * b * (g * axisShift u) =
    (axisShift u)⁻¹ * (g⁻¹ * b * g) * axisShift u by group, axisShift_conj] at h
  simp at h
  rw [← h, ← mul_assoc, ← Complex.exp_add]
  simp

end Hyperbolic.GoodPants
