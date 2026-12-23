/-
Gauss sums of symmetric matrices over the field with three elements, and signs of determinants.
-/
import Canon.Lemmas.Inertia.Nondegenerate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Gauss sums of symmetric matrices over the field with three elements

* `ShortProofs.SurgeryTernary.omega`: the cube root of unity `(-1 + i√3) / 2`, and `char` the
  additive character of `ZMod 3` with this value at `1`.
* `ShortProofs.SurgeryTernary.sum_char_dotProduct`: for a symmetric matrix of determinant `d ≠ 0`
  the sum of the character over the values of the quadratic form is `(i√3)^m` times the sign `d`.
* `ShortProofs.SurgeryTernary.det_eq_neg_one_pow_negInertia`: a symmetric unimodular matrix has
  the determinant `(-1)^q`, with `q` its number of negative eigenvalues.
-/

noncomputable section

open Matrix

namespace ShortProofs.SurgeryTernary

/-- The real square root of three, as a complex number. -/
abbrev root : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem root_sq : root ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem root_ne_zero : root ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))

/-- The cube root of unity in the upper half plane. -/
def omega : ℂ := (-1 + Complex.I * root) / 2

theorem omega_sq : omega ^ 2 = (-1 - Complex.I * root) / 2 := by
  unfold omega
  linear_combination (root ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * root_sq

theorem omega_cube : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq]
  unfold omega
  linear_combination (-(root ^ 2) / 4) * Complex.I_sq + (1 / 4 : ℂ) * root_sq

theorem omega_ne_zero : omega ≠ 0 := fun h => by simpa [h] using omega_cube

theorem omega_ne_one : omega ≠ 1 := fun h => by
  have h2 := congrArg Complex.re h
  norm_num [omega] at h2

/-- The cube root of unity, as a unit. -/
def omegaUnit : ℂˣ := Units.mk0 omega omega_ne_zero

theorem omegaUnit_cube : omegaUnit ^ 3 = 1 := Units.ext omega_cube

/-- The additive character of `ZMod 3` with the value `omega` at `1`. -/
def char : AddChar (ZMod 3) ℂˣ := AddChar.zmodChar 3 omegaUnit_cube

theorem coe_char (a : ZMod 3) : (char a : ℂ) = omega ^ a.val := by
  rw [char, AddChar.zmodChar_apply, Units.val_pow_eq_pow_val]
  rfl

theorem sum_zmod_three {R : Type*} [AddCommMonoid R] (f : ZMod 3 → R) :
    ∑ a, f a = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

theorem char_zero' : (char 0 : ℂ) = 1 := by rw [coe_char, ZMod.val_zero, pow_zero]

theorem char_one' : (char 1 : ℂ) = omega := by rw [coe_char, ZMod.val_one, pow_one]

theorem char_two' : (char 2 : ℂ) = omega ^ 2 := by
  rw [coe_char, show (2 : ZMod 3).val = 2 from rfl]

/-- The Gauss sum of a form in one variable. -/
theorem sum_char_sq (w : ZMod 3) (hw : w ≠ 0) :
    ∑ y : ZMod 3, (char (w * y ^ 2) : ℂ) = Complex.I * root * (w.valMinAbs : ℂ) := by
  have h12 : w = 1 ∨ w = 2 := by revert w; decide
  rw [sum_zmod_three]
  rcases h12 with rfl | rfl
  · rw [show (1 : ZMod 3) * 0 ^ 2 = 0 from rfl, show (1 : ZMod 3) * 1 ^ 2 = 1 from rfl,
      show (1 : ZMod 3) * 2 ^ 2 = 1 from rfl, char_zero', char_one',
      show (1 : ZMod 3).valMinAbs = 1 from rfl]
    unfold omega
    push_cast
    ring
  · rw [show (2 : ZMod 3) * 0 ^ 2 = 0 from rfl, show (2 : ZMod 3) * 1 ^ 2 = 2 from rfl,
      show (2 : ZMod 3) * 2 ^ 2 = 2 from rfl, char_zero', char_two', omega_sq,
      show (2 : ZMod 3).valMinAbs = -1 from rfl]
    push_cast
    ring

theorem valMinAbs_mul (a b : ZMod 3) : (a * b).valMinAbs = a.valMinAbs * b.valMinAbs := by
  revert a b
  decide

/-- The least absolute residue modulo three, as a multiplicative map. -/
def signHom : ZMod 3 →* ℂ where
  toFun a := (a.valMinAbs : ℂ)
  map_one' := by rw [show (1 : ZMod 3).valMinAbs = 1 from rfl, Int.cast_one]
  map_mul' a b := by rw [valMinAbs_mul, Int.cast_mul]

theorem two_ne_zero_zmod : (2 : ZMod 3) ≠ 0 := by decide

theorem mul_self_eq_one : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gauss sum of a non-degenerate symmetric form over the field with three elements. -/
theorem sum_char_dotProduct {B : Matrix ι ι (ZMod 3)} (hB : B.IsSymm) (hdet : B.det ≠ 0) :
    ∑ x : ι → ZMod 3, (char (x ⬝ᵥ B *ᵥ x) : ℂ) =
      (Complex.I * root) ^ Fintype.card ι * (B.det.valMinAbs : ℂ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Invertible (2 : ZMod 3) := invertibleOfNonzero two_ne_zero_zmod
  let F : LinearMap.BilinForm (ZMod 3) (ι → ZMod 3) := Matrix.toBilin' B
  have hF : ∀ x y, F x y = x ⬝ᵥ B *ᵥ y := fun x y => Matrix.toBilin'_apply' B x y
  have hsymm : LinearMap.IsSymm F := ⟨fun x y => by
    simp only [RingHom.id_apply]
    rw [hF, hF, dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]⟩
  obtain ⟨v₀, hv₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  let e : Fin (Module.finrank (ZMod 3) (ι → ZMod 3)) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card])
  let v := v₀.reindex e
  have hv : ∀ i j, i ≠ j → v i ⬝ᵥ B *ᵥ v j = 0 := fun i j hij => by
    rw [← hF, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv₀ (fun h => hij (e.symm.injective h))
  let w : ι → ZMod 3 := fun i => v i ⬝ᵥ B *ᵥ v i
  let P : Matrix ι ι (ZMod 3) := Matrix.of fun a i => v i a
  have hPB : Pᵀ * B * P = diagonal w := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
      exact Finset.sum_congr rfl fun a _ => by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rw [diagonal_apply_ne _ hij, ← hv i j hij]
      exact Finset.sum_congr rfl fun a _ => by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hP : P.det ≠ 0 := by
    have hu := (Pi.basisFun (ZMod 3) ι).isUnit_det v
    rw [Module.Basis.det_apply] at hu
    exact hu.ne_zero
  have hdd : B.det = ∏ i, w i := by
    have h := congrArg Matrix.det hPB
    rw [det_mul, det_mul, det_transpose, det_diagonal] at h
    rw [← h, mul_comm P.det, mul_assoc, mul_self_eq_one _ hP, mul_one]
  have hw : ∀ i, w i ≠ 0 := fun i h0 => hdet (hdd.trans
    (Finset.prod_eq_zero (Finset.mem_univ i) h0))
  have hval : ∀ y : ι → ZMod 3,
      P *ᵥ y ⬝ᵥ B *ᵥ (P *ᵥ y) = ∑ i, w i * y i ^ 2 := fun y => by
    have h : y ⬝ᵥ (Pᵀ * B * P) *ᵥ y = P *ᵥ y ⬝ᵥ B *ᵥ (P *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Pᵀ, vecMul_transpose]
    rw [← h, hPB, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mulVec_diagonal]
      ring
  have hbij : Function.Bijective (P *ᵥ ·) := Finite.injective_iff_bijective.1
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP)))
  rw [← Fintype.sum_bijective _ hbij (fun y => (char (P *ᵥ y ⬝ᵥ B *ᵥ (P *ᵥ y)) : ℂ))
    (fun x => (char (x ⬝ᵥ B *ᵥ x) : ℂ)) fun _ => rfl]
  have hsum : ∀ f : ι → ZMod 3, (char (∑ i, f i) : ℂ) = ∏ i, (char (f i) : ℂ) := fun f =>
    map_prod ((Units.coeHom ℂ).comp char.toMonoidHom) (fun i => Multiplicative.ofAdd (f i))
      Finset.univ
  simp only [hval, hsum]
  rw [← Fintype.prod_sum (fun i (a : ZMod 3) => (char (w i * a ^ 2) : ℂ)),
    Finset.prod_congr rfl fun i _ => sum_char_sq (w i) (hw i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, hdd]
  exact congrArg (_ * ·) (map_prod signHom w Finset.univ).symm

omit [DecidableEq ι] in
/-- A symmetric matrix of determinant `±1` has the sign of its negative inertia as determinant. -/
theorem det_eq_neg_one_pow_negInertia [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (hd : IsUnit A.det) :
    A.det = (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia ∧
      (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia =
        Fintype.card ι := by
  have hH : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA.map _
  have hdet : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := (Int.cast_det A).symm
  have h0 : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [hdet]
    exact Int.cast_ne_zero.2 hd.ne_zero
  refine ⟨?_, posInertia_add_negInertia_eq_card_of_det_ne_zero hH h0⟩
  have hne : ∀ i, hH.eigenvalues i ≠ 0 := fun i h => h0 (by
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  have hpos : 0 < (A.det : ℝ) * (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia := by
    have h1 : (-1 : ℝ) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia =
        ∏ i, if hH.eigenvalues i < 0 then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        negInertia_eq_card_of_isHermitian hH, Fintype.card_subtype]
    rw [← hdet, hH.det_eq_prod_eigenvalues, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    rcases lt_or_gt_of_ne (hne i) with h | h
    · simp [h]
    · simpa [not_lt.2 h.le] using h
  rcases Int.isUnit_iff.1 hd with h | h <;>
    rcases neg_one_pow_eq_or ℤ (A.map (Int.cast : ℤ → ℝ)).negInertia with h' | h' <;>
    rw [h, h'] <;> exfalso <;>
    (have h'' := congrArg (fun z : ℤ => (z : ℝ)) h'
     push_cast at h''
     rw [h, h''] at hpos
     norm_num at hpos)

end ShortProofs.SurgeryTernary

end
