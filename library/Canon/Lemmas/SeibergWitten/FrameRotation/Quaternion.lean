/-
The action of a rotation of three-space on the quaternions.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Rotations of the quaternions

The quaternions are the sum of the real line and of three-space, the imaginary quaternions
(`SeibergWitten.imQ`).  A matrix `A` acts on them by `SeibergWitten.rotQ A`: the real part is
kept and the vector of the imaginary part is multiplied by `A`.  For a rotation `A` this is
conjugation by a unit quaternion over `A`, an automorphism of the quaternions.  In the frame
model of Seiberg-Witten theory it is the change of the spinors under a rotation of the frame.

* `SeibergWitten.rotQ_mul`, `SeibergWitten.rotQ_star`, `SeibergWitten.rotQ_imQ`,
  `SeibergWitten.rotQ_injective`: a rotation acts by an injective map which respects products
  and conjugation and acts on imaginary quaternions through the matrix.
* `SeibergWitten.rotQ_rotQ`, `SeibergWitten.rotQ_one`: the action of matrices on the quaternions
  is multiplicative.
* `SeibergWitten.rotQ_spinorSMul`, `SeibergWitten.quadratic_rotQ`,
  `SeibergWitten.quadratic_rotQ_single`: it carries the complex structure of a unit vector `n`
  to that of `A n`, and the quadratic map is equivariant.
* `SeibergWitten.row_eq_cross_of_rotation`, `SeibergWitten.sum_mul_mul_of_rotation`: a row of a
  rotation matrix is the cross product of the next two, so the Hodge star of two-forms commutes
  with rotations.
* `SeibergWitten.imQ_cross`, `SeibergWitten.imQ_sub_mul_mul`: the cross product as half the
  commutator, and `w - n w n = 2 (w · n) n` for a unit vector `n`.
-/

open Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- The vector of the imaginary part of a quaternion. -/
def imVec (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- The action on the quaternions of the linear map of three-space with the matrix `A`: the
real part is kept and the vector of the imaginary part is multiplied by `A`.  For a rotation
`A` it is conjugation by a unit quaternion over `A`, an automorphism of the quaternions. -/
def rotQ (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨q.re, (A *ᵥ imVec q) 0, (A *ᵥ imVec q) 1, (A *ᵥ imVec q) 2⟩

/-- Two quaternions with the same real part and the same imaginary vector are equal. -/
theorem ext_re_imVec {p q : ℍ[ℝ]} (hre : p.re = q.re) (him : imVec p = imVec q) : p = q := by
  have h0 := congrFun him 0
  have h1 := congrFun him 1
  have h2 := congrFun him 2
  simp only [imVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Quaternion.ext _ _ hre h0 h1 h2

theorem imVec_imQ (v : Fin 3 → ℝ) : imVec (imQ v) = v := by
  ext i
  fin_cases i <;> rfl

/-- The real part of `rotQ A q` is the real part of `q`. -/
theorem rotQ_re (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) : (rotQ A q).re = q.re := rfl

/-- The imaginary vector of `rotQ A q` is `A` times the imaginary vector of `q`. -/
theorem imVec_rotQ (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    imVec (rotQ A q) = A *ᵥ imVec q := by
  ext i
  fin_cases i <;> rfl

/-- Rotating the quaternions by `A` and then by `B` is rotating by `B * A`. -/
theorem rotQ_rotQ (B A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    rotQ B (rotQ A q) = rotQ (B * A) q := by
  unfold rotQ
  rw [← Matrix.mulVec_mulVec]
  rfl

/-- The identity matrix acts trivially on the quaternions. -/
theorem rotQ_one (q : ℍ[ℝ]) : rotQ 1 q = q := by
  ext <;> simp [rotQ, imVec]

/-- The imaginary vector of a sum of quaternions. -/
theorem imVec_add (p q : ℍ[ℝ]) : imVec (p + q) = imVec p + imVec q := by
  ext i
  fin_cases i <;> rfl

/-- The imaginary vector of a real multiple of a quaternion. -/
theorem imVec_smul (c : ℝ) (q : ℍ[ℝ]) : imVec (c • q) = c • imVec q := by
  ext i
  fin_cases i <;> simp [imVec]

/-- The imaginary vector of the conjugate of a quaternion. -/
theorem imVec_star (q : ℍ[ℝ]) : imVec (star q) = -imVec q := by
  ext i
  fin_cases i <;> simp [imVec]

/-- The real part of a product of quaternions: `p₀ q₀ - p⃗ · q⃗`. -/
theorem re_mul_imVec (p q : ℍ[ℝ]) : (p * q).re = p.re * q.re - imVec p ⬝ᵥ imVec q := by
  simp [imVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The imaginary vector of a product of quaternions: `p₀ q⃗ + q₀ p⃗ + p⃗ × q⃗`. -/
theorem imVec_mul (p q : ℍ[ℝ]) :
    imVec (p * q) = p.re • imVec q + q.re • imVec p + imVec p ⨯₃ imVec q := by
  ext i
  fin_cases i <;> simp [imVec, cross_apply] <;> ring

theorem rotQ_imQ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    rotQ A (imQ v) = imQ (A *ᵥ v) := by
  apply ext_re_imVec
  · rfl
  · rw [imVec_rotQ, imVec_imQ, imVec_imQ]

theorem rotQ_add (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : ℍ[ℝ]) :
    rotQ A (p + q) = rotQ A p + rotQ A q := by
  apply ext_re_imVec
  · rfl
  · rw [imVec_rotQ, imVec_add, imVec_add, imVec_rotQ, imVec_rotQ, Matrix.mulVec_add]

theorem rotQ_sub (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : ℍ[ℝ]) :
    rotQ A (p - q) = rotQ A p - rotQ A q := by
  have h := rotQ_add A (p - q) q
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem rotQ_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (q : ℍ[ℝ]) :
    rotQ A (c • q) = c • rotQ A q := by
  apply ext_re_imVec
  · simp [rotQ_re]
  · rw [imVec_rotQ, imVec_smul, imVec_smul, imVec_rotQ, Matrix.mulVec_smul]

theorem rotQ_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : rotQ A 0 = 0 := by
  have h := rotQ_smul A 0 0
  simpa using h

theorem rotQ_sum (A : Matrix (Fin 3) (Fin 3) ℝ) {κ : Type*} (s : Finset κ) (f : κ → ℍ[ℝ]) :
    rotQ A (∑ k ∈ s, f k) = ∑ k ∈ s, rotQ A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotQ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rotQ_add, ih]

/-- The adjugate of a rotation matrix is its transpose. -/
theorem adjugate_eq_transpose_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) : A.adjugate = Aᵀ := by
  have h1 : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  calc A.adjugate = Aᵀ * A * A.adjugate := by rw [h1, one_mul]
    _ = Aᵀ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
    _ = Aᵀ := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]

/-- A row of a rotation matrix is the cross product of the next two rows. -/
theorem row_eq_cross_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (k : Fin 3) : A k = A (k + 1) ⨯₃ A (k + 2) := by
  have h := adjugate_eq_transpose_of_rotation hA hdet
  rw [Matrix.adjugate_fin_three] at h
  ext j
  have hjk := congrFun (congrFun h j) k
  fin_cases k <;> fin_cases j <;> simp [cross_apply] at hjk ⊢ <;> linarith

/-- A matrix with `Aᵀ * A = 1` preserves the scalar product. -/
theorem dotProduct_mulVec_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1)
    (v w : Fin 3 → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA,
    Matrix.vecMul_one]

/-- A rotation matrix commutes with the cross product. -/
theorem mulVec_cross {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (v w : Fin 3 → ℝ) : (A *ᵥ v) ⨯₃ (A *ᵥ w) = A *ᵥ (v ⨯₃ w) := by
  ext i
  have hi : A *ᵥ (v ⨯₃ w) = fun i => (A (i + 1) ⨯₃ A (i + 2)) ⬝ᵥ (v ⨯₃ w) := by
    funext i
    rw [← row_eq_cross_of_rotation hA hdet i]
    rfl
  rw [hi]
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- A rotation acts on the quaternions by an automorphism: it respects products. -/
theorem rotQ_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (p q : ℍ[ℝ]) : rotQ A (p * q) = rotQ A p * rotQ A q := by
  apply ext_re_imVec
  · rw [rotQ_re, re_mul_imVec, re_mul_imVec, rotQ_re, rotQ_re, imVec_rotQ, imVec_rotQ,
      dotProduct_mulVec_mulVec (mul_eq_one_comm.mp hA)]
  · rw [imVec_rotQ, imVec_mul, imVec_mul, rotQ_re, rotQ_re, imVec_rotQ, imVec_rotQ,
      mulVec_cross hA hdet, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]

theorem rotQ_star (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    rotQ A (star q) = star (rotQ A q) := by
  apply ext_re_imVec
  · simp [rotQ_re]
  · rw [imVec_rotQ, imVec_star, imVec_star, imVec_rotQ, Matrix.mulVec_neg]

theorem rotQ_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) {q : ℍ[ℝ]} :
    rotQ A q = 0 ↔ q = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, rotQ_zero]⟩
  have h1 : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  have hre : q.re = 0 := by
    rw [← rotQ_re A q, h]
    rfl
  have him : A *ᵥ imVec q = 0 := by
    rw [← imVec_rotQ, h]
    ext i
    fin_cases i <;> rfl
  have hv : imVec q = 0 := by
    have h2 : Aᵀ *ᵥ (A *ᵥ imVec q) = imVec q := by
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [← h2, him, Matrix.mulVec_zero]
  apply ext_re_imVec
  · rw [hre]
    rfl
  · rw [hv]
    ext i
    fin_cases i <;> rfl

/-- The imaginary quaternion of a cross product is half the commutator. -/
theorem imQ_cross (v w : Fin 3 → ℝ) :
    imQ (v ⨯₃ w) = (1 / 2 : ℝ) • (imQ v * imQ w - imQ w * imQ v) := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply] <;> ring

/-- For a unit vector `n`: `w - n w n = 2 (w · n) n` in the quaternions. -/
theorem imQ_sub_mul_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (w : Fin 3 → ℝ) :
    imQ w - imQ n * imQ w * imQ n = (2 * (w ⬝ᵥ n)) • imQ n := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  ext
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    ring
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    linear_combination (-(w 0)) * hn
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    linear_combination (-(w 1)) * hn
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    linear_combination (-(w 2)) * hn

/-- The components of an antisymmetric form on two rows of a rotation matrix: the Hodge star
commutes with rotations. -/
theorem sum_mul_mul_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) {G : Fin 3 → Fin 3 → ℝ} (hG : ∀ k l, G l k = -G k l) (i : Fin 3) :
    ∑ k, ∑ l, A (i + 1) k * A (i + 2) l * G k l = ∑ p, A i p * G (p + 1) (p + 2) := by
  have h := row_eq_cross_of_rotation hA hdet i
  have h0 : A i 0 = A (i + 1) 1 * A (i + 2) 2 - A (i + 1) 2 * A (i + 2) 1 := by
    rw [h, cross_apply]; rfl
  have h1 : A i 1 = A (i + 1) 2 * A (i + 2) 0 - A (i + 1) 0 * A (i + 2) 2 := by
    rw [h, cross_apply]; rfl
  have h2 : A i 2 = A (i + 1) 0 * A (i + 2) 1 - A (i + 1) 1 * A (i + 2) 0 := by
    rw [h, cross_apply]; rfl
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, h0, h1, h2, e01, e02, e11, e12, e21, e22]
  linear_combination (A (i + 1) 0 * A (i + 2) 0 / 2) * hG 0 0
    + (A (i + 1) 1 * A (i + 2) 1 / 2) * hG 1 1 + (A (i + 1) 2 * A (i + 2) 2 / 2) * hG 2 2
    + (A (i + 1) 1 * A (i + 2) 0) * hG 0 1 + (A (i + 1) 0 * A (i + 2) 2) * hG 2 0
    + (A (i + 1) 2 * A (i + 2) 1) * hG 1 2

/-- The quadratic map takes purely imaginary values. -/
theorem re_quadratic (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) : (quadratic n ψ v).re = 0 := by
  simp [quadratic, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The imaginary part of the quadratic map at `v`: half the scalar product of `v` and the
vector of the imaginary quaternion `ψ n star ψ`. -/
theorem im_quadratic (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadratic n ψ v).im = (1 / 2) * (v ⬝ᵥ imVec (ψ * imQ n * star ψ)) := by
  simp [quadratic, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    dotProduct, Fin.sum_univ_three, imVec]
  ring

/-- A basis vector is the image under an orthogonal matrix of the corresponding row. -/
theorem single_eq_mulVec_row {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (i : Fin 3) :
    (Pi.single i 1 : Fin 3 → ℝ) = A *ᵥ A i := by
  ext j
  have h := congrFun (congrFun hA j) i
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply] at h
  rw [Matrix.mulVec, dotProduct, h, Matrix.one_apply, Pi.single_apply]

/-- The quadratic map is equivariant for rotations. -/
theorem quadratic_rotQ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic (A *ᵥ n) (rotQ A ψ) (A *ᵥ v) = quadratic n ψ v := by
  apply Complex.ext
  · rw [re_quadratic, re_quadratic]
  · rw [im_quadratic, im_quadratic, ← rotQ_imQ, ← rotQ_star, ← rotQ_mul hA hdet,
      ← rotQ_mul hA hdet, imVec_rotQ, dotProduct_mulVec_mulVec (mul_eq_one_comm.mp hA)]

/-- The quadratic map of the rotated spinor on a basis vector. -/
theorem quadratic_rotQ_single {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (i : Fin 3) :
    (quadratic (A *ᵥ n) (rotQ A ψ) (Pi.single i 1)).im =
      ∑ l, A i l * (quadratic n ψ (Pi.single l 1)).im := by
  rw [single_eq_mulVec_row hA i, quadratic_rotQ hA hdet, im_quadratic, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [im_quadratic, single_one_dotProduct]
  ring

/-- A rotation of the quaternions is injective. -/
theorem rotQ_injective {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) :
    Function.Injective (rotQ A) := by
  intro p q h
  have h1 : rotQ A (p - q) = 0 := by rw [rotQ_sub, h, sub_self]
  exact sub_eq_zero.1 ((rotQ_eq_zero_iff hA).1 h1)

/-- A rotation of the quaternions carries the complex structure of the unit vector `n` to the
complex structure of the rotated vector. -/
theorem rotQ_spinorSMul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    rotQ A (spinorSMul n z ψ) = spinorSMul (A *ᵥ n) z (rotQ A ψ) := by
  have hre : ∀ r : ℝ, rotQ A (r : ℍ[ℝ]) = (r : ℍ[ℝ]) := by
    intro r
    ext <;> simp [rotQ, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  unfold spinorSMul
  rw [rotQ_mul hA hdet, rotQ_sub, hre, rotQ_smul, rotQ_imQ]

end SeibergWitten
