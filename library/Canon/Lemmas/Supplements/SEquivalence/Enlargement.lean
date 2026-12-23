/-
Invariants of square integer matrices under congruence and enlargement.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Linking numbers under congruence and enlargement

The square integer matrix `V` of a surface with one boundary circle changes by a congruence with
the basis of the homology of the surface, and it grows by two rows and two columns with a tube on
the surface.  Both changes keep the values of the form `x ↦ xᵀ V x` modulo `p ^ 2` on the vectors
that `V + Vᵀ` sends to multiples of `p`.  These are the values of the linking form of the double
branched cover of the boundary circle on the classes of order `p`.

They tell apart matrices that a rational matrix of determinant `-1` carries to each other, and the
matrices `V` and `-V`, which `det (t V - Vᵀ)` does not.
-/

namespace Supplements

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The form of `V` takes the value `c` modulo `p ^ 2` at a vector which `V + Vᵀ` sends to a
multiple of `p`. -/
def IsLinkingValue (V : Matrix ι ι ℤ) (p c : ℤ) : Prop :=
  ∃ x : ι → ℤ, (∀ i, p ∣ ((V + V.transpose) *ᵥ x) i) ∧ p ^ 2 ∣ x ⬝ᵥ V *ᵥ x - c

theorem IsLinkingValue.submatrix {V : Matrix ι ι ℤ} {p c : ℤ} (h : IsLinkingValue V p c)
    (e : κ ≃ ι) : IsLinkingValue (V.submatrix e e) p c := by
  obtain ⟨x, hx, hc⟩ := h
  have hM : ∀ M : Matrix ι ι ℤ, M.submatrix e e *ᵥ (x ∘ e) = (M *ᵥ x) ∘ e := fun M => by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  refine ⟨x ∘ e, fun i => ?_, ?_⟩
  · have h : V.submatrix e e + (V.submatrix e e).transpose = (V + V.transpose).submatrix e e := rfl
    rw [h, hM]
    exact hx (e i)
  · rwa [hM, comp_equiv_dotProduct_comp_equiv]

/-- The values are those of every matrix with the same entries in another order. -/
theorem isLinkingValue_submatrix_iff (V : Matrix ι ι ℤ) (e : κ ≃ ι) (p c : ℤ) :
    IsLinkingValue (V.submatrix e e) p c ↔ IsLinkingValue V p c :=
  ⟨fun h => by simpa using h.submatrix e.symm, fun h => h.submatrix e⟩

theorem IsLinkingValue.of_congr [DecidableEq ι] {V P : Matrix ι ι ℤ} {p c : ℤ}
    (h : IsLinkingValue (P.transpose * V * P) p c) (hP : IsUnit P.det) : IsLinkingValue V p c := by
  obtain ⟨x, hx, hc⟩ := h
  refine ⟨P *ᵥ x, fun i => ?_, ?_⟩
  · have e : P.transpose * V * P + (P.transpose * V * P).transpose =
        P.transpose * (V + V.transpose) * P := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc P.transpose V.transpose]
    have hP' : IsUnit P.transpose.det := by rwa [det_transpose]
    have e' : (V + V.transpose) *ᵥ (P *ᵥ x) = P.transpose⁻¹ *ᵥ
        ((P.transpose * V * P + (P.transpose * V * P).transpose) *ᵥ x) := by
      rw [e, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul _ hP', Matrix.one_mul]
    rw [e']
    exact (Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hx j) (P.transpose⁻¹ i j) :
      p ∣ ∑ j, P.transpose⁻¹ i j * _)
  · have e : P *ᵥ x ⬝ᵥ V *ᵥ (P *ᵥ x) = x ⬝ᵥ (P.transpose * V * P) *ᵥ x := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x P.transpose, vecMul_transpose]
    rwa [e]

/-- A congruence keeps the values of the form. -/
theorem isLinkingValue_congr_iff [DecidableEq ι] (V P : Matrix ι ι ℤ) (hP : IsUnit P.det)
    (p c : ℤ) : IsLinkingValue (P.transpose * V * P) p c ↔ IsLinkingValue V p c := by
  refine ⟨fun h => h.of_congr hP, fun h => ?_⟩
  have hP' : IsUnit P⁻¹.det := by
    rw [det_nonsing_inv]
    exact hP.ringInverse
  refine IsLinkingValue.of_congr (P := P⁻¹) ?_ hP'
  have e : P⁻¹.transpose * (P.transpose * V * P) * P⁻¹ = V := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc P.transpose, mul_nonsing_inv _ hP,
      Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hP, transpose_one,
      Matrix.one_mul]
  rwa [e]

/-- The values of the transposed matrix are the same. -/
theorem isLinkingValue_transpose_iff (V : Matrix ι ι ℤ) (p c : ℤ) :
    IsLinkingValue V.transpose p c ↔ IsLinkingValue V p c := by
  have e : ∀ x : ι → ℤ, x ⬝ᵥ V.transpose *ᵥ x = x ⬝ᵥ V *ᵥ x := fun x => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [IsLinkingValue, transpose_transpose, add_comm V.transpose, e]

/-- An enlargement by a column keeps the values of the form. -/
theorem isLinkingValue_column_iff (V : Matrix ι ι ℤ) (ξ : ι → ℤ) (p c : ℤ) :
    IsLinkingValue (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]) p c ↔
      IsLinkingValue V p c := by
  have hB (a b : ℤ) : (of fun i j => ![ξ i, 0] j : Matrix ι (Fin 2) ℤ) *ᵥ ![a, b] = a • ξ := by
    ext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hB' (x : ι → ℤ) : (of fun i j => ![ξ i, 0] j : Matrix ι (Fin 2) ℤ).transpose *ᵥ x =
      ![ξ ⬝ᵥ x, 0] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct]
  have hD (a b : ℤ) : (!![0, 1; 0, 0] + !![0, 1; 0, 0].transpose : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ![a, b] = ![b, a] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hD' (a b : ℤ) : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![a, b] = ![b, 0] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h1 (y : ι → ℤ) (a b : ℤ) :
      (∀ i, p ∣ ((fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0] +
        (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).transpose) *ᵥ
          Sum.elim y ![a, b]) i) ↔
      (∀ i, p ∣ ((V + V.transpose) *ᵥ y) i + a * ξ i) ∧ p ∣ ξ ⬝ᵥ y + b ∧ p ∣ a := by
    rw [fromBlocks_transpose, fromBlocks_add, fromBlocks_mulVec, transpose_zero, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr, hB, hB', hD]
    simp [Fin.forall_fin_two]
  have h2 (y : ι → ℤ) (a b : ℤ) : Sum.elim y ![a, b] ⬝ᵥ
      fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0] *ᵥ Sum.elim y ![a, b] =
        y ⬝ᵥ V *ᵥ y + a * (ξ ⬝ᵥ y + b) := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hB, hD', zero_mulVec, zero_add,
      sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_smul, dotProduct_comm y ξ]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨y, a, b, rfl⟩ : ∃ (y : ι → ℤ) (a b : ℤ), x = Sum.elim y ![a, b] :=
      ⟨x ∘ Sum.inl, x (Sum.inr 0), x (Sum.inr 1), by
        ext (i | i)
        · rfl
        · fin_cases i <;> rfl⟩
    rw [h1] at hx
    rw [h2] at hc
    refine ⟨y, fun i => (dvd_add_left (hx.2.2.mul_right _)).1 (hx.1 i), ?_⟩
    have := mul_dvd_mul hx.2.2 hx.2.1
    rw [← sq] at this
    have e := dvd_sub hc this
    ring_nf at e ⊢
    exact e
  · rintro ⟨y, hy, hc⟩
    refine ⟨Sum.elim y ![0, -(ξ ⬝ᵥ y)], (h1 _ _ _).2 ⟨by simpa using hy, by simp, by simp⟩, ?_⟩
    rw [h2]
    simpa using hc

/-- An enlargement by a row keeps the values of the form. -/
theorem isLinkingValue_row_iff (V : Matrix ι ι ℤ) (ξ : ι → ℤ) (p c : ℤ) :
    IsLinkingValue (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]) p c ↔
      IsLinkingValue V p c := by
  rw [← isLinkingValue_transpose_iff, ← isLinkingValue_transpose_iff V,
    ← isLinkingValue_column_iff V.transpose ξ, fromBlocks_transpose, transpose_zero]
  have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).transpose = !![0, 1; 0, 0] := by decide
  rw [h]
  rfl

section Determinant

open Polynomial

variable [DecidableEq ι]

/-- A congruence keeps `det (t V - Vᵀ)`. -/
theorem det_smul_sub_congr (V P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    ((X : ℤ[X]) • (P.transpose * V * P).map C - (P.transpose * V * P).transpose.map C).det =
      ((X : ℤ[X]) • V.map C - V.transpose.map C).det := by
  have h : (X : ℤ[X]) • (P.transpose * V * P).map C - (P.transpose * V * P).transpose.map C =
      (P.map C).transpose * ((X : ℤ[X]) • V.map C - V.transpose.map C) * P.map C := by
    rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
    simp only [Matrix.map_mul, ← transpose_map, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hd : (P.map (C : ℤ →+* ℤ[X])).det * (P.map (C : ℤ →+* ℤ[X])).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, Int.isUnit_mul_self hP, map_one]
  rw [h, det_mul, det_mul, det_transpose, mul_right_comm, hd, one_mul]

/-- An enlargement by a column multiplies `det (t V - Vᵀ)` by `t`. -/
theorem det_smul_sub_column (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    ((X : ℤ[X]) • (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).map C -
      (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).transpose.map C).det =
      X * ((X : ℤ[X]) • V.map C - V.transpose.map C).det := by
  have h : (X : ℤ[X]) • (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).map C -
      (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).transpose.map C =
      fromBlocks 1 (of fun i j => ![0, -(X * C (ξ i))] j) 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) *
        fromBlocks ((X : ℤ[X]) • V.map C - V.transpose.map C) 0 (of fun i j => ![-C (ξ j), 0] i)
          !![0, X; -1, 0] := by
    rw [fromBlocks_multiply]
    ext (i | i) (j | j) : 2
    · simp [mul_apply, Fin.sum_univ_two]
    · fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp [det_fin_two, mul_comm]

/-- An enlargement by a row multiplies `det (t V - Vᵀ)` by `t`. -/
theorem det_smul_sub_row (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    ((X : ℤ[X]) • (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).map C -
      (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).transpose.map C).det =
      X * ((X : ℤ[X]) • V.map C - V.transpose.map C).det := by
  have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 0, 0].transpose := by decide
  have h' : ∀ {κ : Type _} [Fintype κ] [DecidableEq κ] (W : Matrix κ κ ℤ),
      ((X : ℤ[X]) • W.transpose.map C - W.transpose.transpose.map C).det =
        ((X : ℤ[X]) • W.map C - W.transpose.map C).det := fun W => by
    rw [← det_transpose]
    rfl
  rw [h, ← h' V, ← det_smul_sub_column V.transpose ξ, ← h', fromBlocks_transpose, transpose_zero,
    transpose_transpose]
  rfl

end Determinant

end Supplements
