/-
Isometries of the forms presented by Seifert matrices, written with representing matrices.
-/
import Canon.Lemmas.SEquivalence.Step
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Congruences and enlargements preserve the form of a Seifert matrix

An integer matrix `V` presents a module over the Laurent polynomials by `T V - Vᵀ`, and the form
on it is `(x, y) ↦ (1 - T) xᵀ (V - T Vᵀ)⁻¹ ȳ` modulo the Laurent polynomials.  An isometry of
two such forms is given by two matrices that are inverse to each other modulo the relations.

* `Matrix.seifertRel`, `Matrix.seifertForm`: the relations and the matrix of the form.
* `Matrix.HasSeifertIsometry`: an isometry, by matrices.
* `Matrix.isSEquivClosed_seifertIsometry`: to be isometric is preserved by the moves.
-/

open LaurentPolynomial

namespace Matrix

open Sum

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ]

/-- The relations `T V - Vᵀ` of a Seifert matrix. -/
noncomputable def seifertRel (V : Matrix ι ι ℤ) : Matrix ι ι ℤ[T;T⁻¹] :=
  (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of the presenting matrix. -/
theorem seifertRel_apply (V : Matrix ι ι ℤ) (i j : ι) :
    seifertRel V i j = T 1 * C (V i j) - C (V j i) :=
  rfl

/-- The determinant of `T V - Vᵀ` at `T = 1`. -/
theorem eval₂_one_det_seifertRel (V : Matrix ι ι ℤ) :
    eval₂ (RingHom.id ℤ) 1 (seifertRel V).det = (V - V.transpose).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [seifertRel_apply]

variable (K : Type) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The matrix `V - T Vᵀ` over a field. -/
noncomputable def seifertForm (V : Matrix ι ι ℤ) : Matrix ι ι K :=
  -((seifertRel V).map (algebraMap ℤ[T;T⁻¹] K)).transpose

omit [Fintype ι] [DecidableEq ι] in
/-- It is `V - T Vᵀ`. -/
theorem seifertForm_eq (V : Matrix ι ι ℤ) :
    seifertForm K V = (V.map C).map (algebraMap ℤ[T;T⁻¹] K) -
      algebraMap ℤ[T;T⁻¹] K (T 1) • (V.transpose.map C).map (algebraMap ℤ[T;T⁻¹] K) := by
  ext i j
  simp [seifertForm, seifertRel_apply, mul_comm, Algebra.smul_def]

/-- `V - T Vᵀ` is invertible if `det (V - Vᵀ)` is a unit. -/
theorem isUnit_det_seifertForm [IsFractionRing ℤ[T;T⁻¹] K] {V : Matrix ι ι ℤ}
    (hV : IsUnit (V - V.transpose).det) : IsUnit (seifertForm K V).det := by
  rw [seifertForm, det_neg, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine (isUnit_one.neg.pow _).mul (isUnit_iff_ne_zero.2 ?_)
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => hV.ne_zero ?_
  rw [← eval₂_one_det_seifertRel, h, map_zero]

/-- The form on representatives, with values in the field. -/
noncomputable def seifertFormPairing (V : Matrix ι ι ℤ) (X : Matrix ι κ ℤ[T;T⁻¹])
    (Y : Matrix ι μ ℤ[T;T⁻¹]) : Matrix κ μ K :=
  algebraMap ℤ[T;T⁻¹] K (1 - T 1) • ((X.map (algebraMap ℤ[T;T⁻¹] K)).transpose *
    (seifertForm K V)⁻¹ * (Y.map invert).map (algebraMap ℤ[T;T⁻¹] K))

/-- Matrices `X`, `X'` that are inverse isometries between the forms of `V` and `W`. -/
def HasSeifertIsometry (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) : Prop :=
  ∃ (X : Matrix κ ι ℤ[T;T⁻¹]) (X' : Matrix ι κ ℤ[T;T⁻¹]),
    (∃ Y, X * seifertRel V = seifertRel W * Y) ∧ (∃ Y, X' * seifertRel W = seifertRel V * Y) ∧
      (∃ Y, X * X' = 1 + seifertRel W * Y) ∧ (∃ Y, X' * X = 1 + seifertRel V * Y) ∧
      ∃ Y : Matrix ι ι ℤ[T;T⁻¹], seifertFormPairing K V 1 1 - seifertFormPairing K W X X =
        Y.map (algebraMap ℤ[T;T⁻¹] K)

variable {K}

omit [Fintype ι] [DecidableEq ι] in
/-- The involution turns `T V - Vᵀ` into a multiple of its transpose. -/
theorem map_invert_seifertRel (V : Matrix ι ι ℤ) :
    (seifertRel V).map invert = (-T (-1) : ℤ[T;T⁻¹]) • (seifertRel V).transpose := by
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  refine Matrix.ext fun i j => ?_
  simp only [map_apply, seifertRel_apply, map_sub, map_mul, invert_T, invert_C,
    smul_apply, transpose_apply, smul_eq_mul]
  linear_combination (C (V j i) : ℤ[T;T⁻¹]) * hT

omit [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- The involution commutes with products. -/
theorem map_invert_mul (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix κ μ ℤ[T;T⁻¹]) :
    (X * Y).map invert = X.map invert * Y.map invert := by
  ext i j
  simp [mul_apply, map_sum]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Inverting the variable is additive on matrices. -/
theorem map_invert_add (X Y : Matrix ι κ ℤ[T;T⁻¹]) :
    (X + Y).map invert = X.map invert + Y.map invert := by
  ext i j
  simp

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
/-- The form is additive in the first matrix. -/
theorem seifertFormPairing_add_left (V : Matrix ι ι ℤ) (X X' : Matrix ι κ ℤ[T;T⁻¹])
    (Y : Matrix ι μ ℤ[T;T⁻¹]) :
    seifertFormPairing K V (X + X') Y =
      seifertFormPairing K V X Y + seifertFormPairing K V X' Y := by
  simp only [seifertFormPairing, Matrix.map_add _ (map_add _), transpose_add, Matrix.add_mul,
    smul_add]

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
/-- The form is additive in the second matrix. -/
theorem seifertFormPairing_add_right (V : Matrix ι ι ℤ) (X : Matrix ι κ ℤ[T;T⁻¹])
    (Y Y' : Matrix ι μ ℤ[T;T⁻¹]) :
    seifertFormPairing K V X (Y + Y') =
      seifertFormPairing K V X Y + seifertFormPairing K V X Y' := by
  simp only [seifertFormPairing, Matrix.map_add _ (map_add _), Matrix.mul_add,
    smul_add]

omit [DecidableEq κ] [DecidableEq μ] in
/-- Representatives changed by matrices. -/
theorem seifertFormPairing_mul {κ' μ' : Type} [Fintype κ'] [Fintype μ'] (V : Matrix ι ι ℤ)
    (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix ι μ ℤ[T;T⁻¹]) (A : Matrix κ κ' ℤ[T;T⁻¹])
    (B : Matrix μ μ' ℤ[T;T⁻¹]) :
    seifertFormPairing K V (X * A) (Y * B) = (A.map (algebraMap ℤ[T;T⁻¹] K)).transpose *
      seifertFormPairing K V X Y * (B.map invert).map (algebraMap ℤ[T;T⁻¹] K) := by
  simp only [seifertFormPairing, Matrix.map_mul, transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

variable [IsFractionRing ℤ[T;T⁻¹] K]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [IsFractionRing ℤ[T;T⁻¹] K] in
/-- A multiplicative map sends multiples to multiples. -/
theorem map_smul_of_mul {R S : Type*} [Mul R] [Mul S] {f : R → S}
    (hf : ∀ a b, f (a * b) = f a * f b) (r : R) (M : Matrix ι κ R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun _ _ => hf _ _

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
/-- The form is integral if the left representative is a relation. -/
theorem seifertFormPairing_rel_left {V : Matrix ι ι ℤ} (hV : IsUnit (V - V.transpose).det)
    (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix ι μ ℤ[T;T⁻¹]) :
    seifertFormPairing K V (seifertRel V * X) Y =
      (-(1 - T 1 : ℤ[T;T⁻¹]) • (X.transpose * Y.map invert)).map (algebraMap ℤ[T;T⁻¹] K) := by
  rw [seifertFormPairing]
  have h : ((seifertRel V * X).map (algebraMap ℤ[T;T⁻¹] K)).transpose * (seifertForm K V)⁻¹ =
      -(X.map (algebraMap ℤ[T;T⁻¹] K)).transpose := by
    rw [Matrix.map_mul, transpose_mul, show ((seifertRel V).map (algebraMap _ K)).transpose =
      -seifertForm K V from (neg_neg _).symm, Matrix.mul_neg, Matrix.neg_mul,
      mul_nonsing_inv_cancel_right _ _ (isUnit_det_seifertForm K hV)]
  rw [h, neg_smul, Matrix.map_neg _ (map_neg _),
    map_smul_of_mul (map_mul _), Matrix.map_mul, transpose_map, Matrix.neg_mul, smul_neg]

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
/-- The form is integral if the right representative is a relation. -/
theorem seifertFormPairing_rel_right {V : Matrix ι ι ℤ} (hV : IsUnit (V - V.transpose).det)
    (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix ι μ ℤ[T;T⁻¹]) :
    seifertFormPairing K V X (seifertRel V * Y) =
      (((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) • (X.transpose * Y.map invert)).map
        (algebraMap ℤ[T;T⁻¹] K) := by
  rw [seifertFormPairing]
  have h : ((seifertRel V * Y).map invert).map (algebraMap ℤ[T;T⁻¹] K) =
      seifertForm K V * (algebraMap ℤ[T;T⁻¹] K (T (-1)) •
        (Y.map invert).map (algebraMap ℤ[T;T⁻¹] K)) := by
    rw [map_invert_mul, map_invert_seifertRel, Matrix.map_mul,
      map_smul_of_mul (map_mul _), transpose_map, seifertForm, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.smul_mul, map_neg, neg_smul, smul_neg]
  rw [h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_det_seifertForm K hV),
    map_smul_of_mul (map_mul _), Matrix.map_mul, transpose_map, Matrix.mul_smul, smul_smul,
    map_mul]

omit [IsFractionRing ℤ[T;T⁻¹] K] in
/-- `V` is isometric to itself. -/
theorem HasSeifertIsometry.refl (V : Matrix ι ι ℤ) : HasSeifertIsometry K V V := by
  exact ⟨1, 1, ⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, 0, by simp⟩

/-- Isometry is symmetric. -/
theorem HasSeifertIsometry.symm {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ}
    (hW : IsUnit (W - W.transpose).det)
    (h : HasSeifertIsometry K V W) : HasSeifertIsometry K W V := by
  obtain ⟨X, X', hX, hX', ⟨Y, hY⟩, hX'X, U, hU⟩ := h
  refine ⟨X', X, hX', hX, hX'X, ⟨Y, hY⟩, ?_⟩
  have h₁ : seifertFormPairing K W (X * X') (X * X') - seifertFormPairing K W 1 1 =
      (-(1 - T 1 : ℤ[T;T⁻¹]) • (Y.transpose * (X * X').map invert) +
        ((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) •
          ((1 : Matrix κ κ ℤ[T;T⁻¹]).transpose * Y.map invert)).map (algebraMap _ K) := by
    rw [Matrix.map_add _ (map_add _), ← seifertFormPairing_rel_left hW Y,
      ← seifertFormPairing_rel_right hW 1]
    nth_rewrite 1 [hY]
    rw [seifertFormPairing_add_left]
    nth_rewrite 1 [hY]
    rw [seifertFormPairing_add_right]
    abel
  have h₂ : seifertFormPairing K V X' X' - seifertFormPairing K W (X * X') (X * X') =
      (X'.transpose * U * X'.map invert).map (algebraMap _ K) := by
    have hVX : seifertFormPairing K V X' X' =
        (X'.map (algebraMap _ K)).transpose * seifertFormPairing K V 1 1 *
          (X'.map invert).map (algebraMap _ K) := by
      rw [← seifertFormPairing_mul, Matrix.one_mul]
    rw [hVX, seifertFormPairing_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, hU, Matrix.map_mul,
      Matrix.map_mul, transpose_map]
  refine ⟨-(X'.transpose * U * X'.map invert) - (-(1 - T 1 : ℤ[T;T⁻¹]) •
    (Y.transpose * (X * X').map invert) + ((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) •
      ((1 : Matrix κ κ ℤ[T;T⁻¹]).transpose * Y.map invert)), ?_⟩
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_neg _ (map_neg _), ← h₁, ← h₂]
  abel

omit [IsFractionRing ℤ[T;T⁻¹] K] in
/-- Isometry is transitive. -/
theorem HasSeifertIsometry.trans {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ} {U : Matrix μ μ ℤ}
    (h : HasSeifertIsometry K V W) (h' : HasSeifertIsometry K W U) :
    HasSeifertIsometry K V U := by
  obtain ⟨X, X', ⟨A, hA⟩, ⟨A', hA'⟩, ⟨B, hB⟩, ⟨B', hB'⟩, M, hM⟩ := h
  obtain ⟨Z, Z', ⟨D, hD⟩, ⟨D', hD'⟩, ⟨E, hE⟩, ⟨E', hE'⟩, N, hN⟩ := h'
  refine ⟨Z * X, X' * Z', ⟨D * A, ?_⟩, ⟨A' * D', ?_⟩, ⟨E + D * (B * Z'), ?_⟩,
    ⟨B' + A' * (E' * X), ?_⟩, M + X.transpose * N * X.map invert, ?_⟩
  · rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hD', ← Matrix.mul_assoc, hA', Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hB, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, hE, Matrix.mul_assoc (seifertRel W), ← Matrix.mul_assoc Z (seifertRel W),
      hD, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z', hE', Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, hB', Matrix.mul_assoc (seifertRel W),
      ← Matrix.mul_assoc X' (seifertRel W), hA', Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, transpose_map, ← hM, ← hN,
      Matrix.mul_sub, Matrix.sub_mul, ← seifertFormPairing_mul W 1 1 X X,
      ← seifertFormPairing_mul U Z Z X X, Matrix.one_mul]
    abel

/-- A congruence is an isometry. -/
theorem HasSeifertIsometry.of_congr (V : Matrix ι ι ℤ)
    (P : Matrix ι κ ℤ) (Q : Matrix κ ι ℤ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hV : IsUnit (V - V.transpose).det) :
    HasSeifertIsometry K V (P.transpose * V * P) := by
  set c : ℤ →+* ℤ[T;T⁻¹] := C
  have hrel : seifertRel (P.transpose * V * P) =
      (P.map c).transpose * seifertRel V * P.map c := by
    simp only [seifertRel, c, transpose_mul, transpose_transpose, Matrix.map_mul, transpose_map,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h₁ : P.map c * Q.map c = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero c) (map_one c)]
  have h₂ : Q.map c * P.map c = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero c) (map_one c)]
  refine ⟨(P.map c).transpose, (Q.map c).transpose, ⟨Q.map c, ?_⟩, ⟨P.map c, ?_⟩,
    ⟨0, ?_⟩, ⟨0, ?_⟩, 0, ?_⟩
  · rw [hrel, Matrix.mul_assoc _ (P.map c), h₁, Matrix.mul_one]
  · rw [hrel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, h₁, transpose_one,
      Matrix.one_mul]
  · rw [Matrix.mul_zero, add_zero, ← transpose_mul, h₂, transpose_one]
  · rw [Matrix.mul_zero, add_zero, ← transpose_mul, h₁, transpose_one]
  · rw [Matrix.map_zero _ (map_zero _), sub_eq_zero, seifertFormPairing, seifertFormPairing]
    congr 1
    set ρ := algebraMap ℤ[T;T⁻¹] K
    have hX : ((P.map c).transpose.map ρ).transpose = (P.map c).map ρ := by
      rw [transpose_map, transpose_transpose]
    have hXbar : ((P.map c).transpose.map invert).map ρ = ((P.map c).map ρ).transpose :=
      Matrix.ext fun i j => by simp [c]
    have hform : seifertForm K (P.transpose * V * P) =
        ((P.map c).map ρ).transpose * seifertForm K V * (P.map c).map ρ := by
      rw [seifertForm, hrel, seifertForm, Matrix.map_mul, Matrix.map_mul, transpose_mul,
        transpose_mul, transpose_map, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]
    have hright : seifertForm K (P.transpose * V * P) *
        ((Q.map c).map ρ * (seifertForm K V)⁻¹) = ((P.map c).map ρ).transpose := by
      rw [hform, Matrix.mul_assoc, ← Matrix.mul_assoc ((P.map c).map ρ) _ _, ← Matrix.map_mul,
        h₁, Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ (isUnit_det_seifertForm K hV), Matrix.mul_one]
    have hW : IsUnit (P.transpose * V * P - (P.transpose * V * P).transpose).det :=
      IsUnit.of_mul_eq_one _ (by
        rw [← det_mul, congr_skew_mul (mul_nonsing_inv _ hV) P Q hPQ hQP, det_one])
    rw [hX, hXbar, Matrix.map_one _ (map_zero ρ)
      (map_one ρ), transpose_one, Matrix.one_mul, Matrix.map_one _ (map_zero invert)
      (map_one invert), Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.mul_one,
      ← hright, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_det_seifertForm K hW),
      ← Matrix.mul_assoc, ← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero ρ) (map_one ρ),
      Matrix.one_mul]

/-- An enlargement by a block with an inverse that the other blocks do not see is an isometry. -/
theorem HasSeifertIsometry.of_blocks {V : Matrix ι ι ℤ}
    {W : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ} (hV : IsUnit (V - V.transpose).det)
    (hW : IsUnit (W - W.transpose).det) {B : Matrix ι (Fin 2) ℤ[T;T⁻¹]}
    {E : Matrix (Fin 2) ι ℤ[T;T⁻¹]} {D Di : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]}
    (hrel : seifertRel W = fromBlocks (seifertRel V) B E D) (hD : D * Di = 1)
    (h0 : B * Di * E = 0) : HasSeifertIsometry K V W := by
  have hDi : Di * D = 1 := mul_eq_one_comm.1 hD
  refine ⟨fromRows 1 0, fromCols 1 (-(B * Di)), ⟨fromRows 1 (-(Di * E)), ?_⟩,
    ⟨fromCols 1 0, ?_⟩, ⟨fromBlocks 0 0 0 (-Di), ?_⟩, ⟨0, ?_⟩, 0, ?_⟩
  · rw [hrel, fromRows_mul, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, h0, neg_zero, add_zero,
      Matrix.mul_neg, ← Matrix.mul_assoc, hD, Matrix.one_mul, add_neg_cancel]
  · rw [hrel, fromCols_mul_fromBlocks, mul_fromCols, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.neg_mul, h0, neg_zero, add_zero, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_assoc, hDi, Matrix.mul_one, add_neg_cancel]
  · rw [hrel, fromRows_mul_fromCols, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
    simp [hD]
  · rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_zero]
  · rw [Matrix.map_zero _ (map_zero _), sub_eq_zero, seifertFormPairing, seifertFormPairing]
    congr 1
    set ρ := algebraMap ℤ[T;T⁻¹] K
    have hform : seifertForm K W = fromBlocks (seifertForm K V) (-(E.map ρ).transpose)
        (-(B.map ρ).transpose) (-(D.map ρ).transpose) := by
      rw [seifertForm, hrel, fromBlocks_map, fromBlocks_transpose, fromBlocks_neg]
      rfl
    have hcorr : seifertForm K W * fromRows (seifertForm K V)⁻¹
        (-((Di.map ρ).transpose * (B.map ρ).transpose * (seifertForm K V)⁻¹)) =
        fromRows 1 0 := by
      have h1 : (E.map ρ).transpose * (Di.map ρ).transpose * (B.map ρ).transpose = 0 := by
        rw [← transpose_mul, ← transpose_mul, ← Matrix.map_mul, ← Matrix.map_mul,
          ← Matrix.mul_assoc, h0, Matrix.map_zero _ (map_zero ρ), transpose_zero]
      have h2 : (D.map ρ).transpose * (Di.map ρ).transpose = 1 := by
        rw [← transpose_mul, ← Matrix.map_mul, hDi, Matrix.map_one _ (map_zero ρ) (map_one ρ),
          transpose_one]
      rw [hform, fromBlocks_mul_fromRows, mul_nonsing_inv _ (isUnit_det_seifertForm K hV)]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, h1, h2,
        Matrix.zero_mul, Matrix.one_mul, add_zero, neg_add_cancel]
    have hmap : ((fromRows 1 0 : Matrix (ι ⊕ Fin 2) ι ℤ[T;T⁻¹]).map invert).map ρ =
        fromRows 1 0 := by
      ext (i | i) j <;> simp [one_apply, apply_ite]
    have hmap' : (fromRows 1 0 : Matrix (ι ⊕ Fin 2) ι ℤ[T;T⁻¹]).map ρ = fromRows 1 0 := by
      ext (i | i) j <;> simp [one_apply, apply_ite]
    rw [hmap, hmap', Matrix.map_one _ (map_zero invert) (map_one invert),
      Matrix.map_one _ (map_zero ρ) (map_one ρ), transpose_one, Matrix.one_mul, Matrix.mul_one]
    conv_rhs => rw [← hcorr]
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_det_seifertForm K hW), hcorr,
      transpose_fromRows, fromCols_mul_fromRows, transpose_one, transpose_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero]

/-- The skew form of an enlargement by a column has the same determinant. -/
theorem det_skew_enlargeCol (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    (enlargeCol V ξ - (enlargeCol V ξ).transpose).det = (V - V.transpose).det := by
  let _ : Invertible (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) :=
    ⟨!![0, -1; 1, 0], by decide, by decide⟩
  rw [show enlargeCol V ξ - (enlargeCol V ξ).transpose = fromBlocks (V - V.transpose)
      (of fun i j => ![ξ i, 0] j) (of fun i j => ![-ξ j, 0] i) !![0, 1; -1, 0] by
    ext (i | r) (j | s) <;> try fin_cases r
    all_goals (try fin_cases s)
    all_goals simp [enlargeCol], det_fromBlocks₂₂]
  rw [show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 by decide, one_mul]
  congr 1
  rw [sub_eq_self]
  ext i j
  show (_ * !![0, -1; 1, 0] * _ : Matrix ι ι ℤ) i j = 0
  simp [mul_apply, Fin.sum_univ_two]

/-- The skew form of an enlargement by a row has the same determinant up to sign. -/
theorem isUnit_det_skew_enlargeRow (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    IsUnit (enlargeRow V ξ - (enlargeRow V ξ).transpose).det ↔
      IsUnit (V - V.transpose).det := by
  rw [enlargeRow, transpose_transpose, ← neg_sub, det_neg, det_skew_enlargeCol,
    transpose_transpose, ← neg_sub, det_neg]
  simp [isUnit_one.neg.pow]

/-- An enlargement by a column is an isometry. -/
theorem HasSeifertIsometry.of_enlargeCol (V : Matrix ι ι ℤ) (ξ : ι → ℤ)
    (hV : IsUnit (V - V.transpose).det) : HasSeifertIsometry K V (enlargeCol V ξ) := by
  refine HasSeifertIsometry.of_blocks hV (by rwa [det_skew_enlargeCol])
    (B := of fun i j => ![T 1 * C (ξ i), 0] j) (E := of fun i j => ![-C (ξ j), 0] i)
    (D := !![0, T 1; -1, 0]) (Di := !![0, -1; T (-1), 0]) ?_ ?_ ?_
  · refine Matrix.ext fun x y => ?_
    rcases x with i | r <;> rcases y with j | s <;> try fin_cases r
    all_goals (try fin_cases s)
    all_goals simp [seifertRel_apply, enlargeCol]
  · refine Matrix.ext fun r s => ?_
    have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := (T_add 1 (-1)).symm.trans (by simp)
    fin_cases r <;> fin_cases s <;> simp [mul_apply, Fin.sum_univ_two, hT]
  · refine Matrix.ext fun i j => ?_
    simp [mul_apply, Fin.sum_univ_two]

/-- An enlargement by a row is an isometry. -/
theorem HasSeifertIsometry.of_enlargeRow (V : Matrix ι ι ℤ) (ξ : ι → ℤ)
    (hV : IsUnit (V - V.transpose).det) : HasSeifertIsometry K V (enlargeRow V ξ) := by
  refine HasSeifertIsometry.of_blocks hV ((isUnit_det_skew_enlargeRow V ξ).2 hV)
    (B := of fun i j => ![-C (ξ i), 0] j) (E := of fun i j => ![T 1 * C (ξ j), 0] i)
    (D := !![0, -1; T 1, 0]) (Di := !![0, T (-1); -1, 0]) ?_ ?_ ?_
  · refine Matrix.ext fun x y => ?_
    rcases x with i | r <;> rcases y with j | s <;> try fin_cases r
    all_goals (try fin_cases s)
    all_goals simp [seifertRel_apply, enlargeRow, enlargeCol]
  · refine Matrix.ext fun r s => ?_
    have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := (T_add 1 (-1)).symm.trans (by simp)
    fin_cases r <;> fin_cases s <;> simp [mul_apply, Fin.sum_univ_two, hT]
  · refine Matrix.ext fun i j => ?_
    simp [mul_apply, Fin.sum_univ_two]

open scoped Classical in
/-- **To be isometric is preserved by congruences and enlargements.** -/
theorem isSEquivClosed_seifertIsometry :
    IsSEquivClosed fun ι κ [Fintype ι] [Fintype κ] V W =>
      (IsUnit (V - V.transpose).det ↔ IsUnit (W - W.transpose).det) ∧
        (IsUnit (V - V.transpose).det → HasSeifertIsometry K V W) where
  symm h := ⟨h.1.symm, fun hW => (h.2 (h.1.2 hW)).symm hW⟩
  trans h h' := ⟨h.1.trans h'.1, fun hV => (h.2 hV).trans (h'.2 (h.1.1 hV))⟩
  congr {ι κ} _ _ dι dκ V P Q hPQ hQP := by
    obtain rfl : dι = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain rfl : dκ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    have hback : Q.transpose * (P.transpose * V * P) * Q = V := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one, ← Matrix.mul_assoc,
        ← transpose_mul, hPQ, transpose_one, Matrix.one_mul]
    refine ⟨⟨fun hV => ?_, fun hW => ?_⟩, fun hV => ?_⟩
    · exact IsUnit.of_mul_eq_one _ ((det_mul _ _).symm.trans ((congrArg det
        (congr_skew_mul (mul_nonsing_inv _ hV) P Q hPQ hQP)).trans det_one))
    · have h := (det_mul _ _).symm.trans ((congrArg det
        (congr_skew_mul (mul_nonsing_inv _ hW) Q P hQP hPQ)).trans det_one)
      rw [hback] at h
      exact IsUnit.of_mul_eq_one _ h
    · exact HasSeifertIsometry.of_congr V P Q hPQ hQP hV
  col {ι} _ V ξ := by
    have h : IsUnit (enlargeCol V ξ - (enlargeCol V ξ).transpose).det ↔
        IsUnit (V - V.transpose).det := by rw [det_skew_enlargeCol]
    refine ⟨?_, fun hV => ?_⟩
    · convert h.symm
    · convert HasSeifertIsometry.of_enlargeCol (K := K) V ξ hV
  row {ι} _ V ξ := by
    refine ⟨?_, fun hV => ?_⟩
    · convert (isUnit_det_skew_enlargeRow V ξ).symm
    · convert HasSeifertIsometry.of_enlargeRow (K := K) V ξ hV

end Matrix
