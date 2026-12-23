/-
The pieces of the punctual Hilbert schemes by the number of generators.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.BasicOpen
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Torus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Idempotents in place of orthogonal projectors

An ideal in coordinates is an orthogonal projector, which is not a complex algebraic condition.
All idempotents with the kernel of a given one form an affine space, so the idempotents whose
kernels are the ideals with `k` generators form a quasi-affine complex algebraic set that retracts
onto the piece of these ideals and has, by the fixed points of the scalings of the affine spaces,
the same Euler characteristic with compact supports.  Hence the two Euler characteristics of a
piece agree.

## Main definitions

* `SkeinStructure.Constructible.coordMatrix`, `SkeinStructure.Constructible.columnBlock`.
* `SkeinStructure.Constructible.kernelOrtho`: the orthogonal projector with the same kernel.
* `SkeinStructure.Constructible.idempotentPiece`, `SkeinStructure.Constructible.framedPiece`.

## Main results

* `SkeinStructure.Constructible.eulerCharacteristic_generatorPiece`.
-/

open Set Matrix Module AlgebraicTopology
open scoped ComplexOrder
open _root_.PlaneCurve SkeinStructure.PlaneCurve

noncomputable section

namespace SkeinStructure.Constructible

variable {D : ℕ}

/-- The square matrix with the given complex coordinates. -/
def coordMatrix (x : (Fin D × Fin D) × Bool → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i k => complexCoord x (i, k)

/-- Three matrices side by side. -/
def columnBlock {R : Type*} (M : Fin 3 → Matrix (Fin D) (Fin D) R) :
    Matrix (Fin D) (Fin D × Fin 3) R :=
  Matrix.of fun a t => M t.2 a t.1

/-- The matrices side by side multiplied on the right by a block diagonal matrix. -/
theorem columnBlock_mul_blockDiagonal (M R : Fin 3 → Matrix (Fin D) (Fin D) ℂ) :
    columnBlock M * blockDiagonal R = columnBlock fun i => M i * R i := by
  ext a ⟨c, i⟩
  simp [columnBlock, Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

/-- The matrices side by side multiplied on the left. -/
theorem mul_columnBlock (g : Matrix (Fin D) (Fin D) ℂ) (M : Fin 3 → Matrix (Fin D) (Fin D) ℂ) :
    g * columnBlock M = columnBlock fun i => g * M i := by
  ext a ⟨c, i⟩
  simp [columnBlock, Matrix.mul_apply]

/-- The orthogonal projector with the kernel of an idempotent. -/
def kernelOrtho (e : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  1 - (1 - e) * ((1 - e) + (1 - e)ᴴ - 1)⁻¹

/-- The matrix inverted in the formula is invertible. -/
theorem det_ne_zero_of_idempotent {q : Matrix (Fin D) (Fin D) ℂ} (hq : q * q = q) :
    (q + qᴴ - 1).det ≠ 0 := by
  have hq' : qᴴ * qᴴ = qᴴ := by rw [← conjTranspose_mul, hq]
  have h : (q + qᴴ - 1) * (q + qᴴ - 1) = 1 + (q - qᴴ)ᴴ * (q - qᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hq, hq']
    abel
  have hpos : (1 + (q - qᴴ)ᴴ * (q - qᴴ)).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)
  intro h0
  have := hpos.det_pos
  rw [← h, det_mul, h0, mul_zero] at this
  exact lt_irrefl _ this

/-- The formula gives an orthogonal projector with the kernel of the idempotent. -/
theorem kernelOrtho_spec {e : Matrix (Fin D) (Fin D) ℂ} (he : e * e = e) :
    kernelOrtho e * kernelOrtho e = kernelOrtho e ∧ (kernelOrtho e)ᴴ = kernelOrtho e ∧
      kernelOrtho e * e = kernelOrtho e ∧ e * kernelOrtho e = e := by
  set q := 1 - e with hq
  have hqq : q * q = q := by
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, he, sub_self, sub_zero]
  set G := q + qᴴ - 1 with hG
  have hu : IsUnit G.det := (det_ne_zero_of_idempotent hqq).isUnit
  have hGG := nonsing_inv_mul G hu
  have hGG' := mul_nonsing_inv G hu
  have hq' : qᴴ * qᴴ = qᴴ := by rw [← conjTranspose_mul, hqq]
  have hGq : G * q = qᴴ * q := by
    simp only [G, add_mul, sub_mul, one_mul, hqq]
    abel
  have hqG : qᴴ * G = qᴴ * q := by
    simp only [G, mul_add, mul_sub, mul_one, hq']
    abel
  have hGH : Gᴴ = G := by
    simp only [G, conjTranspose_sub, conjTranspose_add, conjTranspose_conjTranspose,
      conjTranspose_one]
    abel
  have hswap : G⁻¹ * qᴴ = q * G⁻¹ :=
    calc G⁻¹ * qᴴ = G⁻¹ * (qᴴ * G) * G⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hGG', Matrix.mul_one]
      _ = G⁻¹ * (G * q) * G⁻¹ := by rw [hqG, hGq]
      _ = q * G⁻¹ := by rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
  set P := q * G⁻¹ with hP
  have hPq : P * q = q := by
    rw [← hswap, Matrix.mul_assoc, ← hGq, ← Matrix.mul_assoc, hGG, Matrix.one_mul]
  have hPH : Pᴴ = P := by rw [hP, conjTranspose_mul, conjTranspose_nonsing_inv, hGH, hswap]
  have hPP : P * P = P := by
    conv_lhs => arg 2; rw [hP]
    rw [← Matrix.mul_assoc, hPq]
  have hqP : q * P = P := by rw [hP, ← Matrix.mul_assoc, hqq]
  have hk : kernelOrtho e = 1 - P := rfl
  have he' : e = 1 - q := by simp [q]
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_sub, sub_mul, mul_one, one_mul, hPP, sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one, hPH]
  · rw [he']
    simp only [mul_sub, sub_mul, mul_one, one_mul, hPq, sub_self, sub_zero]
  · rw [he']
    simp only [mul_sub, sub_mul, mul_one, one_mul, hqP, sub_self, sub_zero]

/-- An orthogonal projector with the kernel of an idempotent is given by the formula. -/
theorem kernelOrtho_eq {e p : Matrix (Fin D) (Fin D) ℂ} (he : e * e = e)
    (hp' : pᴴ = p) (hpe : p * e = p) (hep : e * p = e) : kernelOrtho e = p := by
  obtain ⟨-, h₂, h₃, h₄⟩ := kernelOrtho_spec he
  refine eq_of_mul_eq_of_mul_eq h₂ hp' ?_ ?_
  · have h : kernelOrtho e * p = kernelOrtho e := by
      conv_lhs => rw [← h₃]
      rw [Matrix.mul_assoc, hep, h₃]
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul, h₂, hp'] at h'
    have h'' : p * kernelOrtho e = p := by
      conv_lhs => rw [← hpe]
      rw [Matrix.mul_assoc, h₄, hpe]
    rw [h, ← h', h'']
  · have h : p * kernelOrtho e = p := by
      conv_lhs => rw [← hpe]
      rw [Matrix.mul_assoc, h₄, hpe]
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul, h₂, hp'] at h'
    have h'' : kernelOrtho e * p = kernelOrtho e := by
      conv_lhs => rw [← h₃]
      rw [Matrix.mul_assoc, hep, h₃]
    rw [h, ← h', h'']

variable {f : convergentSeries} {l N k : ℕ} (B : Basis (Fin D) ℂ (Truncation f N))

/-- Multiplication by a coordinate in the truncation, as a matrix. -/
def stabMatrix (i : Fin 2) : Matrix (Fin D) (Fin D) ℂ :=
  LinearMap.toMatrix B B (LinearMap.mulLeft ℂ (truncationX f N i))

/-- The condition that the kernel of `e` is an ideal with `k` generators. -/
def IsGeneratorKernel (k : ℕ) (e : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ i, e * stabMatrix B i * (1 - e) = 0) ∧ (columnBlock (spanBlock B e)).rank + k = D

/-- Idempotents with one kernel satisfy the condition together. -/
theorem IsGeneratorKernel.of_same_kernel {e e' : Matrix (Fin D) (Fin D) ℂ}
    (h : IsGeneratorKernel B k e) (he : e * e = e) (he' : e' * e' = e') (h₁ : e' * e = e')
    (h₂ : e * e' = e) : IsGeneratorKernel B k e' := by
  have key : ∀ e e' : Matrix (Fin D) (Fin D) ℂ, e * e = e → e' * e' = e' → e' * e = e' →
      e * e' = e → (∀ i, e * stabMatrix B i * (1 - e) = 0) →
      (∀ i, e' * stabMatrix B i * (1 - e') = 0) ∧
        (columnBlock (spanBlock B e')).rank ≤ (columnBlock (spanBlock B e)).rank := by
    intro e e' he he' h₁ h₂ hst
    have hone : (1 - e) * (1 - e') = 1 - e' := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, h₂]
      abel
    have hzero : ∀ i, e' * stabMatrix B i * (1 - e') = 0 := fun i => by
      calc e' * stabMatrix B i * (1 - e')
          = e' * (e * stabMatrix B i * (1 - e)) * (1 - e') := by
            rw [← Matrix.mul_assoc e' (e * stabMatrix B i), ← Matrix.mul_assoc e' e, h₁,
              Matrix.mul_assoc (e' * stabMatrix B i), hone]
        _ = 0 := by rw [hst i, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨hzero, ?_⟩
    have hblock : columnBlock (spanBlock B e') = (1 + e' - e) * columnBlock (spanBlock B e) *
        blockDiagonal ![1, 1 - e', 1 - e'] := by
      rw [mul_columnBlock, columnBlock_mul_blockDiagonal]
      congr 1
      funext i
      have hside : ∀ j, stabMatrix B j * (1 - e') =
          (1 + e' - e) * (stabMatrix B j * (1 - e)) * (1 - e') := fun j => by
        rw [Matrix.mul_assoc (1 + e' - e), Matrix.mul_assoc (stabMatrix B j), hone]
        have h0 : e * (stabMatrix B j * (1 - e')) = 0 := by
          rw [← hone, ← Matrix.mul_assoc (stabMatrix B j), ← Matrix.mul_assoc e,
            ← Matrix.mul_assoc e, hst j, Matrix.zero_mul]
        have h0' : e' * (stabMatrix B j * (1 - e')) = 0 := by
          rw [← Matrix.mul_assoc, hzero j]
        rw [sub_mul, add_mul, Matrix.one_mul, h0, h0', add_zero, sub_zero]
      fin_cases i
      · show e' = (1 + e' - e) * e * 1
        rw [Matrix.mul_one, sub_mul, add_mul, Matrix.one_mul, h₁, he]
        abel
      · exact hside 0
      · exact hside 1
    rw [hblock]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  obtain ⟨hst, hr⟩ := h
  obtain ⟨hst', hle⟩ := key e e' he he' h₁ h₂ hst
  exact ⟨hst', (Nat.add_right_cancel_iff).2
    (le_antisymm hle (key e' e he' he h₂ h₁ hst').2) ▸ hr⟩

/-- A piece is cut out by the condition on the projector. -/
theorem mem_generatorPiece_iff (hlN : l < N) {x : Fin D × Fin D × Bool → ℝ} :
    x ∈ generatorPiece B l k ↔
      x ∈ grassmannianSet D l ∧ IsGeneratorKernel B k (toMatrix x) := by
  have hrank : (residualMatrix B x).rank = (columnBlock (spanBlock B (toMatrix x))).rank := by
    rw [← rank_conjTranspose (residualMatrix B x),
      ← rank_submatrix (columnBlock (spanBlock B (toMatrix x))) (Equiv.refl _)
        (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))]
    congr 1
    ext a b
    simp [residualMatrix, columnBlock]
  rw [generatorPiece_eq hlN, mem_ofPred_eq, mem_idealPiece_iff, hrank, IsGeneratorKernel,
    and_assoc]
  rfl

/-- The idempotents whose kernels are the ideals of colength `l` with `k` generators. -/
def idempotentPiece (l k : ℕ) : Set ((Fin D × Fin D) × Bool → ℝ) :=
  {x | coordMatrix x * coordMatrix x = coordMatrix x ∧ (coordMatrix x).trace = l ∧
    IsGeneratorKernel B k (coordMatrix x)}

/-- The idempotent piece is quasi-affine. -/
theorem exists_isComplexAlgebraic_idempotentPiece (hk : k ≤ D) :
    ∃ (V : Set ((Fin D × Fin D) × Bool → ℝ))
      (s : Finset (MvPolynomial (Fin D × Fin D) ℂ)),
      IsComplexAlgebraic V ∧ idempotentPiece B l k = nonvanishingLocus V s := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, D = r + k := ⟨D - k, by omega⟩
  set E : Matrix (Fin (r + k)) (Fin (r + k)) (MvPolynomial (Fin (r + k) × Fin (r + k)) ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j) with hE
  set A : Fin 2 → Matrix (Fin (r + k)) (Fin (r + k)) (MvPolynomial (Fin (r + k) × Fin (r + k)) ℂ) :=
    fun i => (stabMatrix B i).map MvPolynomial.C with hA
  set M := columnBlock ![E, A 0 * (1 - E), A 1 * (1 - E)] with hM
  have hev : ∀ x, E.map (MvPolynomial.eval (complexCoord x)) = coordMatrix x := fun x => by
    ext i j
    simp [E, coordMatrix]
  have hAev : ∀ x i, (A i).map (MvPolynomial.eval (complexCoord (ι := Fin (r + k) × Fin (r + k)) x)) =
      stabMatrix B i := fun x i => by
    ext a b
    simp [A]
  have hsub : ∀ x, (1 - E).map (MvPolynomial.eval (complexCoord x)) = 1 - coordMatrix x := fun x => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hev]
  have hMev : ∀ x, M.map (MvPolynomial.eval (complexCoord x)) =
      columnBlock (spanBlock B (coordMatrix x)) := fun x => by
    have h : ∀ i, ((![E, A 0 * (1 - E), A 1 * (1 - E)] : Fin 3 → _) i).map
        (MvPolynomial.eval (complexCoord x)) = spanBlock B (coordMatrix x) i := fun i => by
      fin_cases i
      · exact hev x
      · show (A 0 * (1 - E)).map _ = _
        rw [Matrix.map_mul, hAev, hsub]
        rfl
      · show (A 1 * (1 - E)).map _ = _
        rw [Matrix.map_mul, hAev, hsub]
        rfl
    ext a ⟨c, i⟩
    exact congrFun (congrFun (h i) a) c
  refine ⟨{x | ∀ p ∈ (Finset.univ.image fun t : Fin (r + k) × Fin (r + k) => (E * E - E) t.1 t.2) ∪
      {E.trace - MvPolynomial.C (l : ℂ)} ∪
      (Finset.univ.image fun t : Fin 2 × Fin (r + k) × Fin (r + k) =>
        (E * A t.1 * (1 - E)) t.2.1 t.2.2) ∪
      (Finset.univ.image fun t : (Fin (r + 1) → Fin (r + k)) ×
        (Fin (r + 1) → Fin (r + k) × Fin 3) => (M.submatrix t.1 t.2).det),
      MvPolynomial.eval (complexCoord x) p = 0},
    Finset.univ.image fun t : (Fin r → Fin (r + k)) × (Fin r → Fin (r + k) × Fin 3) =>
      (M.submatrix t.1 t.2).det, ⟨_, rfl⟩, ?_⟩
  ext x
  have hdet : ∀ {s : ℕ} (u : Fin s → Fin (r + k)) (w : Fin s → Fin (r + k) × Fin 3),
      MvPolynomial.eval (complexCoord x) (M.submatrix u w).det =
        ((columnBlock (spanBlock B (coordMatrix x))).submatrix u w).det := fun u w => by
    rw [RingHom.map_det, ← hMev]
    rfl
  have hstab : ∀ i a b, MvPolynomial.eval (complexCoord x) ((E * A i * (1 - E)) a b) =
      (coordMatrix x * stabMatrix B i * (1 - coordMatrix x)) a b := fun i a b => by
    rw [← hsub x, ← hev x, ← hAev x i, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  have hidem : ∀ a b, MvPolynomial.eval (complexCoord x) ((E * E) a b - E a b) =
      (coordMatrix x * coordMatrix x) a b - coordMatrix x a b := fun a b => by
    rw [← hev x, ← Matrix.map_mul, map_sub]
    rfl
  have htr : MvPolynomial.eval (complexCoord x) (E.trace - MvPolynomial.C (l : ℂ)) =
      (coordMatrix x).trace - l := by
    rw [map_sub, MvPolynomial.eval_C, ← hev x, Matrix.trace, Matrix.trace, map_sum]
    rfl
  simp only [idempotentPiece, IsGeneratorKernel, nonvanishingLocus, mem_ofPred_eq,
    Finset.forall_mem_union, Finset.forall_mem_image, Finset.exists_mem_image, Finset.mem_univ,
    true_and, forall_const, Prod.forall, Prod.exists, Finset.mem_singleton, forall_eq, htr,
    hidem, hstab, hdet, sub_eq_zero, Matrix.sub_apply, ← Matrix.ext_iff, Matrix.zero_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, (rank_le_iff_det_submatrix_eq_zero _ r).1 (by omega)⟩, ?_⟩
    rcases r with _ | r'
    · exact ⟨Fin.elim0, Fin.elim0, by rw [Matrix.det_fin_zero]; exact one_ne_zero⟩
    · by_contra! hall
      have := (rank_le_iff_det_submatrix_eq_zero _ r').2 hall
      omega
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, u, w, hne⟩
    refine ⟨h1, h2, h3, ?_⟩
    have hle := (rank_le_iff_det_submatrix_eq_zero _ r).2 h4
    have hge := (rank_of_det_ne_zero hne).symm.trans_le (rank_submatrix_le _ u w)
    rw [Fintype.card_fin] at hge
    omega

/-- The coordinates of the first of two matrices, as a point of the piece. -/
def leftPart (z : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ) : Fin D × Fin D × Bool → ℝ :=
  fun t => z (Sum.inl (t.1, t.2.1), t.2.2)

/-- The second of two matrices. -/
def rightPart (z : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => complexCoord z (Sum.inr (i, j))

/-- Two matrices as coordinates. -/
def pairPoint (p v : Matrix (Fin D) (Fin D) ℂ) :
    ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ :=
  realCoord (Sum.elim (fun t => p t.1 t.2) fun t => v t.1 t.2)

/-- The first matrix of a pair is read back. -/
theorem leftPart_pairPoint (p v : Matrix (Fin D) (Fin D) ℂ) :
    leftPart (pairPoint p v) = matrixCoord p := by
  funext ⟨i, j, b⟩
  cases b <;> rfl

/-- The second matrix of a pair is read back. -/
theorem rightPart_pairPoint (p v : Matrix (Fin D) (Fin D) ℂ) : rightPart (pairPoint p v) = v := by
  ext i j
  simp [rightPart, pairPoint]

/-- A pair is determined by its two matrices. -/
theorem pairPoint_leftPart_rightPart (z : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ) :
    pairPoint (toMatrix (leftPart z)) (rightPart z) = z := by
  rw [← realCoord_complexCoord z]
  refine congrArg realCoord (funext fun t => ?_)
  rcases t with t | t <;> simp [rightPart, leftPart, toMatrix, complexCoord]

/-- A point of a piece with a matrix moving its projector among the idempotents of one kernel. -/
def framedPiece (l k : ℕ) : Set (((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ) :=
  {z | leftPart z ∈ generatorPiece B l k ∧
    toMatrix (leftPart z) * rightPart z = 0 ∧ rightPart z * toMatrix (leftPart z) = rightPart z}

/-- The framed piece is constructible. -/
theorem isConstructible_framedPiece (hlN : l < N) :
    IsConstructible (framedPiece B l k) := by
  classical
  let Pu : Matrix (Fin D) (Fin D) (MvPolynomial (((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool) ℂ) := Matrix.of fun i j =>
    MvPolynomial.X (Sum.inl (i, j), false) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inl (i, j), true)
  let Vu : Matrix (Fin D) (Fin D) (MvPolynomial (((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool) ℂ) := Matrix.of fun i j =>
    MvPolynomial.X (Sum.inr (i, j), false) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (i, j), true)
  have h₁ : IsConstructible (leftPart ⁻¹' generatorPiece B l k) :=
    (isConstructible_generatorPiece hlN k).preimage_coordMap
      (fun t : Fin D × Fin D × Bool =>
      ((Sum.inl (t.1, t.2.1), t.2.2) : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool))
  have h₂ := (isAlgebraic_setOf_eval_eq_zero
    ((Finset.univ.image fun t : Fin D × Fin D => (Pu * Vu) t.1 t.2) ∪
      Finset.univ.image fun t : Fin D × Fin D => (Vu * Pu - Vu) t.1 t.2)).isConstructible
  convert h₁.inter h₂ using 1
  ext z
  have hP : Pu.map (MvPolynomial.eval fun j => (z j : ℂ)) = toMatrix (leftPart z) := by
    ext i j
    simp [Pu, leftPart, toMatrix, Complex.ext_iff]
  have hV : Vu.map (MvPolynomial.eval fun j => (z j : ℂ)) = rightPart z := by
    ext i j
    simp [Vu, rightPart, complexCoord, Complex.ext_iff]
  have e₁ : ∀ a b, MvPolynomial.eval (fun j => (z j : ℂ)) ((Pu * Vu) a b) =
      (toMatrix (leftPart z) * rightPart z) a b := fun a b => by
    rw [← hP, ← hV, ← Matrix.map_mul, Matrix.map_apply]
  have e₂ : ∀ a b, MvPolynomial.eval (fun j => (z j : ℂ)) ((Vu * Pu) a b - Vu a b) =
      (rightPart z * toMatrix (leftPart z)) a b - rightPart z a b := fun a b => by
    rw [← hP, ← hV, ← Matrix.map_mul, map_sub]
    rfl
  simp only [framedPiece, mem_ofPred_eq, mem_inter_iff, mem_preimage, Finset.forall_mem_union,
    Finset.forall_mem_image, Finset.mem_univ, forall_const, Prod.forall, e₁, e₂,
    Matrix.sub_apply, sub_eq_zero, ← Matrix.ext_iff, Matrix.zero_apply]

/-- **The pieces.** The ideals of colength `l` with `k` generators have homology of finite type,
and their Euler characteristic is the one with compact supports. -/
theorem eulerCharacteristic_generatorPiece (hlN : l < N) :
    (∃ n, IsHomologyFinite ↥(generatorPiece B l k) n) ∧
      eulerCharacteristic ↥(generatorPiece B l k) = chi (generatorPiece B l k) := by
  classical
  by_cases hk : k ≤ D
  swap
  · have h : generatorPiece B l k = ∅ := by
      ext x
      rw [mem_generatorPiece_iff B hlN, IsGeneratorKernel]
      simp only [mem_empty_iff_false, iff_false, not_and]
      intro _ _
      omega
    rw [h]
    exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, by rw [eulerCharacteristic_of_isEmpty, chi_empty]⟩
  obtain ⟨V, s, hV, hY⟩ := exists_isComplexAlgebraic_idempotentPiece (l := l) B hk
  obtain ⟨⟨n, hn⟩, hχ⟩ := hV.eulerCharacteristic_nonvanishingLocus s
  have hYc := isConstructible_nonvanishingLocus hV.isAlgebraic.isConstructible s
  rw [← hY] at hn hχ hYc
  set X' := framedPiece B l k
  have hX'c : IsConstructible X' := isConstructible_framedPiece B hlN
  have hmem : ∀ z ∈ X', (toMatrix (leftPart z) + rightPart z) * (toMatrix (leftPart z) + rightPart z) =
      toMatrix (leftPart z) + rightPart z ∧
        toMatrix (leftPart z) * (toMatrix (leftPart z) + rightPart z) = toMatrix (leftPart z) ∧
        (toMatrix (leftPart z) + rightPart z) * toMatrix (leftPart z) =
          toMatrix (leftPart z) + rightPart z := by
    rintro z ⟨hz, h1, h2⟩
    have hp := ((mem_generatorPiece_iff B hlN).1 hz).1.1
    have hvv : rightPart z * rightPart z = 0 := by
      conv_lhs => arg 1; rw [← h2]
      rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [add_mul, mul_add, mul_add, hp, h1, h2, hvv, add_zero, add_zero]
    · rw [mul_add, hp, h1, add_zero]
    · rw [add_mul, hp, h2]
  let F : ((Fin D × Fin D) × Bool → ℝ) → ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ :=
    fun x => pairPoint (kernelOrtho (coordMatrix x)) (coordMatrix x - kernelOrtho (coordMatrix x))
  let G : (((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ) → (Fin D × Fin D) × Bool → ℝ :=
    fun z => realCoord fun t => complexCoord z (Sum.inl t) + complexCoord z (Sum.inr t)
  have hG : ∀ z, coordMatrix (G z) = toMatrix (leftPart z) + rightPart z := fun z => by
    ext i j
    simp [G, coordMatrix, rightPart]
    rfl
  have hFm : MapsTo F (idempotentPiece B l k) X' := by
    rintro x ⟨he, htr, hgen⟩
    obtain ⟨h1, h2, h3, h4⟩ := kernelOrtho_spec he
    refine ⟨?_, ?_, ?_⟩
    · rw [leftPart_pairPoint, mem_generatorPiece_iff B hlN, toMatrix_matrixCoord]
      refine ⟨?_, hgen.of_same_kernel B he h1 h3 h4⟩
      rw [grassmannianSet, mem_preimage, toMatrix_matrixCoord]
      refine ⟨h1, h2, ?_⟩
      rw [← h3, Matrix.trace_mul_comm, h4, htr]
    · rw [leftPart_pairPoint, toMatrix_matrixCoord, rightPart_pairPoint, mul_sub, h3, h1, sub_self]
    · rw [leftPart_pairPoint, toMatrix_matrixCoord, rightPart_pairPoint, sub_mul, h1, h4]
  have hGm : MapsTo G X' (idempotentPiece B l k) := by
    rintro z hz
    obtain ⟨h1, h2, h3⟩ := hmem z hz
    obtain ⟨hp, hgen⟩ := (mem_generatorPiece_iff B hlN).1 hz.1
    have htr : (toMatrix (leftPart z)).trace = (l : ℂ) := hp.2.2
    refine ⟨by rw [hG]; exact h1, ?_, ?_⟩
    · rw [hG, ← h3, Matrix.trace_mul_comm, h2, htr]
    · rw [hG]
      exact hgen.of_same_kernel B hp.1 h1 h3 h2
  have hGF : ∀ x ∈ idempotentPiece B l k, G (F x) = x := fun x _ => by
    rw [← realCoord_complexCoord x]
    refine congrArg realCoord (funext fun t => ?_)
    simp [F, pairPoint, coordMatrix]
  have hFG : ∀ z ∈ X', F (G z) = z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hmem z hz
    have hk' : kernelOrtho (coordMatrix (G z)) = toMatrix (leftPart z) := by
      rw [hG]
      exact kernelOrtho_eq h1 ((mem_generatorPiece_iff B hlN).1 hz.1).1.2.1 h2 h3
    show pairPoint _ _ = z
    rw [hk', hG, add_sub_cancel_left, pairPoint_leftPart_rightPart]
  have hcoord : ∀ i j, IsRationalOn (fun x => coordMatrix x i j) (idempotentPiece B l k) :=
    fun i j => IsRationalOn.coord _ ((i, j), false) ((i, j), true)
  have hone : ∀ i j, IsRationalOn (fun x => (1 - coordMatrix x) i j) (idempotentPiece B l k) :=
    fun i j => (IsRationalOn.const ((1 : Matrix (Fin D) (Fin D) ℂ) i j) _).sub (hcoord i j)
  have hcore : ∀ i j, IsRationalOn
      (fun x => (((1 - coordMatrix x) + (1 - coordMatrix x)ᴴ - 1 : Matrix (Fin D) (Fin D) ℂ)) i j) (idempotentPiece B l k) :=
    fun i j => ((hone i j).add (hone j i).conj).sub
      (IsRationalOn.const ((1 : Matrix (Fin D) (Fin D) ℂ) i j) _)
  have hker : ∀ i j, IsRationalOn (fun x => kernelOrtho (coordMatrix x) i j)
      (idempotentPiece B l k) := fun i j => by
    refine (IsRationalOn.const ((1 : Matrix (Fin D) (Fin D) ℂ) i j) _).sub
      (IsRationalOn.matrix_mul hone (IsRationalOn.nonsingInv hcore fun x hx => ?_) i j)
    exact det_ne_zero_of_idempotent (by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hx.1, sub_self, sub_zero])
  have hFr : IsRegularOn F (idempotentPiece B l k) := by
    refine isRegularOn_realCoord fun t => ?_
    rcases t with ⟨i, j⟩ | ⟨i, j⟩
    · exact hker i j
    · exact (hcoord i j).sub (hker i j)
  have hGr : IsRegularOn G X' := isRegularOn_realCoord fun t =>
    (IsRationalOn.coord _ (Sum.inl t, false) (Sum.inl t, true)).add
      (IsRationalOn.coord _ (Sum.inr t, false) (Sum.inr t, true))
  let hYX : ↥(idempotentPiece B l k) ≃ₜ X' :=
    { toFun := fun x => ⟨F x, hFm x.2⟩
      invFun := fun z => ⟨G z, hGm z.2⟩
      left_inv := fun x => Subtype.ext (hGF x x.2)
      right_inv := fun z => Subtype.ext (hFG z z.2)
      continuous_toFun := hFr.1.domRestrict.subtype_mk _
      continuous_invFun := hGr.1.domRestrict.subtype_mk _ }
  have hleft : Continuous (leftPart (D := D)) := continuous_pi fun t => continuous_apply _
  have hright : Continuous (rightPart (D := D)) := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inr (i, j))).comp continuous_complexCoord
  have hpair : Continuous fun y : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ =>
      pairPoint y.1 y.2 := continuous_realCoord.comp (continuous_pi fun t => by
    rcases t with t | t
    · exact continuous_fst.matrix_elem t.1 t.2
    · exact continuous_snd.matrix_elem t.1 t.2)
  have hto : Continuous (toMatrix : (Fin D × Fin D × Bool → ℝ) → _) :=
    continuous_pi fun i => continuous_pi fun j =>
      ((Complex.continuous_ofReal.comp (continuous_apply (i, j, false))).add
        ((Complex.continuous_ofReal.comp (continuous_apply (i, j, true))).mul
          (continuous_const (y := Complex.I)))).congr fun x =>
        Complex.ext (by simp [toMatrix]) (by simp [toMatrix])
  let proj : C(X', generatorPiece B l k) :=
    ⟨fun z => ⟨leftPart z.1, z.2.1⟩, (hleft.comp continuous_subtype_val).subtype_mk _⟩
  have hsect : ∀ x : generatorPiece B l k, pairPoint (toMatrix x.1) 0 ∈ X' := fun x => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [leftPart_pairPoint, rightPart_pairPoint,
      matrixCoord_toMatrix, Matrix.mul_zero, Matrix.zero_mul]
    exact x.2
  let sect : C(generatorPiece B l k, X') :=
    ⟨fun x => ⟨pairPoint (toMatrix x.1) 0, hsect x⟩,
      (hpair.comp ((hto.comp continuous_subtype_val).prodMk continuous_const)).subtype_mk _⟩
  have hscale : ∀ (c : ℝ) (z : X'), pairPoint (toMatrix (leftPart z.1)) ((c : ℂ) • rightPart z.1)
      ∈ X' := fun c z => by
    obtain ⟨h0, h1, h2⟩ := z.2
    refine ⟨?_, ?_, ?_⟩
    · rwa [leftPart_pairPoint, matrixCoord_toMatrix]
    · rw [leftPart_pairPoint, matrixCoord_toMatrix, rightPart_pairPoint, Matrix.mul_smul, h1,
        smul_zero]
    · rw [leftPart_pairPoint, matrixCoord_toMatrix, rightPart_pairPoint, Matrix.smul_mul, h2]
  let hX'P : ContinuousMap.HomotopyEquiv X' (generatorPiece B l k) :=
    { toFun := proj
      invFun := sect
      left_inv := ⟨{
        toFun := fun y => ⟨_, hscale (y.1 : ℝ) y.2⟩
        continuous_toFun := by
          have h2 : Continuous fun y : unitInterval × X' => y.2.1 :=
            continuous_subtype_val.comp continuous_snd
          have hc : Continuous fun y : unitInterval × X' => ((y.1 : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
          exact (hpair.comp ((hto.comp (hleft.comp h2)).prodMk
            (hc.smul (hright.comp h2)))).subtype_mk _
        map_zero_left := fun z => by
          apply Subtype.ext
          show pairPoint _ _ = pairPoint _ _
          simp [proj]
        map_one_left := fun z => by
          apply Subtype.ext
          show pairPoint _ _ = z.1
          simp [pairPoint_leftPart_rightPart] }⟩
      right_inv := by
        have h : proj.comp sect = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext <| by
          show leftPart (pairPoint (toMatrix x.1) 0) = x.1
          rw [leftPart_pairPoint, matrixCoord_toMatrix]
        rw [h] }
  have hchi : chi X' = chi (generatorPiece B l k) := by
    let w : (Fin D × Fin D) ⊕ (Fin D × Fin D) → ℤ := Sum.elim (fun _ => 0) fun _ => 1
    have hinv : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X', torusAct w t z ∈ X' := by
      rintro t - z ⟨h0, h1, h2⟩
      have hl' : leftPart (torusAct w t z) = leftPart z := by
        funext ⟨i, j, b⟩
        cases b <;> simp [leftPart, torusAct, w, realCoord, complexCoord]
      have hr' : rightPart (torusAct w t z) = t • rightPart z := by
        ext i j
        simp [rightPart, torusAct, w]
      exact ⟨hl' ▸ h0, by rw [hl', hr', Matrix.mul_smul, h1, smul_zero],
        by rw [hl', hr', Matrix.smul_mul, h2]⟩
    rw [chi_eq_chi_fixed hX'c hinv]
    have hfix : ∀ z : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ,
        (∀ i, w i ≠ 0 → complexCoord z i = 0) ↔ rightPart z = 0 := fun z => by
      simp [w, rightPart, ← Matrix.ext_iff]
    have hzc : IsConstructible {z : ((Fin D × Fin D) ⊕ (Fin D × Fin D)) × Bool → ℝ |
        ∀ i, w i ≠ 0 → complexCoord z i = 0} := by
      have h := (IsComplexAlgebraic.isAlgebraic (ι := (Fin D × Fin D) ⊕ (Fin D × Fin D))
        ⟨(Finset.univ.filter fun i => w i ≠ 0).image MvPolynomial.X, rfl⟩).isConstructible
      convert h using 1
      ext z
      simp only [mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, MvPolynomial.eval_X]
    refine chi_eq_of_bijOn (hX'c.inter hzc) (isConstructible_generatorPiece hlN k) leftPart
      (fun x => pairPoint (toMatrix x) 0)
      (isRegularOn_coordMap (fun t : Fin D × Fin D × Bool => (Sum.inl (t.1, t.2.1), t.2.2)) _) ?_
      ⟨fun z hz => ?_, fun x _ => by
        show leftPart (pairPoint (toMatrix x) 0) = x
        rw [leftPart_pairPoint, matrixCoord_toMatrix]⟩
      (fun z hz => hz.1.1) fun x hx => ⟨?_, ?_⟩
    · refine isRegularOn_realCoord fun t => ?_
      rcases t with ⟨i, j⟩ | t
      · exact IsRationalOn.coord _ (i, j, false) (i, j, true)
      · exact IsRationalOn.const 0 _
    · show pairPoint (toMatrix (leftPart z)) 0 = z
      rw [← (hfix z).1 hz.2, pairPoint_leftPart_rightPart]
    · simp only [framedPiece, X', mem_ofPred_eq, leftPart_pairPoint, rightPart_pairPoint,
        matrixCoord_toMatrix]
      exact ⟨hx, Matrix.mul_zero _, Matrix.zero_mul _⟩
    · exact (hfix _).2 (rightPart_pairPoint _ _)
  refine ⟨⟨n, (hn.of_homeomorph hYX).of_homotopyEquiv hX'P.symm⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homotopyEquiv hX'P, ← eulerCharacteristic_eq_of_homeomorph hYX,
    hχ, ← hchi]
  exact chi_eq_of_bijOn hYc hX'c F G hFr hGr ⟨hGF, hFG⟩ hFm hGm

end SkeinStructure.Constructible

end
