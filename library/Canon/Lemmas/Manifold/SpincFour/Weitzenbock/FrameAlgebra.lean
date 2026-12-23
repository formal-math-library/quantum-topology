/-
Algebra of unitary Clifford families of two by two matrices, as block operators on spinors.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameFour
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.MatrixOp
import Canon.Lemmas.Riemannian.Weitzenbock.Clifford
import Mathlib.Data.Matrix.Block

/-!
# Clifford families as block matrices

For matrices `P a` with `(P a)ᴴ P b + (P b)ᴴ P a = 2 δ a b` the blocks `(0, -(P a)ᴴ; P a, 0)` are
Clifford generators on `ℂ² ⊕ ℂ²`.

## Main results

* `Matrix.IsUnitaryClifford.isClifford`: the block operators satisfy the Clifford relations.
* `Matrix.IsUnitaryClifford.trace_eq_zero`: `(P a)ᴴ P b` is traceless for `a ≠ b`.
* `Matrix.IsUnitaryClifford.exists_eq_smul_one`: a pair `(T, T')` with `T' P a = P a T` for all
  `a` is a scalar pair.
* `Matrix.IsUnitaryClifford.eq_zero_of_intertwine`: it is zero if `T` is traceless.
-/

open Matrix Manifold.SpincFour

noncomputable section

namespace Matrix

/-- The block matrix of Clifford multiplication on `S⁺ ⊕ S⁻`. -/
def cliffordBlock (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 (-Aᴴ) A 0

namespace IsUnitaryClifford

variable {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (h : IsUnitaryClifford P)
include h

/-- The relations on the other side. -/
theorem mul_conjTranspose_add (a b : Fin 4) :
    P a * (P b)ᴴ + P b * (P a)ᴴ = if a = b then 2 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, h.self_mul_conjTranspose, one_add_one_eq_two]
  · rw [if_neg hab]
    have h1 := congrArg (fun M => P a * M * (P a)ᴴ) ((h a b).trans (if_neg hab))
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [← h1]
    have e1 := h.self_mul_conjTranspose a
    calc P a * (P b)ᴴ + P b * (P a)ᴴ
        = (P a * (P b)ᴴ) * (P a * (P a)ᴴ) + (P a * (P a)ᴴ) * (P b * (P a)ᴴ) := by
          rw [e1, Matrix.mul_one, Matrix.one_mul]
      _ = P a * ((P a)ᴴ * P b + (P b)ᴴ * P a) * (P a)ᴴ := by noncomm_ring

/-- A product of two distinct members is skew. -/
theorem conjTranspose_mul_swap {a b : Fin 4} (hab : a ≠ b) :
    (P b)ᴴ * P a = -((P a)ᴴ * P b) :=
  eq_neg_of_add_eq_zero_right ((h a b).trans (if_neg hab))

/-- Two products with one common member anticommute. -/
theorem anticomm {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    (P a)ᴴ * P b * ((P a)ᴴ * P e) = -((P a)ᴴ * P e * ((P a)ᴴ * P b)) := by
  have e1 := h.self_mul_conjTranspose a
  have k : ∀ c, c ≠ a → ∀ d, (P a)ᴴ * P c * ((P a)ᴴ * P d) = -((P c)ᴴ * P d) := fun c hc d => by
    rw [show (P a)ᴴ * P c = -((P c)ᴴ * P a) from h.conjTranspose_mul_swap hc,
      Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P a) ((P a)ᴴ), e1, Matrix.one_mul]
  rw [k b hab.symm e, k e hae.symm b, neg_neg, h.conjTranspose_mul_swap hbe]

/-- Products of two distinct members are traceless. -/
theorem trace_eq_zero {a b : Fin 4} (hab : a ≠ b) : ((P a)ᴴ * P b).trace = 0 := by
  obtain ⟨e, hae, hbe⟩ : ∃ e : Fin 4, a ≠ e ∧ b ≠ e := by
    revert a b; decide
  set W := (P a)ᴴ * P b
  set Z := (P a)ᴴ * P e
  have hZ : Zᴴ * Z = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (P a), h.self_mul_conjTranspose, Matrix.one_mul, h.conjTranspose_mul_self]
  have hZ' : Z * Zᴴ = 1 := mul_eq_one_comm.1 hZ
  have h1 : (Zᴴ * (W * Z)).trace = W.trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, hZ', Matrix.mul_one]
  rw [h.anticomm hab hae hbe, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc, hZ,
    Matrix.one_mul] at h1
  linear_combination -(1 / 2 : ℂ) * h1

/-- A pair intertwined by all members is a scalar pair. -/
theorem exists_eq_smul_one {T T' : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ a, T' * P a = P a * T) : ∃ c : ℂ, T = c • 1 ∧ T' = c • 1 := by
  have hT0 : T = (P 0)ᴴ * T' * P 0 := by
    rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.one_mul]
  have hcomm : ∀ b, T * ((P 0)ᴴ * P b) = (P 0)ᴴ * P b * T := fun b => by
    rw [Matrix.mul_assoc _ (P b) T, ← hT b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P 0) ((P 0)ᴴ), h.self_mul_conjTranspose, Matrix.one_mul]
  have hu : ∀ b, IsUnit ((P 0)ᴴ * P b) := fun b =>
    IsUnit.mul ⟨⟨_, _, h.conjTranspose_mul_self 0, h.self_mul_conjTranspose 0⟩, rfl⟩
      ⟨⟨_, _, h.self_mul_conjTranspose b, h.conjTranspose_mul_self b⟩, rfl⟩
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_anticommuting (hu 1) (hu 2)
    (h.anticomm (by decide) (by decide) (by decide)) (hcomm 1) (hcomm 2)
  refine ⟨c, hc, ?_⟩
  calc T' = T' * (P 0 * (P 0)ᴴ) := by rw [h.self_mul_conjTranspose, Matrix.mul_one]
    _ = P 0 * T * (P 0)ᴴ := by rw [← Matrix.mul_assoc, hT]
    _ = c • 1 := by rw [hc]; simp [h.self_mul_conjTranspose]

/-- A pair intertwined by all members with first component traceless vanishes. -/
theorem eq_zero_of_intertwine {T T' : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ a, T' * P a = P a * T) (htr : T.trace = 0) : T = 0 ∧ T' = 0 := by
  obtain ⟨c, hc, hc'⟩ := h.exists_eq_smul_one hT
  have : c = 0 := by
    rw [hc] at htr
    simpa using htr
  simp [hc, hc', this]

/-- The block operators satisfy the Clifford relations. -/
theorem isClifford :
    Riemannian.Weitzenbock.IsClifford fun a => matrixOp (cliffordBlock (P a)) := by
  intro a b
  rw [← map_mul, ← map_mul, ← map_add, ← map_one matrixOp, ← map_smul]
  refine congrArg matrixOp ?_
  simp only [cliffordBlock, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, h a b,
    h.mul_conjTranspose_add a b]
  by_cases hab : a = b
  · simp only [hab, if_true]
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [two_smul, one_add_one_eq_two]
  · simp [hab]

end IsUnitaryClifford

/-- Block Clifford matrices are skew. -/
theorem conjTranspose_cliffordBlock (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (cliffordBlock A)ᴴ = -cliffordBlock A := by
  simp [cliffordBlock, fromBlocks_conjTranspose, fromBlocks_neg]

end Matrix
