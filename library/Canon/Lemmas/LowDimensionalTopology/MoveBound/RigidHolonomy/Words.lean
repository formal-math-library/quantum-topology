/-
Words in generic two-by-two matrices and their first-order variations.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Size
import Mathlib.Algebra.DualNumber
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Words in generic matrices

A word in `n` generators is a product of generic two-by-two matrices and their adjugates, whose
entries are integer polynomials of degree at most the length and size at most two to that power.
At matrices of determinant one it is the image of the word, and at dual numbers the values of
polynomials carry their derivatives.

## Main results

* `LowDimensionalTopology.RigidHolonomy.map_word`
* `LowDimensionalTopology.RigidHolonomy.isSized_word`
* `LowDimensionalTopology.RigidHolonomy.aeval_tangent`

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial LowDimensionalTopology.RootBound
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.RigidHolonomy

variable {n : ℕ}

/-- The generic matrix of a generator. -/
def generic (j : Fin n) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n × Fin 2 × Fin 2) ℤ) :=
  Matrix.of fun a b => X (j, a, b)

/-- The generic matrix of a letter. -/
def letter (a : Fin n × Bool) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n × Fin 2 × Fin 2) ℤ) :=
  cond a.2 (generic a.1) (generic a.1).adjugate

/-- The generic matrix of a word. -/
def word (u : FreeGroup (Fin n)) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n × Fin 2 × Fin 2) ℤ) :=
  (u.toWord.map letter).prod

/-- **The value of a word** at matrices of determinant one. -/
theorem map_word {S : Type*} [CommRing S] (A : Fin n → Matrix.SpecialLinearGroup (Fin 2) S)
    {x : Fin n × Fin 2 × Fin 2 → S} (hx : ∀ j a b, x (j, a, b) = A j a b)
    (u : FreeGroup (Fin n)) (a b : Fin 2) :
    MvPolynomial.aeval x (word u a b) = (FreeGroup.lift A u) a b := by
  have hgen : ∀ j, (generic j).map (MvPolynomial.aeval x) = (A j).1 := fun j =>
    Matrix.ext fun a b => by simp [generic, hx]
  have hlist : ∀ L : List (Fin n × Bool), (L.map letter).prod.map (MvPolynomial.aeval x) =
      (L.map fun c => cond c.2 (A c.1) (A c.1)⁻¹).prod.1 := fun L => by
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.map_mul, ih,
        Matrix.SpecialLinearGroup.coe_mul]
      congr 1
      obtain ⟨j, e⟩ := c
      cases e
      · simp only [letter, cond_false, Matrix.SpecialLinearGroup.coe_inv]
        rw [← hgen, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, AlgHom.map_adjugate]
      · simp [letter, hgen]
  have h := congrFun (congrFun (hlist u.toWord) a) b
  rw [← FreeGroup.lift_mk, FreeGroup.mk_toWord] at h
  exact h

/-- **The size of a word.** -/
theorem isSized_word (u : FreeGroup (Fin n)) {K : ℕ} (hu : u.toWord.length ≤ K) (a b : Fin 2) :
    IsSized (word u a b) K (2 ^ K) := by
  have hletter : ∀ (c : Fin n × Bool) a b, IsSized (letter c a b) 1 1 := by
    rintro ⟨j, e⟩ a b
    cases e
    · simp only [letter, cond_false, Matrix.adjugate_fin_two]
      fin_cases a <;> fin_cases b <;>
        first
          | simpa [generic] using IsSized.var _
          | simpa [generic] using (IsSized.var _).neg
    · simpa [letter, generic] using IsSized.var (j, a, b)
  have hlist : ∀ (L : List (Fin n × Bool)) a b,
      IsSized ((L.map letter).prod a b) L.length (2 ^ L.length) := fun L => by
    induction L with
    | nil =>
      intro a b
      rw [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · simpa using IsSized.one
      · exact IsSized.zero _ _
    | cons c L ih =>
      intro a b
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons, Nat.add_comm,
        pow_add, pow_one]
      refine (IsSized.sum fun k _ => (hletter c a k).mul (ih k b)).mono le_rfl (le_of_eq ?_)
      simp
  exact (hlist _ a b).mono hu (Nat.pow_le_pow_right two_pos hu)

open TrivSqZeroExt in
/-- **Values at dual numbers.**  The second part is the derivative along the vector. -/
theorem aeval_tangent {σ : Type*} [Fintype σ] (x v : σ → ℂ) (p : MvPolynomial σ ℤ) :
    (MvPolynomial.aeval (fun i => (inl (x i) + inr (v i) : DualNumber ℂ)) p).fst =
        MvPolynomial.aeval x p ∧
      (MvPolynomial.aeval (fun i => (inl (x i) + inr (v i) : DualNumber ℂ)) p).snd =
        ∑ i, MvPolynomial.aeval x (pderiv i p) * v i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    constructor
    · simp only [map_add, fst_add, hp.1, hq.1]
    · simp only [map_add, snd_add, hp.2, hq.2, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    constructor
    · simp only [map_mul, aeval_X, fst_mul, hp.1, fst_add, fst_inl, fst_inr, add_zero]
    · simp only [map_mul, aeval_X, TrivSqZeroExt.snd_mul, hp.1, hp.2, fst_add, fst_inl, fst_inr,
        snd_add, snd_inl, snd_inr, add_zero, zero_add, smul_eq_mul, op_smul_eq_mul]
      simp [pderiv_X, Pi.single_apply, apply_ite, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      simp [mul_comm, mul_left_comm]

end LowDimensionalTopology.RigidHolonomy

end
