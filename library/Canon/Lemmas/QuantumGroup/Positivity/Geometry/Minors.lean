/-
The vector of all maximal minors of a family of vectors.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Vectors of minors

The minors of `k` vectors at all `k`-tuples of coordinates are the coordinates of their exterior
product, every one repeated with signs.  They are multiplied by the determinant when the vectors
are changed, and their Hermitian product is `k !` times the determinant of the products of the
vectors.

* `HodgeRiemann.tupleMinor`: the vector of minors.
* `HodgeRiemann.tupleMinor_changed`: under a change of the vectors.
* `HodgeRiemann.sum_conj_tupleMinor_mul`: the products of two vectors of minors.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace HodgeRiemann

variable {X : Type*} {k : ℕ}

/-- The minors of `k` vectors at all tuples of coordinates. -/
def tupleMinor (A : Fin k → X → ℂ) (f : Fin k → X) : ℂ :=
  (Matrix.of fun i j => A i (f j)).det

/-- A change of the vectors multiplies the minors by its determinant. -/
theorem tupleMinor_changed (P : Matrix (Fin k) (Fin k) ℂ) (A : Fin k → X → ℂ) :
    tupleMinor (fun i => ∑ l, P i l • A l) = P.det • tupleMinor A := by
  funext f
  rw [Pi.smul_apply, smul_eq_mul, tupleMinor, tupleMinor, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem conj_tupleMinor (A : Fin k → X → ℂ) (f : Fin k → X) :
    conj (tupleMinor A f) = tupleMinor (fun i x => conj (A i x)) f := by
  rw [tupleMinor, tupleMinor, RingHom.map_det]
  rfl

variable [Fintype X]

/-- The Hermitian product of two vectors of minors is `k !` times the determinant of the matrix
of the Hermitian products. -/
theorem sum_conj_tupleMinor_mul (A B : Fin k → X → ℂ) :
    ∑ f : Fin k → X, conj (tupleMinor A f) * tupleMinor B f =
      (k.factorial : ℂ) * (Matrix.of fun i j => ∑ x, conj (A i x) * B j x).det := by
  simp only [conj_tupleMinor]
  set A' : Fin k → X → ℂ := fun i x => conj (A i x) with hA'
  have hexp : (Matrix.of fun i j => ∑ x, A' i x * B j x).det =
      ∑ f : Fin k → X, (∏ i, A' i (f i)) * tupleMinor B f := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib,
      tupleMinor, Matrix.det_apply', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => by ring
  have hperm : ∀ (σ : Equiv.Perm (Fin k)) (f : Fin k → X),
      tupleMinor B (f ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * tupleMinor B f := fun σ f => by
    exact Matrix.det_permute' σ (Matrix.of fun i j => B i (f j))
  rw [show (Matrix.of fun i j => ∑ x, conj (A i x) * B j x).det =
    (Matrix.of fun i j => ∑ x, A' i x * B j x).det from rfl, hexp]
  have hA : ∀ f : Fin k → X, tupleMinor A' f =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A' i (f (σ i)) := fun f => by
    rw [tupleMinor, ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hone : ∀ σ : Equiv.Perm (Fin k),
      ∑ f : Fin k → X, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, A' i (f (σ i))) * tupleMinor B f =
        ∑ f : Fin k → X, (∏ i, A' i (f i)) * tupleMinor B f := fun σ => by
    refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl X)) _ _ fun f => ?_
    have he : (σ.symm.arrowCongr (Equiv.refl X)) f = f ∘ σ := rfl
    rw [he, hperm]
    simp only [Function.comp_apply]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hone σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end HodgeRiemann
