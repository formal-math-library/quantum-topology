import Canon.Lemmas.Links3.Proofs.Riemannian.RicciData
import Canon.Lemmas.Riemannian.Tensor.Inner
import Canon.Published3.Riemannian.TensorInner

/-!
# Inner products of tensors in an algebra of functions

The proofs on tensors compute in a commutative algebra of functions and contract all slots with a
matrix `G`.  If `G` is the inverse matrix of a metric, this is the inner product of covariant
tensors that the metric induces.

## Main results

* `Published3.Links.ComponentInner.inner_eq_tensorInner`: the two inner products at a point.
* `Published3.Links.ComponentInner.evalAt_inner`: for smooth functions on an open set and the
  Levi-Civita data of a metric, with slots numbered in any way.
-/

open TensorCalc Riemannian.Coord

namespace Published3.Links.ComponentInner

variable {n m : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- **The inner product at a point** is the contraction of all slots with the inverse metric. -/
theorem inner_eq_tensorInner (S T : Riemannian.CovariantTensor n m) (y : Space n) :
    TensorCalc.inner (Riemannian.inverseMetric g y) (fun I => S I y) (fun I => T I y) =
      Riemannian.tensorInner g S T y :=
  rfl

variable {U : Set (Space n)} {C : LeviCivita (Fin n) (smoothAlgebra U)}

/-- The matrix with which the indices are contracted is the inverse metric. -/
theorem evalAt_G (hC : LeviCivitaData.IsDataOf C g) (y : U) (a b : Fin n) :
    evalAt y (C.G a b) = Riemannian.inverseMetric g y a b := by
  have h : (Matrix.of fun i j => g y (vec i) (vec j)) * Matrix.of (fun i j => evalAt y (C.G i j)) =
      1 := by
    ext i k
    have h := congrArg (evalAt y) (C.g_mul_G i k)
    rw [map_sum, apply_ite (evalAt y), map_one, map_zero] at h
    simp only [map_mul, hC.evalAt_g] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h
  exact (congrFun₂ (Matrix.inv_eq_right_inv h) a b).symm

/-- **The inner product of the proofs**, for the Levi-Civita data of a metric `g` and tensors whose
slots are numbered by `e`, has the values of the inner product that `g` induces. -/
theorem evalAt_inner {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ Fin m)
    (hC : LeviCivitaData.IsDataOf C g) {T T' : (κ → Fin n) → smoothAlgebra U}
    {S S' : Riemannian.CovariantTensor n m} {y : U} (hT : ∀ I, evalAt y (T I) = S (I ∘ e.symm) y)
    (hT' : ∀ I, evalAt y (T' I) = S' (I ∘ e.symm) y) :
    evalAt y (TensorCalc.inner C.G T T') = Riemannian.tensorInner g S S' y := by
  have h : ∀ I : Fin m → Fin n, (fun s => I (e s)) ∘ e.symm = I := fun I =>
    funext fun s => congrArg I (e.apply_symm_apply s)
  rw [← inner_reindex e, map_inner, ← inner_eq_tensorInner, funext₂ (evalAt_G hC y)]
  simp only [reindex, hT, hT', h]

end Published3.Links.ComponentInner
