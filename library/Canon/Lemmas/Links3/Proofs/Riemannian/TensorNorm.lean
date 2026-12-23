import Canon.Lemmas.Links3.Proofs.Riemannian.ComponentInner
import Canon.Published3.Riemannian.TensorNorm

/-!
# The norm of a tensor in components

The norm `TensorCalc.tensorNorm` contracts all slots of a tensor with a matrix. If this is the
inverse matrix of a metric, it is the norm of covariant tensors that the metric induces.

## Main results

* `Published3.Links.TensorNorm.tensorNorm_eq`
-/

open TensorCalc Riemannian.Coord

namespace Published3.Links.TensorNorm

variable {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The norm at a point**, for a tensor whose slots are numbered by `e`, is the norm that the
metric induces. -/
theorem tensorNorm_eq (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (e : κ ≃ Fin m)
    (S : Riemannian.CovariantTensor n m) (y : Space n) :
    TensorCalc.tensorNorm (Riemannian.inverseMetric g y)
        (fun I : κ → Fin n => S (I ∘ e.symm) y) =
      Riemannian.tensorNorm g S y :=
  congrArg Real.sqrt (inner_reindex e.symm (fun I => S I y) fun I => S I y)

end Published3.Links.TensorNorm
