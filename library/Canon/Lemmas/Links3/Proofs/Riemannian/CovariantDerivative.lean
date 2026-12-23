import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Published3.Riemannian.CovariantTensor

/-!
# Covariant derivatives of tensors in coordinates

The tensors `Riemannian.Coord.Comp` of the computations in index notation are the official covariant
tensors in coordinates, and their covariant derivatives are the official ones.
-/

namespace Published3.Links.CovariantDerivative

open _root_.Riemannian

variable {n m : ℕ}

/-- **Covariant tensors in coordinates**: both versions are the functions of `m` indices and a point
of `ℝⁿ`. -/
theorem comp_eq (n m : ℕ) : Coord.Comp n m = Published3.Riemannian.CovariantTensor n m :=
  rfl

variable (g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ)

/-- **The covariant derivative** of a tensor is the official one. -/
theorem cov_eq (S : Coord.Comp n m) :
    Coord.cov g S = Published3.Riemannian.covariantDerivative g S :=
  rfl

/-- **The iterated covariant derivatives** of a tensor are the official ones. -/
theorem covIter_eq (k : ℕ) (S : Coord.Comp n m) :
    Coord.covIter g k S = Published3.Riemannian.iteratedCovariantDerivative g S k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (Coord.cov g) ih).trans (cov_eq g _)

end Published3.Links.CovariantDerivative
