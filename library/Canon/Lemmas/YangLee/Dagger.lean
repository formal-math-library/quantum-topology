/-
The conjugate transpose on the Galois conjugates of the Fibonacci category.
-/
import Canon.Lemmas.FusionMat.Dagger
import Canon.YangLee.Category

/-!
# The dagger of the conjugated Fibonacci categories

* `YangLee.FibonacciConjugate.daggerCategory`: the conjugate transpose of matrices.
-/

noncomputable section

namespace YangLee.FibonacciConjugate

/-- The conjugate transpose of matrices is a dagger on every conjugated Fibonacci category. -/
instance daggerCategory (σ : ℂ →+* ℂ) : TensorCat.DaggerCategory (FibonacciConjugate σ).Obj :=
  FusionMat.daggerCategory (S := Fin 2)

end YangLee.FibonacciConjugate

end
