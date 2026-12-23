/-
Evaluation of operators on `plane ⊗ B` at the tensors with plane factor one.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# Matrices of operators that act by left multiplication at `1 ⊗ x`

* `ShortProofs.QuiverMoment.ActsBy`: the matrix of operators `W` takes `1 ⊗ x` to `1 ⊗ (V x)`.
* `ShortProofs.QuiverMoment.ActsBy.eval_row`: the value at `1 ⊗ 1` of the row of `ℓ`-th powers of
  the plane times such a matrix.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The matrix of operators `W` acts on the tensors `1 ⊗ x` as left multiplication by `V`. -/
def ActsBy {m n : ℕ} (W : Matrix (Fin m) (Fin n) (Module.End k (PlaneAlgebra q N ⊗[k] B)))
    (V : Matrix (Fin m) (Fin n) B) : Prop :=
  ∀ i j x, W i j (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (V i j * x)

/-- The images of a matrix under a homomorphism that acts so. -/
theorem actsBy_map {G : ReflectionAlgebra q N →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B)}
    {f : ReflectionAlgebra q N →ₐ[k] B}
    (h : ∀ r x, G r (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (f r * x)) {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ReflectionAlgebra q N)) : ActsBy (C.map G) (C.map f) :=
  fun i j x => h (C i j) x

/-- Products of such matrices. -/
theorem ActsBy.mul {m n o : ℕ}
    {W : Matrix (Fin m) (Fin n) (Module.End k (PlaneAlgebra q N ⊗[k] B))}
    {W' : Matrix (Fin n) (Fin o) (Module.End k (PlaneAlgebra q N ⊗[k] B))}
    {V : Matrix (Fin m) (Fin n) B} {V' : Matrix (Fin n) (Fin o) B} (h : ActsBy W V)
    (h' : ActsBy W' V') : ActsBy (W * W') (V * V') := fun i j x => by
  simp only [Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, h' _ _ _, h _ _ _,
    ← tmul_sum, Finset.sum_mul, mul_assoc]

variable (q N B ℓ) in
/-- The row of `ℓ`-th powers of the plane of the model. -/
def powerRow : Matrix (Fin 1) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B)) :=
  (modelGen q N B).map (· ^ ℓ)

/-- The value at `1 ⊗ 1` of the row of powers times such a matrix. -/
theorem ActsBy.eval_row
    {W : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B))}
    {V : Matrix (Fin N) (Fin N) B} (h : ActsBy W V) (j : Fin N) :
    (powerRow q N ℓ B * W) 0 j (1 ⊗ₜ 1) = ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] V i j := by
  simp only [Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, h _ _ _, mul_one,
    powerRow, Matrix.map_apply, modelGen_pow_apply]

/-- Two such rows agree only if the matrices do. -/
theorem ActsBy.eq_of_row_eq (hℓ : ℓ ≠ 0)
    {W W' : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B))}
    {V V' : Matrix (Fin N) (Fin N) B} (h : ActsBy W V) (h' : ActsBy W' V')
    (e : powerRow q N ℓ B * W = powerRow q N ℓ B * W') : V = V' := by
  refine Matrix.ext fun m j => sub_eq_zero.1 ?_
  refine eq_zero_of_sum_pow_tmul (q := q) (c := fun i => V i j - V' i j) hℓ ?_ m
  have ej := congrArg (fun F => F ((1 : PlaneAlgebra q N) ⊗ₜ[k] (1 : B)))
    (congrFun (congrFun e 0) j)
  simp only [h.eval_row, h'.eval_row] at ej
  simp only [tmul_sub, Finset.sum_sub_distrib, ej, sub_self]

end ShortProofs.QuiverMoment

end
