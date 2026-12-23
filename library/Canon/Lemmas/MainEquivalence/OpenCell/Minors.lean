import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.WeightMatrix
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# Minors of the matrix of a point

Let `V` be a representation with a basis of weight vectors of a torus, and let `l` be a cocharacter
of the torus.  A point of the attractor of `l` does not lower the value of `l` on the weights.  So
the minor of the matrix of a point on the weights with `l < e` is multiplicative for products with
the attractor of `l` on the left and with that of `-l` on the right.

## Main results

* `HopfAlgebra.WeightRep.lowMinor`: the minor.
* `HopfAlgebra.WeightRep.lowMinor_mul_left`, `HopfAlgebra.WeightRep.lowMinor_mul_right`.
-/

noncomputable section

open WithConv PositiveGradedBialgebra SatakeTheory.Parabolic
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n)

/-- The matrix of the inverse of a point of the torus. -/
theorem mat_torusPoint_inv {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    V.mat (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
      Matrix.diagonal fun i => t (ofAdd (-V.χ i)) := by
  refine left_inv_eq_right_inv (V.mat_inv_mul _) ?_
  rw [V.mat_torusPoint, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i => by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])

/-- The coefficients are homogeneous for the conjugation action of the torus. -/
theorem c_mem_grading (i j : Fin n) : V.c i j ∈ (innerAction φ).grading (V.χ i - V.χ j) := by
  rw [CharacterAction.mem_grading]
  change V.mat (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of H X) *
    CharacterAction.genericPoint * (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
      (AddMonoidAlgebra.of H X))⁻¹) i j = _
  rw [V.mat_mul, V.mat_mul, V.mat_torusPoint, V.mat_torusPoint_inv, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  change AddMonoidAlgebra.single (V.χ i) (1 : H) * AddMonoidAlgebra.single 0 (V.c i j) *
    AddMonoidAlgebra.single (-V.χ j) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
    mul_one, sub_eq_add_neg]

variable {l : X →+ ℤ} {R : Type u} [CommRing R] [Algebra k R]

/-- A point of the attractor of `l` does not lower the value of `l` on the weights. -/
theorem mat_eq_zero_of_attractor {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) {i j : Fin n}
    (h : l (V.χ i) < l (V.χ j)) : V.mat p i j = 0 :=
  pointHom_eq_zero_of_neg (innerAction φ) l hp (by rw [map_sub]; omega) (V.c_mem_grading i j)

/-- The matrix of a point of the opposite subgroup of points with limit `1`. -/
theorem mat_of_unipotent {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) {i j : Fin n}
    (h : l (V.χ j) ≤ l (V.χ i)) : V.mat u i j = if i = j then 1 else 0 := by
  rw [← levelIdeal_one] at hu
  have h1 := (forall_levelIdeal_iff (innerAction φ) (-l) 1 u).1 hu _ (by
    rw [AddMonoidHom.neg_apply, map_sub]; push_cast; omega) _ (V.c_mem_grading i j)
  refine Eq.trans (b := V.mat (1 : Points k H R) i j) h1 ?_
  rw [V.mat_one, Matrix.one_apply]

variable (l) in
/-- The minor of the matrix of a point on the weights on which `l` is less than `e`. -/
def lowMinor (e : ℤ) (g : Points k H R) : R :=
  ((V.mat g).toSquareBlockProp fun i => l (V.χ i) < e).det

/-- The minors of the unit. -/
theorem lowMinor_one (e : ℤ) : V.lowMinor l e (1 : Points k H R) = 1 := by
  refine Eq.trans (congrArg Matrix.det ?_) Matrix.det_one
  ext i j
  simp [V.mat_one, Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff]

/-- The minors are natural. -/
theorem lowMinor_pointsMap {S : Type u} [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S) (e : ℤ)
    (g : Points k H R) : V.lowMinor l e (pointsMap k H ψ g) = ψ (V.lowMinor l e g) := by
  rw [lowMinor, lowMinor, AlgHom.map_det]
  rfl

/-- A block of a product of two matrices, if one factor has no entries between the block and its
complement. -/
theorem toSquareBlockProp_mul {ν : Type*} [Fintype ν] (A B : Matrix ν ν R) (s : ν → Prop)
    [DecidablePred s]
    (h : ∀ i j r, s i → s j → ¬ s r → A i r * B r j = 0) :
    (A * B).toSquareBlockProp s = A.toSquareBlockProp s * B.toSquareBlockProp s := by
  ext i j
  change (A * B) i j = _
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype s fun r => A i r * B r j,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {r // ¬ s r})) fun r _ =>
      h i j r i.2 j.2 r.2, add_zero]
  rfl

/-- The minors are multiplicative for products with the attractor on the left. -/
theorem lowMinor_mul_left {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) (e : ℤ) (g : Points k H R) :
    V.lowMinor l e (p * g) = V.lowMinor l e p * V.lowMinor l e g := by
  rw [lowMinor, V.mat_mul, toSquareBlockProp_mul _ _ _ fun i j r hi _ hr => ?_, Matrix.det_mul]
  · rfl
  · rw [V.mat_eq_zero_of_attractor hp (by omega), zero_mul]

/-- The minors are multiplicative for products with the opposite attractor on the right. -/
theorem lowMinor_mul_right {q : Points k H R}
    (hq : ∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom q a = 0) (e : ℤ)
    (g : Points k H R) : V.lowMinor l e (g * q) = V.lowMinor l e g * V.lowMinor l e q := by
  rw [lowMinor, V.mat_mul, toSquareBlockProp_mul _ _ _ fun i j r _ hj hr => ?_, Matrix.det_mul]
  · rfl
  · rw [V.mat_eq_zero_of_attractor hq (by simp only [AddMonoidHom.neg_apply]; omega), mul_zero]

/-- The inverse of a point of a closed subgroup lies in it. -/
theorem forall_pointHom_inv {I : Ideal H} [I.IsHopfIdeal k] {p : Points k H R}
    (hp : ∀ a ∈ I, pointHom p a = 0) : ∀ a ∈ I, pointHom p⁻¹ a = 0 := by
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq I hp
  rw [← map_inv]
  exact fun a ha => subgroupPoints_vanish I _ ha

/-- The minors of the attractor are units. -/
theorem isUnit_lowMinor {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) (e : ℤ) :
    IsUnit (V.lowMinor l e p) :=
  .of_mul_eq_one _ (by rw [← V.lowMinor_mul_left hp e p⁻¹, mul_inv_cancel, lowMinor_one])

/-- The minors of the opposite subgroup of points with limit `1` are `1`. -/
theorem lowMinor_of_unipotent {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) (e : ℤ) :
    V.lowMinor l e u = 1 := by
  classical
  have h : ((V.mat u).toSquareBlockProp fun i => l (V.χ i) < e).BlockTriangular
      fun i => l (V.χ i) := fun i j hij => by
    change V.mat u i j = 0
    rw [V.mat_of_unipotent hu hij.le, if_neg fun h => hij.ne (by simp only [h])]
  rw [lowMinor, h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  refine Eq.trans (congrArg Matrix.det ?_) Matrix.det_one
  ext i j
  change V.mat u i.1 j.1 = _
  rw [V.mat_of_unipotent hu (j.2.trans i.2.symm).le]
  simp [Matrix.one_apply, Subtype.ext_iff]

end HopfAlgebra.WeightRep
