/-
Algebras with dual bases are Frobenius algebras.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Dual bases for a linear form on an algebra

A linear form `τ` on an algebra that is free of finite rank over a commutative ring makes it a
Frobenius algebra if there are dual bases for `(x, y) ↦ τ (x y)`.  They exist if the matrix of the
form is triangular, and they stay dual bases after a base change.

## Main results

* `Algebra.exists_dual_of_triangular`: dual bases for a triangular form.
* `Algebra.existsUnique_mul_of_dual`: every functional is `x ↦ τ (x c)` for exactly one `c`.
* `Algebra.exists_form_baseChange`: the form after a base change.
* `Algebra.form_mul_comm_baseChange`: it is a trace if the form is one.
-/

open Module TensorProduct

namespace Algebra

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- **Dual bases for a triangular form.** -/
theorem exists_dual_of_triangular {Γ : Type*} [LinearOrder Γ] (τ : A →ₗ[R] R) (x y : ι → A)
    (d : ι → Γ) (h : ∀ i, IsUnit (τ (x i * y i)))
    (h' : ∀ i j, i ≠ j → τ (x i * y j) ≠ 0 → d j < d i) :
    ∃ z : ι → A, ∀ i j, τ (x i * z j) = if i = j then 1 else 0 := by
  let M : Matrix ι ι R := .of fun i j => τ (x i * y j)
  have hM : M.BlockTriangular (OrderDual.toDual ∘ d) := fun i j hij => by
    by_contra h0
    exact lt_asymm (OrderDual.toDual_lt_toDual.1 hij) (h' i j (fun h => hij.ne (by rw [h])) h0)
  have hdet : IsUnit M.det := by
    rw [hM.det]
    refine IsUnit.prod_iff.2 fun a _ => ?_
    have h1 : M.toSquareBlock (OrderDual.toDual ∘ d) a = .diagonal fun i => τ (x i * y i) := by
      ext i j
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · rw [hij]
        rfl
      · by_contra h0
        exact (h' i j (fun h => hij (Subtype.ext h)) h0).ne
          (OrderDual.toDual.injective (j.2.trans i.2.symm))
    rw [h1, Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun i _ => h i
  refine ⟨fun j => ∑ k, M⁻¹ k j • y k, fun i j => ?_⟩
  rw [← Matrix.one_apply, ← M.mul_nonsing_inv hdet, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rfl

variable {τ : A →ₗ[R] R} {y : ι → A}

/-- **Frobenius algebras**: for a form with dual bases every functional is `x ↦ τ (x c)`, for
exactly one `c`. -/
theorem existsUnique_mul_of_dual (e : Basis ι R A)
    (h : ∀ i j, τ (e i * y j) = if i = j then 1 else 0) (f : A →ₗ[R] R) :
    ∃! c, ∀ x, f x = τ (x * c) := by
  have hf (g : A →ₗ[R] R) : ∃ c, ∀ x, g x = τ (x * c) := by
    refine ⟨∑ j, g (e j) • y j, fun x => ?_⟩
    refine LinearMap.congr_fun (f := g) (g := τ ∘ₗ LinearMap.mulRight R _) (e.ext fun i => ?_) x
    simp [Finset.mul_sum, h]
  refine existsUnique_of_exists_of_unique (hf f) fun c c' hc hc' => ?_
  let Φ : A →ₗ[R] A := e.equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => τ ∘ₗ LinearMap.mulLeft R (e i)
  have := Module.Finite.of_basis e
  refine OrzechProperty.injective_of_surjective_endomorphism Φ (fun a => ?_)
    (congrArg e.equivFun.symm (funext fun i => (hc (e i)).symm.trans (hc' (e i))))
  obtain ⟨c, hc⟩ := hf (e.constr R (e.equivFun a))
  refine ⟨c, e.equivFun.symm_apply_eq.2 (funext fun i => (hc (e i)).symm.trans ?_)⟩
  rw [e.constr_basis]

/-- **The form after a base change** has dual bases. -/
theorem exists_form_baseChange (e : Basis ι R A)
    (h : ∀ i j, τ (e i * y j) = if i = j then 1 else 0) (S : Type*) [CommRing S] [Algebra R S] :
    ∃ τ' : S ⊗[R] A →ₗ[S] S, (∀ a, τ' (1 ⊗ₜ a) = algebraMap R S (τ a)) ∧
      ∀ f : S ⊗[R] A →ₗ[S] S, ∃! c, ∀ x, f x = τ' (x * c) := by
  refine ⟨(AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ τ.baseChange S, fun a => ?_,
    existsUnique_mul_of_dual (Algebra.TensorProduct.basis S e) (y := fun j => 1 ⊗ₜ y j)
      fun i j => ?_⟩
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp only [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      LinearMap.comp_apply, LinearMap.baseChange_tmul, h]
    split_ifs <;> simp

/-- A base change of a form `τ` with `τ (a b) = τ (b a)` has this property. -/
theorem form_mul_comm_baseChange (h : ∀ a b, τ (a * b) = τ (b * a)) {S : Type*} [CommRing S]
    [Algebra R S] {τ' : S ⊗[R] A →ₗ[S] S} (hτ : ∀ a, τ' (1 ⊗ₜ a) = algebraMap R S (τ a))
    (x y : S ⊗[R] A) : τ' (x * y) = τ' (y * x) := by
  have h1 (s : S) (a : A) : τ' (s ⊗ₜ a) = s * algebraMap R S (τ a) := by
    rw [← hτ, ← smul_eq_mul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  induction x with
  | zero => rw [zero_mul, mul_zero]
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | tmul s a =>
    induction y with
    | zero => rw [zero_mul, mul_zero]
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | tmul t b =>
      rw [TensorProduct.tmul_mul_tmul, TensorProduct.tmul_mul_tmul, h1, h1, h, mul_comm s t]

end Algebra
