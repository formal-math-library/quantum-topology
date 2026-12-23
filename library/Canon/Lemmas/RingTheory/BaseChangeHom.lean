/-
Algebra maps out of base changes of algebras that need not be commutative.
-/
import Mathlib.RingTheory.IsTensorProduct

/-!
# Algebra maps out of base changes

Let the algebra `A` over `R` be the base change of the algebra `U` over `Z`, and let `S` be an
algebra over `R`.  The algebras need not be commutative.

## Main results

* `IsBaseChange.exists_algHom`: algebra maps out of `A`.
* `IsBaseChange.exists_algHom_tensor`: algebra maps out of `S ⊗ A`.
* `Algebra.TensorProduct.exists_algHom_one_tmul`: the map from `U` to `S ⊗ A`.
-/

open TensorProduct

variable {k Z R S U A B : Type*} [CommRing Z] [CommRing R] [Algebra Z R] [CommRing S] [Algebra R S]
  [Algebra Z S] [IsScalarTower Z R S] [Ring U] [Algebra Z U] [Ring A] [Algebra Z A] [Algebra R A]
  [IsScalarTower Z R A] [Ring B]

/-- **Algebra maps out of a base change.** -/
theorem IsBaseChange.exists_algHom {j : U →ₐ[Z] A} (hj : IsBaseChange R j.toLinearMap)
    [Algebra R B] [Algebra Z B] [IsScalarTower Z R B] (l : U →ₐ[Z] B) :
    ∃ l' : A →ₐ[R] B, ∀ u, l' (j u) = l u := by
  have h (u) : hj.lift l.toLinearMap (j u) = l u := hj.lift_eq _ u
  refine ⟨AlgHom.ofLinearMap (hj.lift l.toLinearMap) ?_ fun a b => ?_, h⟩
  · rw [← map_one j, h, map_one]
  · induction a using hj.inductionOn with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
    | smul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
    | tmul u =>
      induction b using hj.inductionOn with
      | zero => simp
      | add a a' ha ha' => rw [mul_add, map_add, ha, ha', map_add, mul_add]
      | smul r a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
      | tmul v =>
        change hj.lift l.toLinearMap (j u * j v) = hj.lift l.toLinearMap (j u) *
          hj.lift l.toLinearMap (j v)
        rw [← map_mul, h, h, h, map_mul]

/-- Algebra maps out of a base change in two steps. -/
theorem IsBaseChange.exists_algHom_tensor {j : U →ₐ[Z] A} (hj : IsBaseChange R j.toLinearMap)
    [Algebra S B] {l : U →+* B}
    (hl : ∀ z, l (algebraMap Z U z) = algebraMap S B (algebraMap Z S z)) :
    ∃ l' : S ⊗[R] A →ₐ[S] B, ∀ u, l' (1 ⊗ₜ j u) = l u := by
  let _ : Algebra R B := Algebra.compHom B (algebraMap R S)
  have : IsScalarTower R S B := .of_algebraMap_eq fun r => rfl
  let _ : Algebra Z B := Algebra.compHom B (algebraMap Z S)
  have : IsScalarTower Z R B := .of_algebraMap_eq fun z =>
    congrArg (algebraMap S B) (IsScalarTower.algebraMap_apply Z R S z)
  obtain ⟨l₂, hl₂⟩ := hj.exists_algHom { l with commutes' := hl }
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId S B) l₂ fun s a =>
    Algebra.commute_algebraMap_left s _, fun u => ?_⟩
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul, hl₂]
  rfl

/-- The map of an algebra over `Z` to its base change to `S` by way of `R`. -/
theorem Algebra.TensorProduct.exists_algHom_one_tmul [CommRing k] [Algebra k Z] [Algebra k R] [Algebra k S]
    [IsScalarTower k R S] [IsScalarTower k Z S] [Algebra k U] [IsScalarTower k Z U]
    (j : U →ₐ[Z] A) : ∃ i : U →ₐ[k] S ⊗[R] A, ∀ u, i u = 1 ⊗ₜ j u := by
  have h (z : Z) : (1 : S) ⊗ₜ[R] j (algebraMap Z U z) = algebraMap S _ (algebraMap Z S z) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Z R A, IsScalarTower.algebraMap_apply Z R S,
      ← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R S (S ⊗[R] A)]
  exact ⟨{
    toFun u := 1 ⊗ₜ j u
    map_one' := by rw [map_one]; rfl
    map_mul' u v := by simp
    map_zero' := by simp
    map_add' u v := by rw [map_add, TensorProduct.tmul_add]
    commutes' c := by
      rw [IsScalarTower.algebraMap_apply k Z U, h, ← IsScalarTower.algebraMap_apply k Z S]
      rfl }, fun u => rfl⟩
