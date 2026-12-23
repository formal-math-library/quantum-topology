import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Convolution products at group-like and skew-primitive elements

The convolution product of unital actions takes a group-like element to the product of its values
and a skew-primitive one to the sum over the places where the element itself stands.

## Main statements

* `Canon.convProd_apply_groupLike`, `Canon.convProd_apply_leftSkew`,
  `Canon.convProd_apply_rightSkew`.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra WithConv

namespace Canon

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]
  {f f' : WithConv (H →ₗ[k] A)}

/-- A convolution at an element with coproduct `a ⊗ b + c ⊗ d`. -/
theorem convMul_apply_of_comul_eq {y a b c d : H}
    (hy : comul y = a ⊗ₜ[k] b + c ⊗ₜ[k] d) : (f * f') y = f a * f' b + f c * f' d := by
  simp [LinearMap.convMul_apply, hy]

/-- A convolution at a group-like element. -/
theorem convMul_apply_groupLike {g : H} (hg : comul g = g ⊗ₜ[k] g) :
    (f * f') g = f g * f' g := by
  simp [LinearMap.convMul_apply, hg]

theorem convMul_apply_unit : (f * f') (1 : H) = f 1 * f' 1 :=
  convMul_apply_groupLike (by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def])

/-- A convolution product at a group-like element. -/
theorem convProd_apply_groupLike {g : H} (hg : comul g = g ⊗ₜ[k] g)
    (hε : counit (R := k) g = 1) : ∀ L : List (WithConv (H →ₗ[k] A)),
    L.prod g = (L.map fun φ ↦ φ g).prod
  | [] => by simp [hε]
  | φ :: L => by
    rw [List.prod_cons, convMul_apply_groupLike hg, convProd_apply_groupLike hg hε L,
      List.map_cons, List.prod_cons]

theorem convProd_apply_one {L : List (WithConv (H →ₗ[k] A))} (h : ∀ φ ∈ L, φ (1 : H) = 1) :
    L.prod (1 : H) = 1 := by
  rw [convProd_apply_groupLike (by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
    (Bialgebra.counit_one (R := k) (A := H))]
  exact List.prod_eq_one fun x hx ↦ by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hx
    exact h φ hφ

/-- A convolution product of unital actions at an element with coproduct `y ⊗ 1 + g ⊗ y`. -/
theorem convProd_apply_leftSkew {y g : H} (hy : comul y = y ⊗ₜ[k] 1 + g ⊗ₜ[k] y)
    (hε : counit (R := k) y = 0) : ∀ {n : ℕ} (φ : Fin n → WithConv (H →ₗ[k] A)),
    (∀ j, φ j (1 : H) = 1) →
      (List.ofFn φ).prod y = ∑ j : Fin n, ((List.ofFn fun l ↦ φ l g).take j).prod * φ j y
  | 0, φ, _ => by simp [hε]
  | n + 1, φ, h => by
    rw [List.ofFn_succ, List.prod_cons, convMul_apply_of_comul_eq hy,
      convProd_apply_one (fun ψ hψ ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hψ; exact h _),
      mul_one, convProd_apply_leftSkew hy hε _ fun j ↦ h j.succ, Fin.sum_univ_succ,
      Finset.mul_sum]
    simp [List.ofFn_succ, mul_assoc]

/-- A convolution product of unital actions at an element with coproduct `y ⊗ g + 1 ⊗ y`. -/
theorem convProd_apply_rightSkew {y g : H} (hy : comul y = y ⊗ₜ[k] g + 1 ⊗ₜ[k] y)
    (hg : comul g = g ⊗ₜ[k] g) (hεg : counit (R := k) g = 1) (hε : counit (R := k) y = 0) :
    ∀ {n : ℕ} (φ : Fin n → WithConv (H →ₗ[k] A)), (∀ j, φ j (1 : H) = 1) →
      (List.ofFn φ).prod y = ∑ j : Fin n, φ j y * ((List.ofFn fun l ↦ φ l g).drop (j + 1)).prod
  | 0, φ, _ => by simp [hε]
  | n + 1, φ, h => by
    rw [List.ofFn_succ, List.prod_cons, convMul_apply_of_comul_eq hy,
      convProd_apply_rightSkew hy hg hεg hε _ (fun j ↦ h j.succ),
      convProd_apply_groupLike hg hεg, h 0, one_mul, Fin.sum_univ_succ]
    simp [List.ofFn_succ, List.map_ofFn, Function.comp_def]

/-- The first numbers below `j`, in order. -/
theorem filter_lt_finRange : ∀ {n : ℕ} (j : Fin n),
    (List.finRange n).filter (· < j) = (List.finRange n).take j
  | n + 1, j => by
    rw [List.finRange_succ]
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      simp [List.filter_map, Function.comp_def]
      rw [filter_lt_finRange j, List.map_take]

/-- The numbers above `j`, in order. -/
theorem filter_gt_finRange : ∀ {n : ℕ} (j : Fin n),
    (List.finRange n).filter (j < ·) = (List.finRange n).drop (j + 1)
  | n + 1, j => by
    rw [List.finRange_succ]
    induction j using Fin.cases with
    | zero =>
      simp [List.filter_map, Function.comp_def]
    | succ j =>
      simp [List.filter_map, Function.comp_def]
      rw [filter_gt_finRange j, List.map_drop]

end Canon

end
