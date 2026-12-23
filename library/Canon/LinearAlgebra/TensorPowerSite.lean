import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Operators on two factors of a tensor power

An endomorphism `X` of `W ⊗ W` acts on the tensor product `⨂ (_ : ι), W` through any ordered pair
of distinct factors, and on the tensor power `W^{⊗n}` through two neighbouring factors. No
finiteness of `W` is needed: the tensor product is split as `(W ⊗ W) ⊗ (the other factors)`.

## Main definitions

* `PiTensorProduct.pairSplit`: the isomorphism `⨂ (_ : ι), W ≃ (W ⊗ W) ⊗ ⨂ (other factors), W`.
* `TensorPower.adjacentOperator`: `X ↦ id^{⊗i} ⊗ X ⊗ id^{⊗(n - i - 2)}` on `W^{⊗n}`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {ι : Type*} [DecidableEq ι] (k : Type*) [CommSemiring k] (W : Type*) [AddCommMonoid W]
  [Module k W]

/-- The index set `ι` as the disjoint union of the two marked indices `i ≠ j` and of the other
indices. -/
def pairEquiv (i j : ι) (h : i ≠ j) :
    (Unit ⊕ Unit) ⊕ {a : ι // a ≠ i ∧ a ≠ j} ≃ ι where
  toFun := Sum.elim (Sum.elim (fun _ => i) (fun _ => j)) Subtype.val
  invFun a := if hi : a = i then Sum.inl (Sum.inl ()) else
    if hj : a = j then Sum.inl (Sum.inr ()) else Sum.inr ⟨a, hi, hj⟩
  left_inv := by
    rintro ((u | u) | ⟨a, hi, hj⟩)
    · simp
    · simp [h.symm]
    · simp [hi, hj]
  right_inv := by
    intro a
    by_cases hi : a = i
    · simp [hi]
    · by_cases hj : a = j
      · simp [hj, h.symm]
      · simp [hi, hj]

/-- The tensor product of copies of `W` indexed by `ι` as the tensor product of `W ⊗ W`, which
holds the factors `i` and `j` in this order, with the tensor product of the other factors. -/
noncomputable def pairSplit (i j : ι) (h : i ≠ j) :
    (⨂[k] _ : ι, W) ≃ₗ[k] (W ⊗[k] W) ⊗[k] (⨂[k] _ : {a : ι // a ≠ i ∧ a ≠ j}, W) :=
  (PiTensorProduct.reindex k (fun _ : ι => W) (pairEquiv i j h).symm).trans <|
    (PiTensorProduct.tmulEquiv k W).symm.trans <|
      TensorProduct.congr
        ((PiTensorProduct.tmulEquiv k W).symm.trans <|
          TensorProduct.congr (PiTensorProduct.subsingletonEquiv ())
            (PiTensorProduct.subsingletonEquiv ()))
        (LinearEquiv.refl k _)

end PiTensorProduct

namespace TensorPower

variable (k : Type*) [CommSemiring k] (W : Type*) [AddCommMonoid W] [Module k W]

/-- The endomorphism `X` of `W ⊗ W` acting on the neighbouring factors `i` and `i + 1` of the
tensor power `W^{⊗n}` (factors numbered from `0`, the first factor of `W ⊗ W` being the factor
`i`), and the identity on the other factors: the operator `id^{⊗i} ⊗ X ⊗ id^{⊗(n - i - 2)}`.

See more: standard textbooks
Convention: factors are numbered from 0 and `i` ranges over `Fin (n - 1)`, like the Artin generators of the braid group on `n` strands. -/
noncomputable def adjacentOperator (n : ℕ) (i : Fin (n - 1)) (X : Module.End k (W ⊗[k] W)) :
    Module.End k (⨂[k]^n W) :=
  (PiTensorProduct.pairSplit k W (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
      ⟨i.val + 1, by have := i.isLt; omega⟩ (by simp [Fin.ext_iff])).symm.conj
    (TensorProduct.map X LinearMap.id)

end TensorPower
