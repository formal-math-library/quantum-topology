/-
The coefficient map of a representation and the matrix coefficient map.
-/
import Canon.Lemmas.PolynomialRep.CoefficientSpace
import Canon.Published3.Representation.MatrixCoefficientMap

/-!
# The coefficient map of a representation

The coefficient map of the proofs is defined on the linear forms on `End V`, the official matrix
coefficient map on `V* ⊗ V`.  Both spaces are the same for a finite-dimensional space `V`: a tensor
`f ⊗ v` is the linear form `A ↦ f (A v)`.

## Main results

* `Published3.Links.CoefficientMap.equiv`: the isomorphism from `V* ⊗ V` to the dual of `End V`.
* `Published3.Links.CoefficientMap.coefficientMap_equiv`: it carries the official matrix coefficient
  map to the coefficient map of the proofs.
-/

universe u v w

noncomputable section

namespace Published3.Links.CoefficientMap

open Module TensorProduct

variable {k : Type u} [Field k] {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

variable (k V) in
/-- The tensors `f ⊗ v` are the linear forms `A ↦ f (A v)` on the endomorphisms of `V`. -/
def equiv : Dual k V ⊗[k] V ≃ₗ[k] Dual k (End k V) :=
  TensorProduct.comm k (Dual k V) V ≪≫ₗ
    TensorProduct.congr (evalEquiv k V) (LinearEquiv.refl k (Dual k V)) ≪≫ₗ
      dualDistribEquiv k (Dual k V) V ≪≫ₗ (dualTensorHomEquiv k V V).symm.dualMap

/-- The linear form of a tensor `f ⊗ v`. -/
theorem equiv_tmul (f : Dual k V) (v : V) (A : End k V) : equiv k V (f ⊗ₜ v) A = f (A v) := by
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv k V V).surjective A
  refine (congrArg (dualDistrib k (Dual k V) V (Dual.eval k V v ⊗ₜ f))
    ((dualTensorHomEquiv k V V).symm_apply_apply t)).trans ?_
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy]
  | tmul g w => simp

/-- **The coefficient map** of the proofs is the official matrix coefficient map. -/
theorem coefficientMap_equiv {G : Type v} [Monoid G] (ρ : Representation k G V)
    (t : Dual k V ⊗[k] V) : ρ.coefficientMap (equiv k V t) = matrixCoefficientMap ρ t := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v => exact funext fun g => equiv_tmul f v (ρ g)

end Published3.Links.CoefficientMap

end
