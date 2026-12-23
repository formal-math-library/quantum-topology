import Canon.Algebra.MonoidAlgebra.GroupRing
import Canon.Lemmas.Links2.Zigzag.Products
import Canon.Zigzag.Modules

/-!
# The twist functor as a tensor product with bimodules

The functor `M ↦ P_i ⊗ₖ e_i M` of the zigzag algebra `A` is the tensor product over `A` with the
bimodule `P_i ⊗ₖ ᵢP`, where `P_i = A e_i` and `ᵢP = e_i A`.

## Main results

* `ZigzagAlgebra.exists_balancedTensorProduct_equiv`: `ᵢP ⊗_A M` is `e_i M`, by `a ⊗ x ↦ a x`, and
  the multiplication `P_i ⊗ₖ ᵢP → A` becomes the evaluation `P_i ⊗ₖ e_i M → M`.
-/

universe u

open CategoryTheory TensorProduct MulOpposite

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule

/-- The right ideal `ᵢP = e_i A`: the elements fixed by `e_i` from the left. -/
def rightIdeal (i : Fin m) : Submodule (ZigzagAlgebra k m)ᵐᵒᵖ (ZigzagAlgebra k m) where
  carrier := {a | e i * a = a}
  zero_mem' := mul_zero _
  add_mem' {a b} ha hb := by
    change e i * (a + b) = a + b
    rw [mul_add, ha, hb]
  smul_mem' c a ha := by
    change e i * (a * c.unop) = a * c.unop
    rw [← mul_assoc, ha]

/-- **The functor is a tensor product over the zigzag algebra.**  For a graded module `M` the
tensor product `ᵢP ⊗_A M` is the subspace `e_i M`, by `a ⊗ x ↦ a x`.  So `P_i ⊗ₖ e_i M` is
`(P_i ⊗ₖ ᵢP) ⊗_A M`, and the evaluation `P_i ⊗ₖ e_i M → M` is the multiplication
`P_i ⊗ₖ ᵢP → A`, tensored with `M`. -/
theorem exists_balancedTensorProduct_equiv (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    ∃ φ : BalancedTensorProduct (ZigzagAlgebra k m) (rightIdeal (k := k) i) M ≃+ idemPart i M,
      (∀ (a : rightIdeal (k := k) i) (x : M),
        (φ (BalancedTensorProduct.tmul (ZigzagAlgebra k m) a x) : M) =
          (a : ZigzagAlgebra k m) • x) ∧
      ∀ (p : projectiveIdeal (k := k) i) (a : rightIdeal (k := k) i) (x : M),
        evaluationMap i M (p ⊗ₜ φ (BalancedTensorProduct.tmul (ZigzagAlgebra k m) a x)) =
          ((p : ZigzagAlgebra k m) * (a : ZigzagAlgebra k m)) • x := by
  let A := ZigzagAlgebra k m
  let f : rightIdeal (k := k) i →+ M →+ idemPart i M :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun x => ⟨(a : A) • x, by
        change (e i : A) • (a : A) • x = (a : A) • x
        rw [smul_smul, a.2]⟩) fun x y => Subtype.ext (smul_add _ _ _))
      fun a b => AddMonoidHom.ext fun x => Subtype.ext (add_smul _ _ _)
  let F : BalancedTensorProduct A (rightIdeal (k := k) i) M →+ idemPart i M :=
    BalancedTensorProduct.lift f fun a r x => Subtype.ext (mul_smul (a : A) r x)
  let o : rightIdeal (k := k) i := ⟨e i, Published2.Zigzag.e_mul_self i⟩
  let G : idemPart i M →+ BalancedTensorProduct A (rightIdeal (k := k) i) M :=
    AddMonoidHom.mk' (fun x => BalancedTensorProduct.tmul A o (x : M)) fun x y =>
      congrArg Submodule.Quotient.mk (TensorProduct.tmul_add o (x : M) (y : M))
  have hF : ∀ a x, ((F (BalancedTensorProduct.tmul A a x) : idemPart i M) : M) = (a : A) • x :=
    fun a x => rfl
  have hGF : ∀ a x, G (F (BalancedTensorProduct.tmul A a x)) = BalancedTensorProduct.tmul A a x := by
    intro a x
    have h : BalancedTensorProduct.tmul A (op (a : A) • o) x =
        BalancedTensorProduct.tmul A o ((a : A) • x) :=
      (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨(o, (a : A), x), rfl⟩)
    have ha : op (a : A) • o = a := Subtype.ext a.2
    rw [ha] at h
    exact h.symm
  refine ⟨AddMonoidHom.toAddEquiv F G (AddMonoidHom.ext fun z => ?_)
    (AddMonoidHom.ext fun x => Subtype.ext x.2), hF, fun p a x => ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg G (map_zero F)).trans (map_zero G)
    | tmul a x => exact hGF a x
    | add s t hs ht =>
      exact (congrArg G (map_add F _ _)).trans ((map_add G _ _).trans (congrArg₂ (· + ·) hs ht))
  · exact (mul_smul _ _ _).symm

end ZigzagAlgebra

end
