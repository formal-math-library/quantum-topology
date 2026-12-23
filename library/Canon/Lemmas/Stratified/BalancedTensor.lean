import Canon.RepresentationTheory.Categorification.Tilting.Ringel

/-!
# The tensor product of a bimodule with a module

Elementary tensors, the universal property and the unit isomorphism for the tensor product
`Bimodule.balancedTensor A₁ A₂ N P` of an `(A₁, A₂)`-bimodule `N` with a left `A₂`-module `P`.
-/

universe u

open TensorProduct MulOpposite

namespace Bimodule.balancedTensor

variable {A₁ A₂ : Type u} [Ring A₁] [Ring A₂] {N : Type u} [AddCommGroup N] [Module A₁ N]
  [Module A₂ᵐᵒᵖ N] {P : Type u} [AddCommGroup P] [Module A₂ P]

variable (A₁ A₂) in
/-- The class `n ⊗ p` of an elementary tensor in `N ⊗_{A₂} P`. -/
def tmul (n : N) (p : P) : balancedTensor A₁ A₂ N P :=
  Submodule.Quotient.mk (n ⊗ₜ[ℤ] p)

/-- Every element of `N ⊗_{A₂} P` is a sum of elementary tensors. -/
theorem induction_on {motive : balancedTensor A₁ A₂ N P → Prop} (x : balancedTensor A₁ A₂ N P)
    (zero : motive 0) (tmul : ∀ n p, motive (tmul A₁ A₂ n p))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction t using TensorProduct.induction_on with
  | zero => exact zero
  | tmul n p => exact tmul n p
  | add a b ha hb => exact add _ _ ha hb

theorem tmul_add (n : N) (p q : P) :
    tmul A₁ A₂ n (p + q) = tmul A₁ A₂ n p + tmul A₁ A₂ n q := by
  rw [tmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
  rfl

theorem add_tmul (n m : N) (p : P) :
    tmul A₁ A₂ (n + m) p = tmul A₁ A₂ n p + tmul A₁ A₂ m p := by
  rw [tmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
  rfl

theorem tmul_zero (n : N) : tmul A₁ A₂ n (0 : P) = 0 := by
  rw [tmul, TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

theorem zero_tmul (p : P) : tmul A₁ A₂ (0 : N) p = 0 := by
  rw [tmul, TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]

/-- The left action on elementary tensors. -/
theorem smul_tmul (a : A₁) (n : N) (p : P) : a • tmul A₁ A₂ n p = tmul A₁ A₂ (a • n) p := by
  rw [tmul, tmul, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']

/-- The balancing relation `n b ⊗ p = n ⊗ b p`. -/
theorem op_smul_tmul (b : A₂) (n : N) (p : P) :
    tmul A₁ A₂ (op b • n) p = tmul A₁ A₂ n (b • p) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, n, p, rfl⟩)

/-- The tensor product with the zero module is zero. -/
theorem subsingleton_of_right [Subsingleton P] : Subsingleton (balancedTensor A₁ A₂ N P) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using induction_on with
  | zero => rfl
  | tmul n p => rw [Subsingleton.elim p 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The tensor product of the zero bimodule is zero. -/
theorem subsingleton_of_left [Subsingleton N] : Subsingleton (balancedTensor A₁ A₂ N P) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using induction_on with
  | zero => rfl
  | tmul n p => rw [Subsingleton.elim n 0, zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The biadditive map `(n, b) ↦ n b` of a right `A₂`-module `N`. -/
private def ridAddHom : N →+ A₂ →+ N where
  toFun n :=
    { toFun := fun b => op b • n
      map_zero' := by rw [op_zero, zero_smul]
      map_add' := fun b c => by rw [op_add, add_smul] }
  map_zero' := by ext b; exact smul_zero _
  map_add' n m := by ext b; exact smul_add _ _ _

variable [SMulCommClass A₁ A₂ᵐᵒᵖ N]

/-- An additive map on `N ⊗[ℤ] P` that comes from a balanced biadditive map vanishes on the
balancing relations: these are spanned over `A₁` by generators whose `A₁`-multiples are again
generators. -/
private theorem liftAddHom_aux {X : Type*} [AddCommGroup X] (f : N →+ P →+ X)
    (hf : ∀ (b : A₂) (n : N) (p : P), f (op b • n) p = f n (b • p)) (x : N ⊗[ℤ] P)
    (hx : x ∈ balancingRelations A₁ A₂ N P) :
    TensorProduct.liftAddHom f (fun r n p => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])
      x = 0 := by
  have key : ∀ a : A₁, TensorProduct.liftAddHom f
      (fun r n p => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]) (a • x) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, n, p, rfl⟩ := h
      intro a
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub,
        TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul, smul_comm a (op b) n, hf,
        sub_self]
    | zero => intro a; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro a; rw [smul_add, map_add, hx a, hy a, add_zero]
    | smul c x _ hx => intro a; rw [smul_smul]; exact hx _
  simpa using key 1

/-- The universal property for additive maps: a biadditive map `f` with `f (n b) p = f n (b p)`
factors through `N ⊗_{A₂} P`. -/
def liftAddHom {X : Type*} [AddCommGroup X] (f : N →+ P →+ X)
    (hf : ∀ (b : A₂) (n : N) (p : P), f (op b • n) p = f n (b • p)) :
    balancedTensor A₁ A₂ N P →+ X :=
  QuotientAddGroup.lift (balancingRelations A₁ A₂ N P).toAddSubgroup
    (TensorProduct.liftAddHom f
      (fun r n p => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]))
    fun x hx => liftAddHom_aux f hf x hx

@[simp]
theorem liftAddHom_tmul {X : Type*} [AddCommGroup X] (f : N →+ P →+ X)
    (hf : ∀ (b : A₂) (n : N) (p : P), f (op b • n) p = f n (b • p)) (n : N) (p : P) :
    liftAddHom f hf (tmul A₁ A₂ n p) = f n p :=
  rfl

/-- The universal property: a balanced biadditive map that is `A₁`-linear in the first variable
induces an `A₁`-linear map on `N ⊗_{A₂} P`. -/
def lift {X : Type*} [AddCommGroup X] [Module A₁ X] (f : N →+ P →+ X)
    (hf : ∀ (b : A₂) (n : N) (p : P), f (op b • n) p = f n (b • p))
    (hA : ∀ (a : A₁) (n : N) (p : P), f (a • n) p = a • f n p) :
    balancedTensor A₁ A₂ N P →ₗ[A₁] X where
  toFun := liftAddHom f hf
  map_add' := map_add _
  map_smul' a x := by
    induction x using induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul n p => rw [smul_tmul, liftAddHom_tmul, liftAddHom_tmul, hA, RingHom.id_apply]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

@[simp]
theorem lift_tmul {X : Type*} [AddCommGroup X] [Module A₁ X] (f : N →+ P →+ X)
    (hf : ∀ (b : A₂) (n : N) (p : P), f (op b • n) p = f n (b • p))
    (hA : ∀ (a : A₁) (n : N) (p : P), f (a • n) p = a • f n p) (n : N) (p : P) :
    lift f hf hA (tmul A₁ A₂ n p) = f n p :=
  rfl

/-- The unit isomorphism as a linear map, `n ⊗ b ↦ n b`. -/
private def ridHom : balancedTensor A₁ A₂ N A₂ →ₗ[A₁] N :=
  lift (ridAddHom (N := N) (A₂ := A₂))
    (fun b n c => show op c • op b • n = op (b • c) • n by rw [smul_eq_mul, op_mul, mul_smul])
    (fun a n b => show op b • a • n = a • op b • n from (smul_comm a (op b) n).symm)

private theorem ridHom_tmul (n : N) (b : A₂) :
    ridHom (tmul A₁ A₂ n b) = op b • n :=
  rfl

/-- The unit isomorphism `N ⊗_{A₂} A₂ ≅ N`, `n ⊗ b ↦ n b`. -/
def rid : balancedTensor A₁ A₂ N A₂ ≃ₗ[A₁] N :=
  { ridHom (A₁ := A₁) (A₂ := A₂) (N := N) with
    invFun := fun n => tmul A₁ A₂ n (1 : A₂)
    left_inv := fun x => by
      change tmul A₁ A₂ (ridHom x) (1 : A₂) = x
      induction x using induction_on with
      | zero => rw [map_zero, zero_tmul]
      | tmul n b => rw [ridHom_tmul, op_smul_tmul, smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, add_tmul, hx, hy]
    right_inv := fun n => by
      change ridHom (tmul A₁ A₂ n (1 : A₂)) = n
      rw [ridHom_tmul, op_one, one_smul] }

@[simp]
theorem rid_tmul (n : N) (b : A₂) : rid (tmul A₁ A₂ n b) = op b • n :=
  ridHom_tmul n b

@[simp]
theorem rid_symm_apply (n : N) :
    (rid (A₁ := A₁) (A₂ := A₂) (N := N)).symm n = tmul A₁ A₂ n (1 : A₂) :=
  rfl

end Bimodule.balancedTensor
