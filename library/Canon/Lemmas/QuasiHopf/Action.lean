/-
Representations of a quasi-bialgebra: the tensor product, the trivial representation, and
the linear maps under the associativity and unit constraints.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor products of representations of a quasi-bialgebra

For a quasi-bialgebra `Q` on an algebra `H` with comultiplication `Δ`, counit `ε` and
associator `Φ`:

* `Hopf.QuasiBialgebra.tensorRep Q ρ σ`: the action of `H` on `V ⊗ W` through `Δ`;
* `Hopf.QuasiBialgebra.trivialRep Q`: the action of `H` on the ground ring through `ε`;
* `Hopf.QuasiBialgebra.assocEquiv Q ρ σ τ`: the action of `Φ` on `(V ⊗ W) ⊗ X` followed by
  the reassociation, a homomorphism of representations from `(ρ ⊗ σ) ⊗ τ` to `ρ ⊗ (σ ⊗ τ)`
  (`Hopf.QuasiBialgebra.isRepHom_assocEquiv`) that is natural, satisfies the pentagon
  identity (`Hopf.QuasiBialgebra.assocMap_pentagon`) and the triangle identity
  (`Hopf.QuasiBialgebra.assocMap_triangle`) with the unit isomorphisms of modules, which are
  homomorphisms of representations (`Hopf.QuasiBialgebra.isRepHom_lid`,
  `Hopf.QuasiBialgebra.isRepHom_rid`).
-/

open TensorProduct

namespace Hopf

section ExtTensor

variable {R : Type*} [CommRing R] {B C B' C' : Type*} [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] [Ring B'] [Algebra R B'] [Ring C'] [Algebra R C']
  {V W X V' W' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']

/-- The external tensor product of representations is natural in the two algebras. -/
theorem extTensorRep_comp (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W)
    (f : B' →ₐ[R] B) (g : C' →ₐ[R] C) (t : B' ⊗[R] C') :
    extTensorRep (β.comp f) (γ.comp g) t = extTensorRep β γ (Algebra.TensorProduct.map f g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The tensor product of two homomorphisms of representations is a homomorphism of the
external tensor products. -/
theorem IsRepHom.extTensor {β : B →ₐ[R] Module.End R V} {γ : C →ₐ[R] Module.End R W}
    {β' : B →ₐ[R] Module.End R V'} {γ' : C →ₐ[R] Module.End R W'}
    {f : V →ₗ[R] V'} {g : W →ₗ[R] W'} (hf : IsRepHom β β' f) (hg : IsRepHom γ γ' g) :
    IsRepHom (extTensorRep β γ) (extTensorRep β' γ') (TensorProduct.map f g) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extTensorRep_tmul, extTensorRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      hf a, hg b]
  | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The threefold external tensor products in the two bracketings agree up to the
reassociations of the algebras and of the modules. -/
theorem assoc_comp_extTensorRep {D : Type*} [Ring D] [Algebra R D]
    (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W) (δ : D →ₐ[R] Module.End R X)
    (t : (B ⊗[R] C) ⊗[R] D) :
    (TensorProduct.assoc R V W X).toLinearMap ∘ₗ extTensorRep (extTensorRep β γ) δ t =
      extTensorRep β (extTensorRep γ δ) (Algebra.TensorProduct.assoc R R R B C D t) ∘ₗ
        (TensorProduct.assoc R V W X).toLinearMap := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext v w x
      simp
    | add u u' hu hu' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
        LinearMap.add_comp, hu, hu']
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

end ExtTensor

namespace QuasiBialgebra

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [Algebra k H] (Q : QuasiBialgebra k H)
  {V W X Y V' W' X' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W'] [AddCommGroup X'] [Module k X']

/-- The tensor product of two representations of a quasi-bialgebra: `h` acts on `V ⊗ W`
through the comultiplication, as `(ρ ⊗ σ) (Δ h)`. -/
noncomputable def tensorRep (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    H →ₐ[k] Module.End k (V ⊗[k] W) :=
  (extTensorRep ρ σ).comp Q.comul

/-- The trivial representation of a quasi-bialgebra: `h` acts on the ground ring as
multiplication by `ε h`. -/
def trivialRep : H →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp Q.counit

/-- The value of the tensor product representation. -/
theorem tensorRep_apply (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (h : H) :
    Q.tensorRep ρ σ h = extTensorRep ρ σ (Q.comul h) := rfl

/-- The value of the trivial representation. -/
@[simp]
theorem trivialRep_apply (h : H) (r : k) : Q.trivialRep h r = Q.counit h * r := rfl

/-- The tensor product of two homomorphisms of representations is a homomorphism of the
tensor product representations. -/
theorem isRepHom_map {ρ : H →ₐ[k] Module.End k V} {σ : H →ₐ[k] Module.End k W}
    {ρ' : H →ₐ[k] Module.End k V'} {σ' : H →ₐ[k] Module.End k W'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) :
    IsRepHom (Q.tensorRep ρ σ) (Q.tensorRep ρ' σ') (TensorProduct.map f g) :=
  fun h => IsRepHom.extTensor hf hg (Q.comul h)

/-- External tensor product with a tensor product representation on the left: the
comultiplication is applied to the first leg. -/
theorem extTensorRep_tensorRep_left {C : Type*} [Ring C] [Algebra k C]
    (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (γ : C →ₐ[k] Module.End k X)
    (s : H ⊗[k] C) :
    extTensorRep (Q.tensorRep ρ σ) γ s =
      extTensorRep (extTensorRep ρ σ) γ
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k C) s) :=
  extTensorRep_comp (extTensorRep ρ σ) γ Q.comul (AlgHom.id k C) s

/-- External tensor product with a tensor product representation on the right: the
comultiplication is applied to the last leg, up to reassociation. -/
theorem assoc_comp_extTensorRep_comulLast {B : Type*} [Ring B] [Algebra k B]
    (β : B →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X)
    (s : B ⊗[k] H) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        extTensorRep (extTensorRep β σ) τ (comulLast B Q.comul s) =
      extTensorRep β (Q.tensorRep σ τ) s ∘ₗ (TensorProduct.assoc k V W X).toLinearMap := by
  rw [assoc_comp_extTensorRep]
  congr 1
  have h := extTensorRep_comp β (extTensorRep σ τ) (AlgHom.id k B) Q.comul s
  rw [show extTensorRep β (Q.tensorRep σ τ) s =
    extTensorRep (β.comp (AlgHom.id k B)) ((extTensorRep σ τ).comp Q.comul) s from rfl, h]
  congr 1
  simp [comulLast]

/-- The action of the triple tensor power of `H` on `(V ⊗ W) ⊗ X`. -/
noncomputable abbrev act₃ (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : (H ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k ((V ⊗[k] W) ⊗[k] X) :=
  extTensorRep (extTensorRep ρ σ) τ

/-- The action of `h` on `(V ⊗ W) ⊗ X` is the action of `(Δ ⊗ id) (Δ h)`. -/
theorem tensorRep_tensorRep_left (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) (h : H) :
    Q.tensorRep (Q.tensorRep ρ σ) τ h =
      act₃ ρ σ τ (Algebra.TensorProduct.map Q.comul (AlgHom.id k H) (Q.comul h)) :=
  Q.extTensorRep_tensorRep_left ρ σ τ (Q.comul h)

/-- The action of `h` on `V ⊗ (W ⊗ X)` is, up to reassociation, the action of
`(id ⊗ Δ) (Δ h)`. -/
theorem assoc_comp_act₃_comulLast (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) (h : H) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ act₃ ρ σ τ (comulLast H Q.comul (Q.comul h)) =
      Q.tensorRep ρ (Q.tensorRep σ τ) h ∘ₗ (TensorProduct.assoc k V W X).toLinearMap :=
  Q.assoc_comp_extTensorRep_comulLast ρ σ τ (Q.comul h)

/-- The linear map under the associativity constraint of representations of a
quasi-bialgebra: the action of the associator `Φ` on `(V ⊗ W) ⊗ X`, followed by the
reassociation. -/
noncomputable def assocMap (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : (V ⊗[k] W) ⊗[k] X →ₗ[k] V ⊗[k] (W ⊗[k] X) :=
  (TensorProduct.assoc k V W X).toLinearMap ∘ₗ act₃ ρ σ τ Q.associator.val

/-- The inverse of `assocMap`: the reassociation followed by the action of `Φ⁻¹`. -/
noncomputable def assocInv (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : V ⊗[k] (W ⊗[k] X) →ₗ[k] (V ⊗[k] W) ⊗[k] X :=
  act₃ ρ σ τ Q.associator⁻¹.val ∘ₗ (TensorProduct.assoc k V W X).symm.toLinearMap

/-- `assocInv` is a left inverse of `assocMap`. -/
theorem assocInv_comp_assocMap (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : Q.assocInv ρ σ τ ∘ₗ Q.assocMap ρ σ τ = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have h : act₃ ρ σ τ Q.associator⁻¹.val (act₃ ρ σ τ Q.associator.val x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
  simp only [assocInv, assocMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, h, LinearMap.id_apply]

/-- `assocInv` is a right inverse of `assocMap`. -/
theorem assocMap_comp_assocInv (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : Q.assocMap ρ σ τ ∘ₗ Q.assocInv ρ σ τ = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have h : ∀ y, act₃ ρ σ τ Q.associator.val (act₃ ρ σ τ Q.associator⁻¹.val y) = y := fun y => by
    rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]
  simp only [assocInv, assocMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply]

/-- The associativity constraint of representations of a quasi-bialgebra, as a linear
equivalence. -/
noncomputable def assocEquiv (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) : ((V ⊗[k] W) ⊗[k] X) ≃ₗ[k] V ⊗[k] (W ⊗[k] X) :=
  LinearEquiv.ofLinearMap (Q.assocMap ρ σ τ) (Q.assocInv ρ σ τ) (Q.assocMap_comp_assocInv ρ σ τ)
    (Q.assocInv_comp_assocMap ρ σ τ)

/-- The associativity constraint is a homomorphism of representations from `(ρ ⊗ σ) ⊗ τ` to
`ρ ⊗ (σ ⊗ τ)`, by quasi-coassociativity. -/
theorem isRepHom_assocMap (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) :
    IsRepHom (Q.tensorRep (Q.tensorRep ρ σ) τ) (Q.tensorRep ρ (Q.tensorRep σ τ))
      (Q.assocMap ρ σ τ) := by
  intro h
  rw [assocMap, LinearMap.comp_assoc, Q.tensorRep_tensorRep_left, ← Module.End.mul_eq_comp,
    ← map_mul, ← Q.comul_associator, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    Q.assoc_comp_act₃_comulLast, LinearMap.comp_assoc]

/-- The associativity constraint is a homomorphism of representations, as a linear
equivalence. -/
theorem isRepHom_assocEquiv (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) :
    IsRepHom (Q.tensorRep (Q.tensorRep ρ σ) τ) (Q.tensorRep ρ (Q.tensorRep σ τ))
      (Q.assocEquiv ρ σ τ).toLinearMap :=
  Q.isRepHom_assocMap ρ σ τ

/-- The associativity constraint is natural in the three representations. -/
theorem assocMap_naturality {ρ : H →ₐ[k] Module.End k V} {σ : H →ₐ[k] Module.End k W}
    {τ : H →ₐ[k] Module.End k X} {ρ' : H →ₐ[k] Module.End k V'}
    {σ' : H →ₐ[k] Module.End k W'} {τ' : H →ₐ[k] Module.End k X'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} {h : X →ₗ[k] X'} (hf : IsRepHom ρ ρ' f)
    (hg : IsRepHom σ σ' g) (hh : IsRepHom τ τ' h) :
    TensorProduct.map f (TensorProduct.map g h) ∘ₗ Q.assocMap ρ σ τ =
      Q.assocMap ρ' σ' τ' ∘ₗ TensorProduct.map (TensorProduct.map f g) h := by
  rw [assocMap, assocMap, LinearMap.comp_assoc,
    ← IsRepHom.extTensor (IsRepHom.extTensor hf hg) hh Q.associator.val,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext_threefold fun _ _ _ => rfl

/-- The action of `s` on `k ⊗ V`, with the trivial representation on `k`, is up to the left
unit isomorphism the action of `(ε ⊗ id) s` on `V`. -/
theorem lid_comp_extTensorRep_trivialRep (ρ : H →ₐ[k] Module.End k V) (s : H ⊗[k] H) :
    (TensorProduct.lid k V).toLinearMap ∘ₗ extTensorRep Q.trivialRep ρ s =
      ρ (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map Q.counit (AlgHom.id k H) s)) ∘ₗ
        (TensorProduct.lid k V).toLinearMap := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext v
    simp
  | add s t hs ht =>
    rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The action of `s` on `V ⊗ k`, with the trivial representation on `k`, is up to the right
unit isomorphism the action of `(id ⊗ ε) s` on `V`. -/
theorem rid_comp_extTensorRep_trivialRep (ρ : H →ₐ[k] Module.End k V) (s : H ⊗[k] H) :
    (TensorProduct.rid k V).toLinearMap ∘ₗ extTensorRep ρ Q.trivialRep s =
      ρ (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit s)) ∘ₗ
        (TensorProduct.rid k V).toLinearMap := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext v
    simp
  | add s t hs ht =>
    rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The action of `s` on the first two factors of `(V ⊗ W) ⊗ X` is the action of `s ⊗ 1`. -/
theorem map_extTensorRep_id (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (τ : H →ₐ[k] Module.End k X) (s : H ⊗[k] H) :
    TensorProduct.map (extTensorRep ρ σ s) (LinearMap.id : X →ₗ[k] X) =
      act₃ ρ σ τ ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) s) := by
  rw [Algebra.TensorProduct.includeLeft_apply, extTensorRep_tmul, map_one]
  rfl

/-- The action of `s` on the last two factors of `V ⊗ (W ⊗ X)` is, up to reassociation, the
action of `1 ⊗ s` on `(V ⊗ W) ⊗ X`. -/
theorem map_id_extTensorRep_comp_assoc (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) (s : H ⊗[k] H) :
    TensorProduct.map LinearMap.id (extTensorRep σ τ s) ∘ₗ
        (TensorProduct.assoc k V W X).toLinearMap =
      (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        act₃ ρ σ τ (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext_threefold fun v w x => ?_
    simp
  | add s t hs ht =>
    rw [map_add, map_add, map_add, TensorProduct.map_add_right, LinearMap.add_comp,
      LinearMap.comp_add, hs, ht]

/-- The left unit isomorphism `k ⊗ V ≃ V` is a homomorphism of representations: the trivial
representation is a left unit for the tensor product. -/
theorem isRepHom_lid (ρ : H →ₐ[k] Module.End k V) :
    IsRepHom (Q.tensorRep Q.trivialRep ρ) ρ (TensorProduct.lid k V).toLinearMap := by
  intro h
  rw [tensorRep_apply, Q.lid_comp_extTensorRep_trivialRep, Q.counit_comul]

/-- The right unit isomorphism `V ⊗ k ≃ V` is a homomorphism of representations: the trivial
representation is a right unit for the tensor product. -/
theorem isRepHom_rid (ρ : H →ₐ[k] Module.End k V) :
    IsRepHom (Q.tensorRep ρ Q.trivialRep) ρ (TensorProduct.rid k V).toLinearMap := by
  intro h
  rw [tensorRep_apply, Q.rid_comp_extTensorRep_trivialRep, Q.comul_counit]

section Pentagon

variable (ρ₁ : H →ₐ[k] Module.End k V) (ρ₂ : H →ₐ[k] Module.End k W)
  (ρ₃ : H →ₐ[k] Module.End k X) (ρ₄ : H →ₐ[k] Module.End k Y)

/-- The action of the fourfold tensor power of `H` on `((V ⊗ W) ⊗ X) ⊗ Y`. -/
noncomputable abbrev act₄ :
    ((H ⊗[k] H) ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k (((V ⊗[k] W) ⊗[k] X) ⊗[k] Y) :=
  extTensorRep (act₃ ρ₁ ρ₂ ρ₃) ρ₄

/-- The action on `(V ⊗ (W ⊗ X)) ⊗ Y`, in terms of the action on `((V ⊗ W) ⊗ X) ⊗ Y`: the
comultiplication is applied to the second leg. -/
theorem act₃_middle (t : (H ⊗[k] H) ⊗[k] H) :
    act₃ ρ₁ (Q.tensorRep ρ₂ ρ₃) ρ₄ t ∘ₗ
        TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id =
      TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄
          (Algebra.TensorProduct.map (comulLast H Q.comul) (AlgHom.id k H) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    rw [extTensorRep_tmul, Algebra.TensorProduct.map_tmul, extTensorRep_tmul,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← Q.assoc_comp_extTensorRep_comulLast ρ₁ ρ₂ ρ₃ s]
    rfl
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The action on `V ⊗ ((W ⊗ X) ⊗ Y)` of the last three legs, in terms of the action on
`((V ⊗ W) ⊗ X) ⊗ Y`. -/
theorem map_id_act₃ (t : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (act₃ ρ₂ ρ₃ ρ₄ t) ∘ₗ
        ((TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id) =
      ((TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id) ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
            (AlgHom.id k H) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine TensorProduct.ext_fourfold fun v w x y => ?_
      simp
    | add s s' hs hs' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, TensorProduct.map_add_right,
        LinearMap.add_comp, LinearMap.comp_add, hs, hs']
  | add s t hs ht =>
    rw [map_add, map_add, map_add, TensorProduct.map_add_right, LinearMap.add_comp,
      LinearMap.comp_add, hs, ht]

/-- The action on `((V ⊗ W) ⊗ X) ⊗ Y` with `V ⊗ W` as one factor: the comultiplication is
applied to the first leg. -/
theorem act₃_first (t : (H ⊗[k] H) ⊗[k] H) :
    act₃ (Q.tensorRep ρ₁ ρ₂) ρ₃ ρ₄ t =
      act₄ ρ₁ ρ₂ ρ₃ ρ₄
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map Q.comul (AlgHom.id k H))
          (AlgHom.id k H) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    rw [extTensorRep_tmul, Algebra.TensorProduct.map_tmul, extTensorRep_tmul,
      Q.extTensorRep_tensorRep_left]
    rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The action on `(V ⊗ W) ⊗ (X ⊗ Y)`, in terms of the action on `((V ⊗ W) ⊗ X) ⊗ Y`: the
comultiplication is applied to the last leg. -/
theorem act₃_last (t : (H ⊗[k] H) ⊗[k] H) :
    act₃ ρ₁ ρ₂ (Q.tensorRep ρ₃ ρ₄) t ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap =
      (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄ (comulLast (H ⊗[k] H) Q.comul t) :=
  (Q.assoc_comp_extTensorRep_comulLast (extTensorRep ρ₁ ρ₂) ρ₃ ρ₄ t).symm

/-- **The pentagon identity** for the associativity constraints of representations of a
quasi-bialgebra. -/
theorem assocMap_pentagon :
    TensorProduct.map LinearMap.id (Q.assocMap ρ₂ ρ₃ ρ₄) ∘ₗ
        Q.assocMap ρ₁ (Q.tensorRep ρ₂ ρ₃) ρ₄ ∘ₗ
          TensorProduct.map (Q.assocMap ρ₁ ρ₂ ρ₃) LinearMap.id =
      Q.assocMap ρ₁ ρ₂ (Q.tensorRep ρ₃ ρ₄) ∘ₗ Q.assocMap (Q.tensorRep ρ₁ ρ₂) ρ₃ ρ₄ := by
  have h1 : TensorProduct.map (Q.assocMap ρ₁ ρ₂ ρ₃) (LinearMap.id : Y →ₗ[k] Y) =
      TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄ (Q.associator.val ⊗ₜ[k] (1 : H)) := by
    rw [extTensorRep_tmul, ← TensorProduct.map_comp, map_one]
    rfl
  have h3 : TensorProduct.map (LinearMap.id : V →ₗ[k] V) (Q.assocMap ρ₂ ρ₃ ρ₄) =
      TensorProduct.map LinearMap.id (TensorProduct.assoc k W X Y).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (act₃ ρ₂ ρ₃ ρ₄ Q.associator.val) := by
    rw [← TensorProduct.map_comp]
    rfl
  have hL : TensorProduct.map LinearMap.id (Q.assocMap ρ₂ ρ₃ ρ₄) ∘ₗ
        Q.assocMap ρ₁ (Q.tensorRep ρ₂ ρ₃) ρ₄ ∘ₗ
          TensorProduct.map (Q.assocMap ρ₁ ρ₂ ρ₃) LinearMap.id =
      (TensorProduct.map LinearMap.id (TensorProduct.assoc k W X Y).toLinearMap ∘ₗ
        (TensorProduct.assoc k V (W ⊗[k] X) Y).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.assoc k V W X).toLinearMap LinearMap.id) ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map
              (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
              (AlgHom.id k H) Q.associator.val *
            Algebra.TensorProduct.map (comulLast H Q.comul) (AlgHom.id k H) Q.associator.val *
            Q.associator.val ⊗ₜ[k] (1 : H)) := by
    rw [h1, h3, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    refine LinearMap.ext fun x => ?_
    have e1 := fun y => LinearMap.congr_fun (Q.act₃_middle ρ₁ ρ₂ ρ₃ ρ₄ Q.associator.val) y
    have e2 := fun y => LinearMap.congr_fun (map_id_act₃ ρ₁ ρ₂ ρ₃ ρ₄ Q.associator.val) y
    simp only [LinearMap.comp_apply] at e1 e2
    simp only [assocMap, LinearMap.comp_apply, e1, e2]
  have hR : Q.assocMap ρ₁ ρ₂ (Q.tensorRep ρ₃ ρ₄) ∘ₗ Q.assocMap (Q.tensorRep ρ₁ ρ₂) ρ₃ ρ₄ =
      ((TensorProduct.assoc k V W (X ⊗[k] Y)).toLinearMap ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap) ∘ₗ
        act₄ ρ₁ ρ₂ ρ₃ ρ₄
          (comulLast (H ⊗[k] H) Q.comul Q.associator.val *
            Algebra.TensorProduct.map (Algebra.TensorProduct.map Q.comul (AlgHom.id k H))
              (AlgHom.id k H) Q.associator.val) := by
    rw [map_mul, Module.End.mul_eq_comp]
    rw [show Q.assocMap ρ₁ ρ₂ (Q.tensorRep ρ₃ ρ₄) =
      (TensorProduct.assoc k V W (X ⊗[k] Y)).toLinearMap ∘ₗ
        act₃ ρ₁ ρ₂ (Q.tensorRep ρ₃ ρ₄) Q.associator.val from rfl,
      show Q.assocMap (Q.tensorRep ρ₁ ρ₂) ρ₃ ρ₄ =
      (TensorProduct.assoc k (V ⊗[k] W) X Y).toLinearMap ∘ₗ
        act₃ (Q.tensorRep ρ₁ ρ₂) ρ₃ ρ₄ Q.associator.val from rfl, Q.act₃_first ρ₁ ρ₂ ρ₃ ρ₄]
    simp only [LinearMap.comp_assoc]
    congr 1
    simp only [← LinearMap.comp_assoc]
    congr 1
    exact Q.act₃_last ρ₁ ρ₂ ρ₃ ρ₄ Q.associator.val
  rw [hL, hR, Q.pentagon]
  congr 1
  exact TensorProduct.ext_fourfold fun _ _ _ _ => rfl

end Pentagon

/-- The action on `(V ⊗ k) ⊗ W`, with the trivial representation in the middle, in terms of
the action on `V ⊗ W`: the counit is applied to the middle leg. -/
theorem act₃_trivialRep (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (t : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id ∘ₗ
        act₃ ρ Q.trivialRep σ t =
      extTensorRep ρ σ (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) (AlgHom.id k H) t) ∘ₗ
        TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine TensorProduct.ext_threefold fun v r w => ?_
      simp [smul_smul, mul_comm]
    | add s s' hs hs' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
        LinearMap.add_comp, hs, hs']
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- **The triangle identity** for the associativity and unit constraints of representations
of a quasi-bialgebra. -/
theorem assocMap_triangle (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
        Q.assocMap ρ Q.trivialRep σ =
      TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id := by
  have h : TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
      (TensorProduct.assoc k V k W).toLinearMap =
      TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id :=
    TensorProduct.ext_threefold fun v r w => by simp [TensorProduct.smul_tmul]
  rw [assocMap, ← LinearMap.comp_assoc, h, Q.act₃_trivialRep, Q.counit_associator, map_one]
  rfl

end QuasiBialgebra

end Hopf
