import Canon.Lemmas.Subfactor.InnerProductBimodule

/-!
# Inner products on the unit bimodule and on tensor products of bimodules

The algebra `A`, as a bimodule over itself, has the inner product `⟨a, b⟩ = a⋆ b`. The tensor
product over `A` of two bimodules with inner products has the inner product
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. For these inner products the adjoint of a tensor product of
maps is the tensor product of the adjoints, and the associativity and unit isomorphisms are
unitary.

## Main definitions

* `Subfactor.BimodPairing.unit`: the inner product of the unit bimodule.
* `Subfactor.BimodPairing.tensor φ ψ`: the inner product of a tensor product.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

namespace BimodPairing

section Unit

variable (A) in
/-- The inner product `⟨a, b⟩ = a⋆ b` of the algebra `A` as a bimodule over itself. -/
def unit : BimodPairing (regularBimod ℂ A) :=
  .mk
    (toFun := fun a b => star ((regularBimod.equiv ℂ A).symm a) * (regularBimod.equiv ℂ A).symm b)
    (map_add_right' := fun a b c => by rw [map_add, mul_add])
    (map_rsmul_right' := fun a b c => by
      rw [regularBimod.equiv_symm_smul, one_mul, unop_op, mul_assoc])
    (star_apply' := fun a b => by rw [star_mul, star_star])
    (map_lsmul_left' := fun c a b => by
      rw [regularBimod.equiv_symm_smul, regularBimod.equiv_symm_smul, unop_one, mul_one, mul_one,
        star_mul, mul_assoc])
    (exists_frame' := ⟨Unit, inferInstance, fun _ => regularBimod.equiv ℂ A 1, fun x => by
      obtain ⟨x, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
      simp [regularBimod.smul_equiv]⟩)

/-- The inner product of the unit bimodule is `⟨a, b⟩ = a⋆ b`. -/
theorem unit_apply (a b : A) :
    unit A (regularBimod.equiv ℂ A a) (regularBimod.equiv ℂ A b) = star a * b := by
  show star ((regularBimod.equiv ℂ A).symm _) * (regularBimod.equiv ℂ A).symm _ = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end Unit

variable {X Y Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

variable (φ : BimodPairing X) (ψ : BimodPairing Y) (χ : BimodPairing Z)

section Contract

/-- The map `x ⊗ y ↦ ⟨u, x⟩ y` from `X ⊗_A Y` to `Y`, for an element `u` of `X`. -/
def contract (u : X) : bimodTensor X Y →+ Y :=
  bimodTensor.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y : Y => (φ u x ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y)
      (fun y y' => smul_add _ y y'))
      (fun x x' => by
        ext y
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, φ.map_add_right,
          TensorProduct.add_tmul, add_smul]))
    (fun c x y => by
      simp only [AddMonoidHom.mk'_apply, φ.map_smul_right]
      rw [← TensorProduct.smul_tmul', smul_assoc, smul_comm])
    (fun x b y => by
      simp only [AddMonoidHom.mk'_apply, φ.map_rsmul_right]
      rw [bimodTensor.lsmul_lsmul])

/-- The contraction with `u` sends the class of `x ⊗ y` to `⟨u, x⟩ y`. -/
@[simp] theorem contract_tmul (u x : X) (y : Y) :
    φ.contract u (bimodTensor.tmul x y) = (φ u x ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y := by
  simp [contract]

/-- The contraction with an element of `X` commutes with the right action of `A`. -/
theorem contract_rsmul (u : X) (a : A) (t : bimodTensor X Y) :
    φ.contract u (((1 : A) ⊗ₜ[ℂ] op a) • t) = ((1 : A) ⊗ₜ[ℂ] op a) • φ.contract (Y := Y) u t := by
  induction t using bimodTensor.induction with
  | h x y =>
    rw [bimodTensor.right_smul_tmul, contract_tmul, contract_tmul, bimodTensor.lsmul_rsmul_comm]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- Every element of `X ⊗_A Y` is recovered from its contractions with a frame of `X`. -/
theorem sum_tmul_contract (F : φ.Frame) (t : bimodTensor X Y) :
    ∑ i, bimodTensor.tmul (F.u i) (φ.contract (F.u i) t) = t := by
  induction t using bimodTensor.induction with
  | h x y =>
    simp only [contract_tmul]
    rw [← F.sum_eq x, bimodTensor.tmul_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bimodTensor.tmul_balanced, F.sum_eq x]
  | hadd s t hs ht =>
    simp only [map_add, bimodTensor.tmul_add, Finset.sum_add_distrib, hs, ht]

end Contract

section Tensor

/-- The inner product of `X ⊗_A Y` as a function: the sum over a frame `u i` of `X` of the inner
products in `Y` of the contractions with `u i`. On classes of pure tensors it is
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` (`Subfactor.BimodPairing.tensorFun_tmul`). -/
noncomputable def tensorFun (s t : bimodTensor X Y) : A :=
  ∑ i, ψ (φ.contract (φ.frame.u i) s) (φ.contract (φ.frame.u i) t)

/-- The inner product of a tensor product is additive in its second variable. -/
theorem tensorFun_add_right (s t t' : bimodTensor X Y) :
    tensorFun φ ψ s (t + t') = tensorFun φ ψ s t + tensorFun φ ψ s t' := by
  simp only [tensorFun, map_add, ψ.map_add_right, Finset.sum_add_distrib]

/-- The inner product of a tensor product is additive in its first variable. -/
theorem tensorFun_add_left (s s' t : bimodTensor X Y) :
    tensorFun φ ψ (s + s') t = tensorFun φ ψ s t + tensorFun φ ψ s' t := by
  simp only [tensorFun, map_add, ψ.map_add_left, Finset.sum_add_distrib]

/-- The inner product of a tensor product on classes of pure tensors. -/
theorem tensorFun_tmul (x x' : X) (y y' : Y) :
    tensorFun φ ψ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') =
      ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
  have h1 : ∀ i, ψ (φ.contract (φ.frame.u i) (bimodTensor.tmul x y))
      (φ.contract (φ.frame.u i) (bimodTensor.tmul x' y')) =
      ψ y ((φ x (((1 : A) ⊗ₜ[ℂ] op (φ (φ.frame.u i) x')) • φ.frame.u i) ⊗ₜ[ℂ]
        (1 : Aᵐᵒᵖ)) • y') := by
    intro i
    rw [contract_tmul, contract_tmul, ψ.map_lsmul_left, φ.star_apply, bimodTensor.lsmul_lsmul,
      φ.map_rsmul_right]
  have h2 : ∀ (s : Finset (Fin φ.frame.n)) (z : Fin φ.frame.n → X),
      ∑ i ∈ s, ψ y ((φ x (z i) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') =
        ψ y ((φ x (∑ i ∈ s, z i) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
    intro s z
    rw [φ.map_sum_right, TensorProduct.sum_tmul, Finset.sum_smul, ψ.map_sum_right]
  rw [tensorFun, Finset.sum_congr rfl fun i _ => h1 i, h2, φ.frame.sum_eq]

omit [StarRing A] in
/-- Two expressions in an element of `X ⊗_A Y` and a parameter that are additive in the former
are equal when they are equal on classes of pure tensors. -/
theorem tensor_induction₂ {W W' : Type*} [AddCommMonoid W'] (F G : bimodTensor X Y → W → W')
    (hF : ∀ s s' t, F (s + s') t = F s t + F s' t)
    (hG : ∀ s s' t, G (s + s') t = G s t + G s' t)
    (h : ∀ x y t, F (bimodTensor.tmul x y) t = G (bimodTensor.tmul x y) t)
    (s : bimodTensor X Y) (t : W) : F s t = G s t := by
  induction s using bimodTensor.induction with
  | h x y => exact h x y t
  | hadd s s' hs hs' => rw [hF, hG, hs, hs']

/-- The inner product `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` of the tensor product `X ⊗_A Y` of two
bimodules with inner products. A frame is formed by the classes `u i ⊗ v j` for frames `u` of `X`
and `v` of `Y`. -/
noncomputable def tensor : BimodPairing (bimodTensor X Y) :=
  .mk
    (toFun := tensorFun φ ψ)
    (map_add_right' := tensorFun_add_right φ ψ)
    (map_rsmul_right' := fun s t a => by
      simp only [tensorFun, contract_rsmul, ψ.map_rsmul_right, Finset.sum_mul])
    (star_apply' := fun s t => by
      simp only [tensorFun, star_sum, ψ.star_apply])
    (map_lsmul_left' := fun a s t => by
      refine tensor_induction₂
        (fun s t => tensorFun φ ψ ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • s) t)
        (fun s t => tensorFun φ ψ s ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t))
        (fun s s' t => by simp only [smul_add, tensorFun_add_left])
        (fun s s' t => by simp only [tensorFun_add_left]) (fun x y t => ?_) s t
      induction t using bimodTensor.induction with
      | h x' y' =>
        simp only [bimodTensor.left_smul_tmul, tensorFun_tmul, φ.map_lsmul_left]
      | hadd t t' ht ht' =>
        simp only [smul_add, tensorFun_add_right] at ht ht' ⊢
        rw [ht, ht'])
    (exists_frame' := by
      refine ⟨Fin φ.frame.n × Fin ψ.frame.n, inferInstance,
        fun p => bimodTensor.tmul (φ.frame.u p.1) (ψ.frame.u p.2), fun t => ?_⟩
      induction t using bimodTensor.induction with
      | h x y =>
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [← φ.sum_tmul_contract φ.frame (bimodTensor.tmul x y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [tensorFun_tmul, bimodTensor.right_smul_tmul, contract_tmul]
        rw [← bimodTensor.tmul_sum_right, ψ.frame.sum_eq]
      | hadd s t hs ht =>
        simp only [tensorFun_add_right, op_add, TensorProduct.tmul_add, add_smul,
          Finset.sum_add_distrib, hs, ht])

/-- The inner product of a tensor product on classes of pure tensors:
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. -/
@[simp] theorem tensor_tmul (x x' : X) (y y' : Y) :
    tensor φ ψ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') =
      ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') :=
  tensorFun_tmul φ ψ x x' y y'

end Tensor

section Unitary

variable {X' Y' : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ' : BimodPairing X') (ψ' : BimodPairing Y')

/-- The adjoint of a tensor product of maps of bimodules is the tensor product of the adjoints. -/
theorem adjoint_map (f : X ⟶ X') (g : Y ⟶ Y') :
    adjoint (tensor φ ψ) (tensor φ' ψ') (bimodTensor.map f g) =
      bimodTensor.map (adjoint φ φ' f) (adjoint ψ ψ' g) := by
  refine (eq_adjoint fun t' t => ?_).symm
  induction t' using bimodTensor.induction with
  | h x' y' =>
    induction t using bimodTensor.induction with
    | h x y =>
      rw [bimodTensor.map_tmul, bimodTensor.map_tmul, tensor_tmul, tensor_tmul,
        adjoint_apply_left, adjoint_apply_left, map_smul]
    | hadd s t hs ht =>
      rw [map_add, (tensor φ ψ).map_add_right, (tensor φ' ψ').map_add_right, hs, ht]
  | hadd s' t' hs ht =>
    rw [map_add, (tensor φ ψ).map_add_left, (tensor φ' ψ').map_add_left, hs, ht]

omit [StarRing A] in
/-- A property of the elements of `(X ⊗_A Y) ⊗_A Z` that holds for the classes of pure tensors
and is stable under sums holds for every element. -/
theorem induction₃ {p : bimodTensor (bimodTensor X Y) Z → Prop}
    (h : ∀ x y z, p (bimodTensor.tmul (bimodTensor.tmul x y) z))
    (hadd : ∀ s t, p s → p t → p (s + t)) (t : bimodTensor (bimodTensor X Y) Z) : p t := by
  induction t using bimodTensor.induction with
  | h s z =>
    induction s using bimodTensor.induction with
    | h x y => exact h x y z
    | hadd s s' hs hs' =>
      rw [bimodTensor.add_tmul]
      exact hadd _ _ hs hs'
  | hadd s t hs ht => exact hadd _ _ hs ht

/-- The associativity isomorphism of bimodules preserves the inner products. -/
theorem tensor_assocHom (s t : bimodTensor (bimodTensor X Y) Z) :
    tensor φ (tensor ψ χ) ((bimodTensor.assocHom X Y Z).hom s)
        ((bimodTensor.assocHom X Y Z).hom t) =
      tensor (tensor φ ψ) χ s t := by
  induction s using induction₃ with
  | h x y z =>
    induction t using induction₃ with
    | h x' y' z' =>
      simp only [bimodTensor.assocHom_tmul, tensor_tmul, bimodTensor.left_smul_tmul]
    | hadd t t' ht ht' =>
      rw [map_add, map_add_right, map_add_right, ht, ht']
  | hadd s s' hs hs' =>
    rw [map_add, map_add_left, map_add_left, hs, hs']

/-- The associativity isomorphism of bimodules is unitary. -/
theorem adjoint_assocHom :
    adjoint (tensor (tensor φ ψ) χ) (tensor φ (tensor ψ χ)) (bimodTensor.assocHom X Y Z) =
      bimodTensor.assocInv X Y Z :=
  adjoint_of_isometry _ _ (bimodTensor.assocIso X Y Z) (tensor_assocHom φ ψ χ)

/-- The left unit isomorphism of bimodules preserves the inner products. -/
theorem tensor_leftUnitorHom (s t : bimodTensor (regularBimod ℂ A) X) :
    φ ((bimodTensor.leftUnitorHom X).hom s) ((bimodTensor.leftUnitorHom X).hom t) =
      tensor (unit A) φ s t := by
  induction s using bimodTensor.induction with
  | h a x =>
    induction t using bimodTensor.induction with
    | h a' x' =>
      rw [bimodTensor.leftUnitorHom_tmul, bimodTensor.leftUnitorHom_tmul, tensor_tmul,
        φ.map_lsmul_left, bimodTensor.lsmul_lsmul]
      rfl
    | hadd t t' ht ht' =>
      rw [map_add, map_add_right, map_add_right, ht, ht']
  | hadd s s' hs hs' =>
    rw [map_add, map_add_left, map_add_left, hs, hs']

/-- The left unit isomorphism of bimodules is unitary. -/
theorem adjoint_leftUnitorHom :
    adjoint (tensor (unit A) φ) φ (bimodTensor.leftUnitorHom X) = bimodTensor.leftUnitorInv X :=
  adjoint_of_isometry _ _ (bimodTensor.leftUnitorIso X) (tensor_leftUnitorHom φ)

/-- The right unit isomorphism of bimodules preserves the inner products. -/
theorem tensor_rightUnitorHom (s t : bimodTensor X (regularBimod ℂ A)) :
    φ ((bimodTensor.rightUnitorHom X).hom s) ((bimodTensor.rightUnitorHom X).hom t) =
      tensor φ (unit A) s t := by
  induction s using bimodTensor.induction with
  | h x b =>
    induction t using bimodTensor.induction with
    | h x' b' =>
      rw [bimodTensor.rightUnitorHom_tmul, bimodTensor.rightUnitorHom_tmul, tensor_tmul,
        φ.map_rsmul_left, φ.map_rsmul_right]
      show _ = star ((regularBimod.equiv ℂ A).symm b) * (regularBimod.equiv ℂ A).symm _
      rw [regularBimod.equiv_symm_smul, unop_one, mul_one]
    | hadd t t' ht ht' =>
      rw [map_add, map_add_right, map_add_right, ht, ht']
  | hadd s s' hs hs' =>
    rw [map_add, map_add_left, map_add_left, hs, hs']

/-- The right unit isomorphism of bimodules is unitary. -/
theorem adjoint_rightUnitorHom :
    adjoint (tensor φ (unit A)) φ (bimodTensor.rightUnitorHom X) = bimodTensor.rightUnitorInv X :=
  adjoint_of_isometry _ _ (bimodTensor.rightUnitorIso X) (tensor_rightUnitorHom φ)

end Unitary

end BimodPairing

end Subfactor
