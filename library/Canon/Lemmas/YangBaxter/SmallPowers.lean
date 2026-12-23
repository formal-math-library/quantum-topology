import Canon.Lemmas.YangBaxter.Stabilisation

/-!
# The second and third tensor powers

The isomorphisms `V ⊗ V ≃ V^{⊗ 2}` and `(V ⊗ V) ⊗ V ≃ V^{⊗ 3}`, and the operators of
`YangBaxter.adjacentSite` on these small tensor powers: on `V^{⊗ 2}` the operator at the
position `0` is the given operator of `V ⊗ V`, and on `V^{⊗ 3}` the operators at the positions
`0` and `1` are `X ⊗ id` and `id ⊗ X`.
-/

open TensorProduct

namespace YangBaxter

section

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The isomorphism `V ⊗ V ≃ V^{⊗ 2}` sending `x ⊗ y` to the pure tensor of the family
`(x, y)`. -/
noncomputable def pairEquiv (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V] :
    V ⊗[k] V ≃ₗ[k] ⨂[k]^2 V :=
  (TensorProduct.congr
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) (0 : Fin 1)).symm
    (LinearEquiv.refl k V)) ≪≫ₗ joinLast k V 1

/-- `pairEquiv` sends `x ⊗ y` to the pure tensor of the family `(x, y)`. -/
theorem pairEquiv_tmul (x y : V) :
    pairEquiv k V (x ⊗ₜ[k] y) = PiTensorProduct.tprod k ![x, y] := by
  simp only [pairEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply', joinLast_tprod_tmul]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The isomorphism `(V ⊗ V) ⊗ V ≃ V^{⊗ 3}` sending `(x ⊗ y) ⊗ z` to the pure tensor of the
family `(x, y, z)`. -/
noncomputable def tripleEquiv (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V]
    [Module k V] : (V ⊗[k] V) ⊗[k] V ≃ₗ[k] ⨂[k]^3 V :=
  (TensorProduct.congr (pairEquiv k V) (LinearEquiv.refl k V)) ≪≫ₗ joinLast k V 2

/-- `tripleEquiv` sends `(x ⊗ y) ⊗ z` to the pure tensor of the family `(x, y, z)`. -/
theorem tripleEquiv_tmul (x y z : V) :
    tripleEquiv k V ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = PiTensorProduct.tprod k ![x, y, z] := by
  simp only [tripleEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, pairEquiv_tmul, joinLast_tprod_tmul]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Through `pairEquiv`, the map `A ⊗ B` is `A` on the factor `0` times `B` on the factor `1`. -/
theorem pairEquiv_conj_map (A B : Module.End k V) :
    (pairEquiv k V).conj (TensorProduct.map A B) = oneSite k V 0 A * oneSite k V 1 B := by
  refine conj_eq_of_comp_eq _ _ _ (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, pairEquiv_tmul,
    Module.End.mul_apply, oneSite_tprod]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Through `pairEquiv`, the map `f ⊗ f` is the second tensor power of `f`. -/
theorem pairEquiv_conj_map_map (f : Module.End k V) :
    (pairEquiv k V).conj (TensorProduct.map f f) = PiTensorProduct.map fun _ : Fin 2 => f := by
  refine conj_eq_of_comp_eq _ _ _ (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, pairEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Through `tripleEquiv`, the map `(f ⊗ f) ⊗ f` is the third tensor power of `f`. -/
theorem tripleEquiv_conj_map_map (f : Module.End k V) :
    (tripleEquiv k V).conj (TensorProduct.map (TensorProduct.map f f) f) =
      PiTensorProduct.map fun _ : Fin 3 => f := by
  refine conj_eq_of_comp_eq _ _ _ (TensorProduct.ext_threefold fun x y z => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, tripleEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Through `tripleEquiv`, the map `(A ⊗ B) ⊗ C` is the product of `A`, `B`, `C` acting on the
factors `0`, `1`, `2`. -/
theorem tripleEquiv_conj_map (A B C : Module.End k V) :
    (tripleEquiv k V).conj (TensorProduct.map (TensorProduct.map A B) C) =
      oneSite k V 0 A * oneSite k V 1 B * oneSite k V 2 C := by
  refine conj_eq_of_comp_eq _ _ _ (TensorProduct.ext_threefold fun x y z => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, tripleEquiv_tmul,
    Module.End.mul_apply, oneSite_tprod]
  congr 1
  funext j
  fin_cases j <;> simp

variable [Module.Free k V] [Module.Finite k V]

/-- On the second tensor power, the operator `adjacentSite` at the position `0` is the given
operator on `V ⊗ V`, read through `pairEquiv`. -/
theorem adjacentSite_two (X : Module.End k (V ⊗[k] V)) :
    adjacentSite k V 2 0 X = (pairEquiv k V).conj X := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [pairEquiv_conj_map]
    exact twoSite_map _ A B
  | hadd X Y hX hY => rw [map_add, map_add, hX, hY]

/-- On the third tensor power, the operator `adjacentSite` at the position `0` is `X ⊗ id` on
`(V ⊗ V) ⊗ V`, read through `tripleEquiv`. -/
theorem adjacentSite_three_zero (X : Module.End k (V ⊗[k] V)) :
    adjacentSite k V 3 0 X = (tripleEquiv k V).conj (LinearMap.rTensor V X) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [LinearMap.rTensor, tripleEquiv_conj_map, ← Module.End.one_eq_id, map_one, mul_one]
    exact twoSite_map _ A B
  | hadd X Y hX hY => rw [map_add, LinearMap.rTensor_add, map_add, hX, hY]

/-- On the third tensor power, the operator `adjacentSite` at the position `1` is `id ⊗ X` on
`(V ⊗ V) ⊗ V`, read through `tripleEquiv`. -/
theorem adjacentSite_three_one (X : Module.End k (V ⊗[k] V)) :
    adjacentSite k V 3 1 X = (tripleEquiv k V).conj (lTensorAssoc k V X) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    have h : lTensorAssoc k V (TensorProduct.map A B) =
        TensorProduct.map (TensorProduct.map LinearMap.id A) B := by
      ext x y z
      simp [lTensorAssoc]
    rw [h, tripleEquiv_conj_map, ← Module.End.one_eq_id, map_one, one_mul]
    exact twoSite_map _ A B
  | hadd X Y hX hY =>
    have h : lTensorAssoc k V (X + Y) = lTensorAssoc k V X + lTensorAssoc k V Y := by
      simp [lTensorAssoc, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
    rw [map_add, h, map_add, hX, hY]

end

end YangBaxter
