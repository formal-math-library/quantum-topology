import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position

/-!
# Operators on two neighbouring factors of a tensor power

For fixed neighbouring factors, `X ↦ id ⊗ X ⊗ id` (`TensorPower.adjacentOperator`) is an algebra
homomorphism; for an automorphism `c` of `W ⊗ W` the operator is the one of an Artin generator in
the braid group representation of `c`.
-/

open scoped TensorProduct

namespace Published3.YangBaxter

/-- Operators on `W ⊗ W` acting on the factors `i` and `i + 1` of a tensor power, as an algebra
homomorphism. -/
noncomputable def adjacentHom (k W : Type*) [CommRing k] [AddCommGroup W] [Module k W] (n : ℕ)
    (i : Fin (n - 1)) : Module.End k (W ⊗[k] W) →ₐ[k] Module.End k (⨂[k]^n W) :=
  AlgHom.ofLinearMap
    { toFun := TensorPower.adjacentOperator k W n i
      map_add' := fun X Y => by
        simp only [TensorPower.adjacentOperator, TensorProduct.map_add_left, map_add]
      map_smul' := fun c X => by
        simp only [TensorPower.adjacentOperator, TensorProduct.map_smul_left, map_smul,
          RingHom.id_apply] }
    (show TensorPower.adjacentOperator k W n i 1 = 1 by
      simp [TensorPower.adjacentOperator, Module.End.one_eq_id])
    (fun X Y => show TensorPower.adjacentOperator k W n i (X * Y) =
        TensorPower.adjacentOperator k W n i X * TensorPower.adjacentOperator k W n i Y by
      simp only [TensorPower.adjacentOperator, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
      congr 1
      ext
      simp)

/-- The values of `adjacentHom`. -/
theorem adjacentHom_apply {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W] (n : ℕ)
    (i : Fin (n - 1)) (X : Module.End k (W ⊗[k] W)) :
    adjacentHom k W n i X = TensorPower.adjacentOperator k W n i X :=
  rfl

/-- The flip acting on the factors `i` and `i + 1` exchanges two entries of a pure tensor. -/
theorem adjacentOperator_comm_tprod {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (i : Fin (n - 1)) (f : Fin n → V) :
    TensorPower.adjacentOperator k V n i (TensorProduct.comm k V V).toLinearMap
        (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k
        (f ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  rw [TensorPower.adjacentOperator_tprod i (a := ⟨i.val, by omega⟩)
    (b := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) (by simp [Fin.ext_iff]) rfl rfl]
  rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorPower.insertTwo_tmul]
  congr 1
  funext j
  rw [Function.comp_apply, Equiv.swap_apply_def, Function.update_apply, Function.update_apply]
  split_ifs <;> simp_all

/-- On three factors the flip of the first two differs from the flip of the last two, for a space
with two linearly independent vectors. -/
theorem adjacentOperator_comm_ne :
    TensorPower.adjacentOperator ℚ (Fin 2 → ℚ) 3 1 (TensorProduct.comm ℚ _ _).toLinearMap ≠
      TensorPower.adjacentOperator ℚ (Fin 2 → ℚ) 3 0 (TensorProduct.comm ℚ _ _).toLinearMap := by
  intro h
  have h1 := DFunLike.congr_fun h (PiTensorProduct.tprod ℚ
    ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1])
  rw [adjacentOperator_comm_tprod, adjacentOperator_comm_tprod] at h1
  have h2 : PiTensorProduct.tprod ℚ (s := fun _ : Fin 3 => Fin 2 → ℚ)
        ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1] =
      PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1] := by
    refine Eq.trans (congrArg _ ?_) (h1.trans (congrArg _ ?_)) <;> funext i <;> fin_cases i <;> rfl
  have h3 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiRing ℚ (Fin 3)
    (1 : ℚ)).compLinearMap fun i => LinearMap.proj (![0, 0, 1] i : Fin 2))) h2
  simp [Fin.prod_univ_three] at h3

/-- The operator of a generator in the braid group representation of `c` is `c` on two neighbouring
tensor factors. -/
theorem braidGeneratorAction_toLinearMap {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ) (i : Fin (m - 1)) :
    (QuantumGroup.braidGeneratorAction c m i).toLinearMap =
      TensorPower.adjacentOperator F W m i c.toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  have h : TuraevBraid.insertPair (F := F) m i f =
      TensorPower.insertTwo (TuraevBraid.lo_ne_hi i) f :=
    TensorProduct.ext' fun x y => by
      rw [TuraevBraid.insertPair_tmul, TensorPower.insertTwo_tmul]
  refine (TuraevBraid.braidGeneratorAction_tprod c m i f).trans ?_
  refine Eq.trans ?_ (TensorPower.adjacentOperator_tprod i (TuraevBraid.lo_ne_hi i) rfl rfl
    c.toLinearMap f).symm
  rw [h]
  rfl

/-- In the braid group representation of `c` the generator `σ_i` acts by `c` on the factors `i` and
`i + 1`, and its inverse by `c⁻¹`. -/
theorem braidGroupRepresentation_sigma {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ) (hc) (i : Fin (m - 1)) :
    (QuantumGroup.braidGroupRepresentation c m hc (BraidGroup.sigma i)).toLinearMap =
        TensorPower.adjacentOperator F W m i c.toLinearMap ∧
      (QuantumGroup.braidGroupRepresentation c m hc (BraidGroup.sigma i)⁻¹).toLinearMap =
        TensorPower.adjacentOperator F W m i c.symm.toLinearMap := by
  have h : QuantumGroup.braidGroupRepresentation c m hc (BraidGroup.sigma i) =
      QuantumGroup.braidGeneratorAction c m i :=
    PresentedGroup.toGroup.of hc
  rw [map_inv, h]
  refine ⟨braidGeneratorAction_toLinearMap c m i, ?_⟩
  have h1 : (QuantumGroup.braidGeneratorAction c m i)⁻¹.toLinearMap *
      (QuantumGroup.braidGeneratorAction c m i).toLinearMap = 1 :=
    LinearMap.ext fun v => (QuantumGroup.braidGeneratorAction c m i).symm_apply_apply v
  have h2 : c.toLinearMap * c.symm.toLinearMap = 1 := LinearMap.ext fun v => c.apply_symm_apply v
  have h3 := congrArg (adjacentHom F W m i) h2
  rw [map_mul, map_one, adjacentHom_apply, adjacentHom_apply,
    ← braidGeneratorAction_toLinearMap] at h3
  exact left_inv_eq_right_inv h1 h3

end Published3.YangBaxter
