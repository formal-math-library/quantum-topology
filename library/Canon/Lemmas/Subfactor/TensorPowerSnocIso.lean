import Canon.Lemmas.Subfactor.TopBimodule
import Canon.Lemmas.Subfactor.TensorPowerSnoc

/-!
# Adding a factor to a tensor power, as an isomorphism of bimodules

For a subalgebra `N` of a complex algebra `M` and a subalgebra `P` of `M`, the tensor power
`M ⊗_N ⋯ ⊗_N M` with `k + 2` factors, as a bimodule over `P` and `M`, is the tensor product over
`N` of the tensor power with `k + 1` factors, as a bimodule over `P` and `N`, and of `M`, as a
bimodule over `N` and `M`.

## Main definitions

* `Subfactor.TensorPowerSucc.snocEquiv N P k`: the linear equivalence `[[y] ⊗ x] ↦ [y ⊗ x]`.
* `Subfactor.TensorPowerSucc.snocIso N P k`: the same map as an isomorphism of bimodules over
  `P` and `M`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

namespace TensorPowerSucc

variable (P : Subalgebra ℂ M) (k : ℕ)

/-- The identification of the tensor power with the bimodule respects the action of the complex
numbers, in the other direction. -/
theorem bimod.equiv_symm_base_smul (Q : Subalgebra ℂ M) (c : ℂ) (t : bimod N P Q k) :
    (bimod.equiv N P Q k).symm (c • t) = c • (bimod.equiv N P Q k).symm t := by
  obtain ⟨t, rfl⟩ := (bimod.equiv N P Q k).surjective t
  rw [← bimod.equiv_base_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- The bilinear map `([y], x) ↦ [y ⊗ x]` on the tensor power with `k + 1` factors and `M`. -/
noncomputable def snocAux :
    bimod N P N k →ₗ[ℂ] topRightBimod N →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearMap.mk₂ ℂ
    (fun y x => snoc N k ((bimod.equiv N P N k).symm y)
      (((algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).symm x :
        ↥(⊤ : Subalgebra ℂ M)) : M))
    (fun y y' x => by rw [map_add, map_add, LinearMap.add_apply])
    (fun c y x => by rw [bimod.equiv_symm_base_smul, map_smul, LinearMap.smul_apply])
    (fun y x x' => by rw [map_add, Subalgebra.coe_add, map_add])
    (fun c y x => by rw [algBimod.equiv_symm_base_smul, Subalgebra.coe_smul, map_smul])

/-- The value of `snocAux`. -/
theorem snocAux_apply (y : TensorPowerSucc N k) (x : ↥(⊤ : Subalgebra ℂ M)) :
    snocAux N P k (bimod.equiv N P N k y)
      (algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) x) =
      snoc N k y (x : M) := rfl

/-- The map `snocAux` is balanced over `N`. -/
theorem snocAux_balanced (y : bimod N P N k) (n : N) (x : topRightBimod N) :
    snocAux N P k (((1 : P) ⊗ₜ[ℂ] op n) • y) x =
      snocAux N P k y ((n ⊗ₜ[ℂ] (1 : (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)) • x) := by
  obtain ⟨y, rfl⟩ := (bimod.equiv N P N k).surjective y
  obtain ⟨x, rfl⟩ := (algBimod.equiv (topInclusion N)
    (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).surjective x
  rw [algBimod.smul_equiv, bimod.tmul_smul_equiv, snocAux_apply, snocAux_apply,
    OneMemClass.coe_one, snoc_one_tmul_smul, unop_one, map_one, mul_one]
  rfl

/-- The map `[[y] ⊗ x] ↦ [y ⊗ x]`. -/
noncomputable def snocK :
    bimodTensor (bimod N P N k) (topRightBimod N) →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  bimodTensor.liftK (snocAux N P k) (snocAux_balanced N P k)

/-- The map `snocK` on the class of a pure tensor. -/
theorem snocK_tmul (y : TensorPowerSucc N k) (x : ↥(⊤ : Subalgebra ℂ M)) :
    snocK N P k (bimodTensor.tmul (bimod.equiv N P N k y)
      (algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) x)) =
      snoc N k y (x : M) :=
  bimodTensor.liftK_tmul _ _ _ _

/-- The inclusion of `M` in its subalgebra `⊤`, as a linear map. -/
noncomputable def toTop : M →ₗ[ℂ] ↥(⊤ : Subalgebra ℂ M) :=
  (Subalgebra.topEquiv (R := ℂ) (A := M)).symm.toLinearMap

/-- The underlying element of `toTop x` is `x`. -/
theorem coe_toTop (x : M) : ((toTop x : ↥(⊤ : Subalgebra ℂ M)) : M) = x := rfl

/-- The map `toTop` on the underlying element of an element of `⊤`. -/
theorem toTop_coe (x : ↥(⊤ : Subalgebra ℂ M)) : toTop (x : M) = x := rfl

/-- The bilinear map `(y, x) ↦ [[y] ⊗ x]`. -/
noncomputable def unsnocAux :
    TensorPowerSucc N k →ₗ[ℂ] M →ₗ[ℂ] bimodTensor (bimod N P N k) (topRightBimod N) :=
  LinearMap.mk₂ ℂ
    (fun y x => bimodTensor.tmul (bimod.equiv N P N k y)
      (algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (toTop x)))
    (fun y y' x => by rw [map_add, bimodTensor.add_tmul])
    (fun c y x => by rw [bimod.equiv_base_smul, bimodTensor.base_smul_tmul])
    (fun y x x' => by rw [map_add, map_add, bimodTensor.tmul_add])
    (fun c y x => by rw [map_smul, algBimod.equiv_base_smul, bimodTensor.tmul_base_smul])

/-- The value of `unsnocAux`. -/
theorem unsnocAux_apply (y : TensorPowerSucc N k) (x : M) :
    unsnocAux N P k y x = bimodTensor.tmul (bimod.equiv N P N k y)
      (algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (toTop x)) := rfl

/-- The map `unsnocAux` takes the same value on the two sides of the relation over `N` at the
new factor. -/
theorem unsnocAux_balanced (n : N) (y : TensorPowerSucc N k) (x : M) :
    unsnocAux N P k (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) x = unsnocAux N P k y (n * x) := by
  rw [unsnocAux_apply, unsnocAux_apply]
  have h1 : bimod.equiv N P N k (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) =
      ((1 : P) ⊗ₜ[ℂ] op n : ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) • bimod.equiv N P N k y := by
    rw [bimod.tmul_smul_equiv, OneMemClass.coe_one]
  have h2 : algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))
        (toTop ((n : M) * x)) =
      (n ⊗ₜ[ℂ] (1 : (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)) •
        algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (toTop x) := by
    rw [algBimod.smul_equiv, unop_one, map_one, mul_one]
    rfl
  rw [h1, h2, bimodTensor.tmul_balanced]

/-- The tensor product over `N` of the tensor power with `k + 1` factors, as a bimodule over `P`
and `N`, and of `M` is the tensor power with `k + 2` factors. -/
noncomputable def snocEquiv :
    bimodTensor (bimod N P N k) (topRightBimod N) ≃ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearEquiv.ofLinearMap (snocK N P k)
    (snocLift N k (unsnocAux N P k) (unsnocAux_balanced N P k))
    (by
      ext t
      induction t using snoc_induction with
      | snoc y x =>
        rw [LinearMap.comp_apply, snocLift_snoc, unsnocAux_apply, snocK_tmul, coe_toTop,
          LinearMap.id_apply]
      | add s t hs ht => rw [map_add, hs, ht, map_add])
    (bimodTensor.ext_k fun y x => by
      obtain ⟨y, rfl⟩ := (bimod.equiv N P N k).surjective y
      obtain ⟨x, rfl⟩ := (algBimod.equiv (topInclusion N)
        (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).surjective x
      rw [LinearMap.comp_apply, snocK_tmul, snocLift_snoc, unsnocAux_apply, toTop_coe,
        LinearMap.id_apply])

/-- The equivalence `snocEquiv` on the class of a pure tensor. -/
theorem snocEquiv_tmul (y : TensorPowerSucc N k) (x : ↥(⊤ : Subalgebra ℂ M)) :
    snocEquiv N P k (bimodTensor.tmul (bimod.equiv N P N k y)
      (algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) x)) =
      snoc N k y (x : M) :=
  snocK_tmul N P k y x

/-- The isomorphism respects the two actions. -/
theorem snocEquiv_smul (p : P) (q : (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
    (t : bimodTensor (bimod N P N k) (topRightBimod N)) :
    snocEquiv N P k ((p ⊗ₜ[ℂ] q) • t) =
      ((p : M) ⊗ₜ[ℂ] op ((unop q : ↥(⊤ : Subalgebra ℂ M)) : M)) • snocEquiv N P k t := by
  induction t using bimodTensor.induction with
  | h y x =>
    obtain ⟨y, rfl⟩ := (bimod.equiv N P N k).surjective y
    obtain ⟨x, rfl⟩ := (algBimod.equiv (topInclusion N)
      (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).surjective x
    have h1 : (p ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ) : ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) • bimod.equiv N P N k y =
        bimod.equiv N P N k (((p : M) ⊗ₜ[ℂ] op (1 : M)) • y) :=
      bimod.tmul_smul_equiv N P N k p 1 y
    rw [bimodTensor.smul_tmul, algBimod.smul_equiv, h1, snocEquiv_tmul, snocEquiv_tmul,
      tmul_smul_snoc, map_one, one_mul]
    rfl
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The tensor product over `N` of the tensor power with `k + 1` factors, as a bimodule over `P`
and `N`, and of `M`, as a bimodule over `N` and `M`, is the tensor power with `k + 2` factors as
a bimodule over `P` and `M`: `[[y] ⊗ x] ↦ [y ⊗ x]`. -/
noncomputable def snocIso :
    bimodTensor (bimod N P N k) (topRightBimod N) ≅ bimod N P ⊤ (k + 1) :=
  bimodTensor.isoOfPure ((snocEquiv N P k).toAddEquiv.trans (bimod.equiv N P ⊤ (k + 1)))
    (fun p q t => (congrArg (bimod.equiv N P ⊤ (k + 1)) (snocEquiv_smul N P k p q t)).trans rfl)

end TensorPowerSucc

end Subfactor
