import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Lemmas.Subfactor.BimodulePowers

/-!
# A new first factor for the tensor powers, with an arbitrary left algebra

For a subalgebra `N` of a complex algebra `M`, `Subfactor.bimodTensor.consEquiv` identifies the
tensor product over `N` of the `N`-`N` bimodule `M` with the tensor power with `k + 1` factors
with the tensor power with `k + 2` factors. This file does the same when the first factor `M` is
a bimodule over an arbitrary algebra `A` on the left, and the tensor power one over an arbitrary
subalgebra `Q` on the right. The case used for the dual principal graph is that of `M` acting on
itself: the tensor product over `N` of the `M`-`N` bimodule `M` with the tensor power with
`k + 1` factors, an `N`-`Q` bimodule, is the tensor power with `k + 2` factors as an `M`-`Q`
bimodule.

## Main definitions

* `Subfactor.bimodTensor.algConsEquiv N f g j hj Q k`: the isomorphism
  `R ⊗_N TensorPowerSucc N k ≃ TensorPowerSucc N (k + 1)`, `[x ⊗ [t]] ↦ [j x ⊗ t]`, where the
  algebra `R` is identified with `M` by `j` and is an `A`-`N` bimodule along `f : A → R` and
  `g : N → R`.
* `Subfactor.TensorPowerSucc.topConsIso N Q k`: the isomorphism
  `M ⊗_N TensorPowerSucc N k ≅ TensorPowerSucc N (k + 1)` of `M`-`Q` bimodules.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

namespace bimodTensor

variable {A R : Type u} [Ring A] [Algebra ℂ A] [Ring R] [Algebra ℂ R] (f : A →ₐ[ℂ] R)
  (g : ↥N →ₐ[ℂ] R) (j : R ≃ₐ[ℂ] M) (hj : ∀ n : N, j (g n) = n) (Q : Subalgebra ℂ M) (k : ℕ)

/-- The bilinear map `(x, [t]) ↦ [j x ⊗ t]`. -/
noncomputable def algConsAux :
    algBimod f g →ₗ[ℂ] TensorPowerSucc.bimod N N Q k →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearMap.mk₂ ℂ
    (fun x t => TensorPowerSucc.cons N k (j ((algBimod.equiv f g).symm x))
      ((TensorPowerSucc.bimod.equiv N N Q k).symm t))
    (fun x x' t => by rw [map_add, map_add, TensorPowerSucc.cons_add])
    (fun c x t => by rw [algBimod.equiv_symm_base_smul, map_smul, TensorPowerSucc.cons_smul])
    (fun x t t' => by rw [map_add, map_add])
    (fun c x t => by
      obtain ⟨t, rfl⟩ := (TensorPowerSucc.bimod.equiv N N Q k).surjective t
      rw [← TensorPowerSucc.bimod.equiv_base_smul, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply, map_smul])

/-- The value of `algConsAux`. -/
theorem algConsAux_apply (x : R) (t : TensorPowerSucc N k) :
    algConsAux N f g j Q k (algBimod.equiv f g x) (TensorPowerSucc.bimod.equiv N N Q k t) =
      TensorPowerSucc.cons N k (j x) t := rfl

include hj in
/-- The map `algConsAux` is balanced over `N`. -/
theorem algConsAux_balanced (x : algBimod f g) (n : N) (t : TensorPowerSucc.bimod N N Q k) :
    algConsAux N f g j Q k (((1 : A) ⊗ₜ[ℂ] op n) • x) t =
      algConsAux N f g j Q k x ((n ⊗ₜ[ℂ] (1 : (↥Q)ᵐᵒᵖ)) • t) := by
  obtain ⟨x, rfl⟩ := (algBimod.equiv f g).surjective x
  obtain ⟨t, rfl⟩ := (TensorPowerSucc.bimod.equiv N N Q k).surjective t
  rw [algBimod.smul_equiv, TensorPowerSucc.bimod.smul_equiv, algConsAux_apply, algConsAux_apply,
    map_one, one_mul, unop_op, map_mul, hj]
  exact TensorPowerSucc.cons_mul N k (j x) n t

/-- The multilinear map `m ↦ [j⁻¹ (m 0) ⊗ [m 1 ⊗ ⋯ ⊗ m (k + 1)]]`. -/
noncomputable def algUnconsAux : MultilinearMap ℂ (fun _ : Fin (k + 2) => M)
    (bimodTensor (algBimod f g) (TensorPowerSucc.bimod N N Q k)) where
  toFun m := tmul (algBimod.equiv f g (j.symm (m 0)))
    (TensorPowerSucc.bimod.equiv N N Q k (TensorPowerSucc.mkMulti N k (Fin.tail m)))
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    induction i using Fin.cases with
    | zero => simp [add_tmul]
    | succ i =>
      have h0 : ∀ v, Function.update m i.succ v 0 = m 0 := fun v =>
        Function.update_of_ne (Fin.succ_ne_zero i).symm v m
      simp [Fin.tail_update_succ, tmul_add, h0]
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    induction i using Fin.cases with
    | zero => simp [algBimod.equiv_base_smul, base_smul_tmul]
    | succ i =>
      have h0 : ∀ v, Function.update m i.succ v 0 = m 0 := fun v =>
        Function.update_of_ne (Fin.succ_ne_zero i).symm v m
      simp [Fin.tail_update_succ, TensorPowerSucc.bimod.equiv_base_smul, tmul_base_smul, h0]

/-- The value of `algUnconsAux`. -/
theorem algUnconsAux_apply (m : Fin (k + 2) → M) :
    algUnconsAux N f g j Q k m = tmul (algBimod.equiv f g (j.symm (m 0)))
      (TensorPowerSucc.bimod.equiv N N Q k
        (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m)))) := rfl

include hj in
/-- The map `algUnconsAux` takes the same value on the two sides of every relation over `N`. -/
theorem algUnconsAux_balanced (m : Fin (k + 2) → M) (i : Fin (k + 1)) (n : N) :
    algUnconsAux N f g j Q k (Function.update m i.castSucc (m i.castSucc * n)) =
      algUnconsAux N f g j Q k (Function.update m i.succ (n * m i.succ)) := by
  induction i using Fin.cases with
  | zero =>
    rw [algUnconsAux_apply, algUnconsAux_apply]
    have key := tmul_balanced (A := A) (C := Q) (algBimod.equiv f g (j.symm (m 0))) n
      (TensorPowerSucc.bimod.equiv N N Q k
        (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m))))
    rw [algBimod.smul_equiv, TensorPowerSucc.bimod.smul_equiv] at key
    have h2 := TensorPowerSucc.tmul_one_smul_mk_tprod N k (n : M) (Fin.tail m)
    rw [map_one, one_mul, unop_op] at key
    have h3 : ((n ⊗ₜ[ℂ] (1 : (↥Q)ᵐᵒᵖ) : ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) •
        TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m))) =
        TensorPowerSucc.mk N k (FreePower.tprod k
          (Function.update (Fin.tail m) 0 ((n : M) * Fin.tail m 0))) := h2
    have h4 : j.symm (m 0) * g n = j.symm (m 0 * (n : M)) := by
      apply j.injective
      rw [map_mul, hj, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [h3, h4] at key
    have e1 : Function.update m (Fin.castSucc (0 : Fin (k + 1))) (m (Fin.castSucc 0) * (n : M)) 0 =
        m 0 * (n : M) := by simp
    have e2 : Fin.tail (Function.update m (Fin.castSucc (0 : Fin (k + 1)))
        (m (Fin.castSucc 0) * (n : M))) = Fin.tail m := by simp
    have e3 : Function.update m (Fin.succ (0 : Fin (k + 1))) ((n : M) * m (Fin.succ 0)) 0 =
        m 0 := Function.update_of_ne (Fin.succ_ne_zero 0).symm _ m
    have e4 : Fin.tail (Function.update m (Fin.succ (0 : Fin (k + 1))) ((n : M) * m (Fin.succ 0))) =
        Function.update (Fin.tail m) 0 ((n : M) * Fin.tail m 0) := by
      rw [Fin.tail_update_succ]
      rfl
    rw [e1, e2, e3, e4]
    exact key
  | succ i =>
    rw [algUnconsAux_apply, algUnconsAux_apply]
    have e1 : Function.update m i.succ.castSucc (m i.succ.castSucc * (n : M)) 0 = m 0 := by
      rw [← Fin.succ_castSucc]
      exact Function.update_of_ne (Fin.succ_ne_zero _).symm _ m
    have e2 : Fin.tail (Function.update m i.succ.castSucc (m i.succ.castSucc * (n : M))) =
        Function.update (Fin.tail m) i.castSucc (Fin.tail m i.castSucc * (n : M)) := by
      rw [← Fin.succ_castSucc, Fin.tail_update_succ]
      rfl
    have e3 : Function.update m i.succ.succ ((n : M) * m i.succ.succ) 0 = m 0 :=
      Function.update_of_ne (Fin.succ_ne_zero _).symm _ m
    have e4 : Fin.tail (Function.update m i.succ.succ ((n : M) * m i.succ.succ)) =
        Function.update (Fin.tail m) i.succ ((n : M) * Fin.tail m i.succ) := by
      rw [Fin.tail_update_succ]
      rfl
    rw [e1, e2, e3, e4, TensorPowerSucc.mk_tprod_update_mul N k (Fin.tail m) i n]

/-- The map `[x ⊗ [t]] ↦ [j x ⊗ t]`. -/
noncomputable def algConsK :
    bimodTensor (algBimod f g) (TensorPowerSucc.bimod N N Q k) →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  liftK (algConsAux N f g j Q k) (algConsAux_balanced N f g j hj Q k)

/-- The map `algConsK` on the class of a pure tensor. -/
theorem algConsK_tmul (x : R) (t : TensorPowerSucc N k) :
    algConsK N f g j hj Q k (tmul (algBimod.equiv f g x) (TensorPowerSucc.bimod.equiv N N Q k t)) =
      TensorPowerSucc.cons N k (j x) t :=
  liftK_tmul _ _ _ _

/-- The tensor product over `N` of an algebra `R`, identified with `M` by `j` and seen as an
`A`-`N` bimodule along `f : A → R` and `g : N → R`, with the tensor power with `k + 1` factors is
the tensor power with `k + 2` factors: `[x ⊗ [t]] ↦ [j x ⊗ t]`. -/
noncomputable def algConsEquiv :
    bimodTensor (algBimod f g) (TensorPowerSucc.bimod N N Q k) ≃ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearEquiv.ofLinearMap (algConsK N f g j hj Q k)
    (TensorPowerSucc.lift N (k + 1) (algUnconsAux N f g j Q k)
      (algUnconsAux_balanced N f g j hj Q k))
    (by
      ext t
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [LinearMap.comp_apply, TensorPowerSucc.lift_mk_tprod, LinearMap.id_apply,
          algUnconsAux_apply, algConsK_tmul, AlgEquiv.apply_symm_apply,
          TensorPowerSucc.cons_mk_tprod, Fin.cons_self_tail]
      | add x y hx hy => rw [map_add, hx, hy, map_add])
    (ext_k fun x t => by
      obtain ⟨x, rfl⟩ := (algBimod.equiv f g).surjective x
      obtain ⟨t, rfl⟩ := (TensorPowerSucc.bimod.equiv N N Q k).surjective t
      rw [LinearMap.comp_apply, LinearMap.id_apply, algConsK_tmul]
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [TensorPowerSucc.cons_mk_tprod, TensorPowerSucc.lift_mk_tprod, algUnconsAux_apply,
          Fin.cons_zero, Fin.tail_cons, AlgEquiv.symm_apply_apply]
      | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, tmul_add])

/-- The isomorphism `algConsEquiv` on classes of pure tensors: `[x ⊗ [m 0 ⊗ ⋯ ⊗ m k]]` goes to
`[j x ⊗ m 0 ⊗ ⋯ ⊗ m k]`. -/
theorem algConsEquiv_tmul (x : R) (m : Fin (k + 1) → M) :
    algConsEquiv N f g j hj Q k (tmul (algBimod.equiv f g x)
        (TensorPowerSucc.bimod.equiv N N Q k (TensorPowerSucc.mk N k (FreePower.tprod k m)))) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.cons (j x) m)) :=
  (algConsK_tmul N f g j hj Q k x _).trans (TensorPowerSucc.cons_mk_tprod N k (j x) m)

/-- The isomorphism `algConsEquiv` respects the action of `A` on the left, through `j ∘ f`, and
that of `Q` on the right. -/
theorem algConsEquiv_smul (a : A) (q : Q)
    (t : bimodTensor (algBimod f g) (TensorPowerSucc.bimod N N Q k)) :
    algConsEquiv N f g j hj Q k ((a ⊗ₜ[ℂ] op q) • t) =
      (j (f a) ⊗ₜ[ℂ] op (q : M)) • algConsEquiv N f g j hj Q k t := by
  induction t using induction with
  | h x y =>
    obtain ⟨x, rfl⟩ := (algBimod.equiv f g).surjective x
    obtain ⟨y, rfl⟩ := (TensorPowerSucc.bimod.equiv N N Q k).surjective y
    induction y using TensorPowerSucc.induction_on with
    | tprod m =>
      rw [smul_tmul, algBimod.smul_equiv, TensorPowerSucc.bimod.smul_equiv, algConsEquiv_tmul]
      have h1 : (((1 : N) ⊗ₜ[ℂ] op q : ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) •
          TensorPowerSucc.mk N k (FreePower.tprod k m)) =
          TensorPowerSucc.mk N k (FreePower.tprod k
            (Function.update m (Fin.last k) (m (Fin.last k) * (q : M)))) :=
        TensorPowerSucc.one_tmul_smul_mk_tprod N k (q : M) m
      rw [h1, algConsEquiv_tmul, TensorPowerSucc.tmul_smul_mk_tprod]
      congr 2
      rw [Fin.update_cons_zero, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, ← Fin.cons_update,
        unop_one, map_one, mul_one, map_mul]
    | add s t hs ht =>
      rw [map_add, tmul_add, smul_add, map_add, hs, ht, map_add, smul_add]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

end bimodTensor

namespace TensorPowerSucc

variable (Q : Subalgebra ℂ M) (k : ℕ)

/-- The inclusion of `N` in `⊤`, followed by the identification of `⊤` with `M`, is the
inclusion of `N` in `M`. -/
theorem topEquiv_topInclusion (n : N) :
    (Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M) (topInclusion N n) = n := rfl

/-- The tensor product over `N` of the `M`-`N` bimodule `M` with the tensor power with `k + 1`
factors, an `N`-`Q` bimodule, is the tensor power with `k + 2` factors, as `M`-`Q` bimodules:
`[x ⊗ [t]] ↦ [x ⊗ t]`. -/
noncomputable def topConsLinearEquiv :
    bimodTensor (algBimod (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N))
        (bimod N N Q k) ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ] bimod N ⊤ Q (k + 1) :=
  { toFun := fun t => bimod.equiv N ⊤ Q (k + 1)
      (bimodTensor.algConsEquiv N (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)
        Subalgebra.topEquiv (topEquiv_topInclusion N) Q k t)
    map_add' := fun s t => by rw [map_add, map_add]
    map_smul' := fun r t => by
      induction r using TensorProduct.induction_on with
      | zero =>
        have h0 := zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) t
        have h1 := zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (bimod.equiv N ⊤ Q (k + 1)
          (bimodTensor.algConsEquiv N (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)
            Subalgebra.topEquiv (topEquiv_topInclusion N) Q k t))
        rw [h0, RingHom.id_apply, h1, map_zero, map_zero]
      | tmul a c =>
        have h := bimodTensor.algConsEquiv_smul N (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))
          (topInclusion N) Subalgebra.topEquiv (topEquiv_topInclusion N) Q k a (unop c) t
        rw [op_unop] at h
        rw [h]
        rfl
      | add r s hr hs =>
        rw [RingHom.id_apply] at hr hs ⊢
        have h0 := add_smul r s t
        have h1 := add_smul r s (bimod.equiv N ⊤ Q (k + 1)
          (bimodTensor.algConsEquiv N (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)
            Subalgebra.topEquiv (topEquiv_topInclusion N) Q k t))
        rw [h0, h1, map_add, map_add, hr, hs]
    invFun := fun t => (bimodTensor.algConsEquiv N (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))
      (topInclusion N) Subalgebra.topEquiv (topEquiv_topInclusion N) Q k).symm
        ((bimod.equiv N ⊤ Q (k + 1)).symm t)
    left_inv := fun t => by
      dsimp only
      rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    right_inv := fun t => by
      dsimp only
      rw [LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }

/-- The tensor product over `N` of the `M`-`N` bimodule `M` with the tensor power with `k + 1`
factors, an `N`-`Q` bimodule, is the tensor power with `k + 2` factors, as an isomorphism of
`M`-`Q` bimodules. -/
noncomputable def topConsIso :
    bimodTensor (topLeftBimod N) (bimod N N Q k) ≅ bimod N ⊤ Q (k + 1) :=
  (topConsLinearEquiv N Q k).toModuleIso

end TensorPowerSucc

end Subfactor
