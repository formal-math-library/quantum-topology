import Canon.Lemmas.YangBaxter.SiteOperator
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Splitting off the last tensor factor

The isomorphism `V^{⊗ n} ⊗ V ≃ V^{⊗ (n + 1)}` that appends a last tensor factor, the way it
transports operators acting on chosen tensor factors, and the trace identity that is behind the
invariance of Turaev's braid invariant under stabilisation: inside the trace on `V^{⊗ (n + 1)}`
an operator acting on the last two factors may be replaced by its partial trace. The last
section defines the partial trace over the last tensor factor of a tensor power and the iterated
partial trace, and shows that the latter is the ordinary trace.
-/

open TensorProduct

namespace YangBaxter

section Join

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The isomorphism `V^{⊗ n} ⊗ V ≃ V^{⊗ (n + 1)}` appending a last tensor factor: it sends
`(v₀ ⊗ ⋯ ⊗ v_{n-1}) ⊗ x` to `v₀ ⊗ ⋯ ⊗ v_{n-1} ⊗ x`. -/
noncomputable def joinLast (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
    (n : ℕ) : (⨂[k]^n V) ⊗[k] V ≃ₗ[k] ⨂[k]^(n + 1) V :=
  (TensorProduct.congr (LinearEquiv.refl k (⨂[k]^n V))
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) (0 : Fin 1)).symm) ≪≫ₗ
    TensorPower.mulEquiv

/-- `joinLast` on pure tensors: the family of vectors is extended by the new last vector. -/
theorem joinLast_tprod_tmul (n : ℕ) (a : Fin n → V) (x : V) :
    joinLast k V n (PiTensorProduct.tprod k a ⊗ₜ[k] x) =
      PiTensorProduct.tprod k (Fin.snoc (α := fun _ => V) a x) := by
  have h := TensorPower.tprod_mul_tprod k a (fun _ : Fin 1 => x)
  rw [TensorPower.gMul_def, Fin.append_right_eq_snoc] at h
  simp only [joinLast, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  exact h

/-- Two linear maps out of `V^{⊗ n} ⊗ V` that agree on the tensors `(⨂ a) ⊗ x` are equal. -/
theorem hom_ext_tprod_tmul {n : ℕ} {P : Type*} [AddCommGroup P] [Module k P]
    {f g : (⨂[k]^n V) ⊗[k] V →ₗ[k] P}
    (h : ∀ (a : Fin n → V) (x : V),
      f (PiTensorProduct.tprod k a ⊗ₜ[k] x) = g (PiTensorProduct.tprod k a ⊗ₜ[k] x)) : f = g := by
  apply TensorProduct.ext
  apply PiTensorProduct.ext
  ext a x
  exact h a x

/-- If a linear equivalence intertwines two endomorphisms, it conjugates one to the other. -/
theorem conj_eq_of_comp_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (e : M ≃ₗ[k] N) (f : Module.End k M) (g : Module.End k N)
    (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) : e.conj f = g := by
  ext x
  have h' := congrArg (fun φ => φ (e.symm x)) h
  simpa [LinearEquiv.conj_apply] using h'

/-- Through `joinLast`, the operator `A` on the factor `p` of `V^{⊗ n}`, tensored with the
identity of `V`, is the operator `A` on the factor `p` of `V^{⊗ (n + 1)}`. -/
theorem joinLast_conj_rTensor_oneSite (n : ℕ) (p : Fin n) (A : Module.End k V) :
    (joinLast k V n).conj (LinearMap.rTensor V (oneSite k V p A)) = oneSite k V p.castSucc A := by
  refine conj_eq_of_comp_eq _ _ _ (hom_ext_tprod_tmul fun a x => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, oneSite_tprod,
    joinLast_tprod_tmul, Fin.snoc_update, Fin.snoc_castSucc]

/-- Through `joinLast`, the operator `id ⊗ B` on `V^{⊗ n} ⊗ V` is the operator `B` on the last
factor of `V^{⊗ (n + 1)}`. -/
theorem joinLast_conj_lTensor (n : ℕ) (B : Module.End k V) :
    (joinLast k V n).conj (LinearMap.lTensor (⨂[k]^n V) B) = oneSite k V (Fin.last n) B := by
  refine conj_eq_of_comp_eq _ _ _ (hom_ext_tprod_tmul fun a x => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul, oneSite_tprod,
    joinLast_tprod_tmul, Fin.update_snoc_last, Fin.snoc_last]

/-- Through `joinLast`, the operator `f^{⊗ n} ⊗ f` is the tensor power `f^{⊗ (n + 1)}`. -/
theorem joinLast_conj_map (n : ℕ) (f : Module.End k V) :
    (joinLast k V n).conj (TensorProduct.map (PiTensorProduct.map fun _ : Fin n => f) f) =
      PiTensorProduct.map fun _ : Fin (n + 1) => f := by
  refine conj_eq_of_comp_eq _ _ _ (hom_ext_tprod_tmul fun a x => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, joinLast_tprod_tmul]
  congr 1
  funext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp

variable [Module.Free k V] [Module.Finite k V]

/-- Through `joinLast`, an operator on the factors `(p, q)` of `V^{⊗ n}`, tensored with the
identity of `V`, is the same operator on the factors `(p, q)` of `V^{⊗ (n + 1)}`. -/
theorem joinLast_conj_rTensor_twoSite (n : ℕ) {p q : Fin n} (h : p ≠ q)
    (X : Module.End k (V ⊗[k] V)) :
    (joinLast k V n).conj (LinearMap.rTensor V (twoSite k V h X)) =
      twoSite k V (i := p.castSucc) (j := q.castSucc)
        (fun h' => h (Fin.castSucc_injective n h')) X := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map, twoSite_map, Module.End.mul_eq_comp, LinearMap.rTensor_comp,
      LinearEquiv.conj_comp, joinLast_conj_rTensor_oneSite, joinLast_conj_rTensor_oneSite,
      Module.End.mul_eq_comp]
  | hadd X Y hX hY =>
    rw [map_add, LinearMap.rTensor_add, map_add, hX, hY, map_add]

end Join

section Field

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- An operator acting on the last two factors of `V^{⊗ (n + 1)}`, read on `V^{⊗ n} ⊗ V`, has
as partial trace over the last factor the partial trace of the operator, acting on the factor `p`
of `V^{⊗ n}`. -/
theorem partialTraceRight_joinLast_symm_conj_twoSite (n : ℕ) (p : Fin n)
    (X : Module.End k (V ⊗[k] V)) :
    partialTraceRight k (⨂[k]^n V) V
        ((joinLast k V n).symm.conj
          (twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X)) =
      oneSite k V p (partialTraceRight k V V X) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map, ← joinLast_conj_rTensor_oneSite, ← joinLast_conj_lTensor,
      Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearEquiv.conj_symm_conj,
      LinearMap.rTensor, LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.id_comp,
      LinearMap.comp_id, partialTraceRight_map, partialTraceRight_map, map_smul]
  | hadd X Y hX hY =>
    rw [map_add, map_add, map_add, hX, hY, map_add, map_add]

/-- The trace identity behind the invariance under stabilisation: inside the trace on
`V^{⊗ (n + 1)}`, an operator `X` acting on the factor `p` and on the last factor, between two
operators that do not touch the last factor, may be replaced by its partial trace acting on the
factor `p` of `V^{⊗ n}`. -/
theorem trace_rTensor_mul_twoSite_mul_rTensor (n : ℕ) (p : Fin n)
    (F G : Module.End k (⨂[k]^n V)) (X : Module.End k (V ⊗[k] V)) :
    LinearMap.trace k (⨂[k]^(n + 1) V)
        ((joinLast k V n).conj (LinearMap.rTensor V F) *
          twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X *
          (joinLast k V n).conj (LinearMap.rTensor V G)) =
      LinearMap.trace k (⨂[k]^n V) (F * oneSite k V p (partialTraceRight k V V X) * G) := by
  have h : twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X =
      (joinLast k V n).conj ((joinLast k V n).symm.conj
        (twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X)) :=
    (LinearEquiv.conj_conj_symm _ _).symm
  rw [h, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', ← trace_partialTraceRight,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, partialTraceRight_mul_rTensor,
    partialTraceRight_rTensor_mul, partialTraceRight_joinLast_symm_conj_twoSite]

end Field

/-! ### Iterated partial traces

The partial trace `Tr_{n+1} : End (V^{⊗ (n + 1)}) → End (V^{⊗ n})` over the last tensor factor
and the iterated partial trace `Tr_1 ∘ Tr_2 ∘ ⋯ ∘ Tr_n : End (V^{⊗ n}) → k`, which is the ordinary
trace on `V^{⊗ n}`. -/

section IteratedTrace

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The partial trace `Tr_{n+1} : End (V^{⊗ (n + 1)}) → End (V^{⊗ n})` over the last tensor
factor: the partial trace over the second factor of `V^{⊗ n} ⊗ V`, read through the isomorphism
`V^{⊗ n} ⊗ V ≃ V^{⊗ (n + 1)}`. -/
noncomputable def traceLast (n : ℕ) :
    Module.End k (⨂[k]^(n + 1) V) →ₗ[k] Module.End k (⨂[k]^n V) :=
  partialTraceRight k (⨂[k]^n V) V ∘ₗ ((joinLast k V n).symm.conj).toLinearMap

variable {k V}

/-- On a product `F ⊗ g` of an endomorphism of `V^{⊗ n}` and an endomorphism of `V`, read on
`V^{⊗ (n + 1)}`, the partial trace over the last factor is `Tr g • F`. -/
theorem traceLast_conj_map (n : ℕ) (F : Module.End k (⨂[k]^n V)) (g : Module.End k V) :
    traceLast k V n ((joinLast k V n).conj (TensorProduct.map F g)) =
      LinearMap.trace k V g • F := by
  rw [traceLast, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_symm_conj,
    partialTraceRight_map]

/-- The trace of the partial trace over the last tensor factor is the trace. -/
theorem trace_traceLast (n : ℕ) (f : Module.End k (⨂[k]^(n + 1) V)) :
    LinearMap.trace k (⨂[k]^n V) (traceLast k V n f) = LinearMap.trace k (⨂[k]^(n + 1) V) f := by
  rw [traceLast, LinearMap.comp_apply, LinearEquiv.coe_coe, trace_partialTraceRight,
    LinearMap.trace_conj']

end IteratedTrace

end YangBaxter
