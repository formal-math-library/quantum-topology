/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Functionals with values in an algebra, acting on comodules

A linear map `φ : A → R` from a coalgebra over a field `k` to a commutative `k`-algebra acts
`R`-linearly on `R ⊗ M` for every finite-dimensional comodule `M`.  Composed with the functionals
on `R` it gives back the actions of functionals on `A`, and these separate.

## Main results

* `SatakeTheory.pointAct`: the action.
* `SatakeTheory.pointAct_mul`: convolution goes to composition.
* `SatakeTheory.pointAct_injective`: the action determines the map.
* `SatakeTheory.exists_pointAct_eq`: every natural family of `R`-linear endomorphisms is an action.

See more: Deligne–Milne, *Tannakian categories*, Proposition 2.8.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory WithConv FDComod

namespace SatakeTheory

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

section Separation

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (V) in
/-- Evaluation of the scalars of `R ⊗ V` by a functional. -/
def evalScalars (ψ : R →ₗ[k] k) : R ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ ψ.rTensor V

@[simp]
theorem evalScalars_tmul (ψ : R →ₗ[k] k) (r : R) (v : V) :
    evalScalars V ψ (r ⊗ₜ[k] v) = ψ r • v := by
  simp [evalScalars]

/-- A vector of `R ⊗ V` is determined by its evaluations. -/
theorem ext_evalScalars {x y : R ⊗[k] V} (h : ∀ ψ, evalScalars V ψ x = evalScalars V ψ y) :
    x = y := by
  classical
  let b := Module.Free.chooseBasis k V
  have key : ∀ (ψ : R →ₗ[k] k) (z : R ⊗[k] V) i,
      ψ (TensorProduct.equivFinsuppOfBasisRight b z i) = b.repr (evalScalars V ψ z) i :=
    fun ψ z i => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r v => simp [mul_comm]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
  rw [map_sub, key, key, h, sub_self]

/-- Evaluation commutes with maps of the vectors. -/
theorem evalScalars_baseChange (f : V →ₗ[k] W) (ψ : R →ₗ[k] k) (x : R ⊗[k] V) :
    evalScalars W ψ (f.baseChange R x) = f (evalScalars V ψ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Maps linear over `R` out of `R ⊗ V` are determined on `1 ⊗ V`. -/
theorem ext_one_tmul {Z : Type*} [AddCommMonoid Z] [Module R Z] {f g : R ⊗[k] V →ₗ[R] Z}
    (h : ∀ v, f (1 ⊗ₜ[k] v) = g (1 ⊗ₜ[k] v)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r v =>
    rw [show r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one], map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (V) in
/-- The value of a functional on the vectors, extended to `R`. -/
def evalVectors (ξ : V →ₗ[k] k) : R ⊗[k] V →ₗ[R] R :=
  (Algebra.linearMap k R ∘ₗ ξ).liftBaseChange R

@[simp]
theorem evalVectors_tmul (ξ : V →ₗ[k] k) (r : R) (v : V) :
    evalVectors V ξ (r ⊗ₜ[k] v) = r * algebraMap k R (ξ v) :=
  rfl

/-- The two evaluations commute. -/
theorem apply_evalVectors (ξ : V →ₗ[k] k) (ψ : R →ₗ[k] k) (x : R ⊗[k] V) :
    ψ (evalVectors V ξ x) = ξ (evalScalars V ψ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    rw [evalVectors_tmul, mul_comm, ← Algebra.smul_def, map_smul, evalScalars_tmul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end Separation

variable {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The action of a map `φ : A → R` on `R ⊗ M`: `1 ⊗ v ↦ ∑ φ v₁ ⊗ v₀`. -/
def pointAct (φ : A →ₗ[k] R) (M : FDComod k A) : R ⊗[k] M →ₗ[R] R ⊗[k] M :=
  ((TensorProduct.comm k M R).toLinearMap ∘ₗ φ.lTensor M ∘ₗ M.coact).liftBaseChange R

/-- The action on `1 ⊗ v`. -/
theorem pointAct_one_tmul (φ : A →ₗ[k] R) (M : FDComod k A) (v : M) :
    pointAct φ M (1 ⊗ₜ[k] v) = TensorProduct.comm k M R (φ.lTensor M (M.coact v)) :=
  LinearMap.liftBaseChange_one_tmul _ _ _

/-- Evaluated by a functional the action is that of the composite functional. -/
theorem evalScalars_pointAct (φ : A →ₗ[k] R) (M : FDComod k A) (ψ : R →ₗ[k] k) (v : M) :
    evalScalars M ψ (pointAct φ M (1 ⊗ₜ[k] v)) = act (ψ ∘ₗ φ) M v := by
  rw [pointAct_one_tmul, act_apply]
  generalize M.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action commutes with maps of comodules. -/
theorem pointAct_natural (φ : A →ₗ[k] R) {M N : FDComod k A} (f : M ⟶ N) :
    (Hom.toLinearMap f).baseChange R ∘ₗ pointAct φ M =
      pointAct φ N ∘ₗ (Hom.toLinearMap f).baseChange R :=
  ext_one_tmul fun v => ext_evalScalars fun ψ => by
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, evalScalars_baseChange,
      evalScalars_pointAct]
    exact LinearMap.congr_fun (act_comm (ψ ∘ₗ φ) f) v

/-- The action determines the map. -/
theorem pointAct_injective {φ φ' : A →ₗ[k] R}
    (h : ∀ M : FDComod k A, pointAct φ M = pointAct φ' M) : φ = φ' := by
  refine LinearMap.ext fun a => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (act_injective fun M => LinearMap.ext fun v => by
    rw [← evalScalars_pointAct, ← evalScalars_pointAct, h] : ψ ∘ₗ φ = ψ ∘ₗ φ') a

/-- Convolution goes to composition. -/
theorem pointAct_mul (φ φ' : WithConv (A →ₗ[k] R)) (M : FDComod k A) :
    pointAct (φ * φ').ofConv M = pointAct φ.ofConv M ∘ₗ pointAct φ'.ofConv M := by
  refine ext_one_tmul fun v => ?_
  have h1 : ∀ t : M ⊗[k] A,
      pointAct φ.ofConv M (TensorProduct.comm k M R (φ'.ofConv.lTensor M t)) =
        TensorProduct.comm k M R ((LinearMap.mul' k R ∘ₗ
          TensorProduct.map φ.ofConv φ'.ofConv).lTensor M
            (TensorProduct.assoc k M A A (M.coact.rTensor A t))) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
        show φ'.ofConv b ⊗ₜ[k] m = φ'.ofConv b • ((1 : R) ⊗ₜ[k] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, pointAct_one_tmul]
      generalize M.coact m = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p a => simp [TensorProduct.smul_tmul', mul_comm]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, smul_add, hx, hy]
  rw [LinearMap.comp_apply, pointAct_one_tmul φ'.ofConv, h1, coassoc_apply, pointAct_one_tmul,
    ← LinearMap.lTensor_comp_apply]
  rfl

/-- Every natural family of `R`-linear endomorphisms is the action of a linear map. -/
theorem exists_pointAct_eq (η : ∀ M : FDComod k A, R ⊗[k] M →ₗ[R] R ⊗[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      (Hom.toLinearMap f).baseChange R ∘ₗ η M = η N ∘ₗ (Hom.toLinearMap f).baseChange R) :
    ∃ φ : A →ₗ[k] R, ∀ M, η M = pointAct φ M := by
  classical
  -- evaluated by a functional the family is the action of a functional
  have hψ : ∀ ψ : R →ₗ[k] k, ∃ χ : A →ₗ[k] k, ∀ (M : FDComod k A) (v : M),
      evalScalars M ψ (η M (1 ⊗ₜ[k] v)) = act χ M v := fun ψ => by
    obtain ⟨χ, hχ⟩ := exists_act_eq
      (fun M => evalScalars M ψ ∘ₗ (η M).restrictScalars k ∘ₗ TensorProduct.mk k R M 1)
      fun {M N} f => LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.restrictScalars_apply]
        rw [← evalScalars_baseChange, ← LinearMap.comp_apply ((Hom.toLinearMap f).baseChange R),
          hη f, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    exact ⟨χ, fun M v => LinearMap.congr_fun (hχ M) v⟩
  choose χ hχ using hψ
  -- the value at `a` is read on the comodule generated by `a`
  let S : A → FDComod k A := fun a =>
    regularSub (orbitSpan a) (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw)
  let ε : ∀ a, S a →ₗ[k] k := fun a => Coalgebra.counit ∘ₗ
    regularSubIncl (orbitSpan a) (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw)
  have hex : ∀ a, ∃ x : S a,
      regularSubIncl (orbitSpan a) (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw) x = a :=
    fun a => exists_regularSubIncl_eq _ _ (self_mem_orbitSpan a)
  choose x hx using hex
  let val : A → R := fun a => evalVectors (S a) (ε a) (η (S a) (1 ⊗ₜ[k] x a))
  have hval : ∀ a ψ, ψ (val a) = χ ψ a := fun a ψ => by
    rw [apply_evalVectors, hχ, apply_act, coeffMap_counit_comp, hx]
  have hsep : ∀ r s : R, (∀ ψ : R →ₗ[k] k, ψ r = ψ s) → r = s := fun r s h =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => by
      rw [map_sub, h, sub_self])
  let φ : A →ₗ[k] R :=
    { toFun := val
      map_add' := fun a b => hsep _ _ fun ψ => by simp only [map_add, hval]
      map_smul' := fun c a => hsep _ _ fun ψ => by
        simp only [map_smul, hval, RingHom.id_apply] }
  refine ⟨φ, fun M => ext_one_tmul fun v => ext_evalScalars fun ψ => ?_⟩
  rw [hχ, evalScalars_pointAct, show ψ ∘ₗ φ = χ ψ from LinearMap.ext fun a => hval a ψ]

end SatakeTheory

end
