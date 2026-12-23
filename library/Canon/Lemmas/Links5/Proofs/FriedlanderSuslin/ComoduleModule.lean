import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor
import Canon.Published5.UniversalClass
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Comodules as modules over the dual algebra

A right comodule `M` over a coalgebra `O` over a field is a left module over the dual algebra:
a functional `φ` takes `m` to `(1 ⊗ φ) (coact m)`.  The maps of comodules are the maps of modules,
and a module comes from a comodule when it is rational.

## Main definitions

* `Published5.FriedlanderSuslin.toModule`: comodules as modules over the dual algebra.
* `Published5.FriedlanderSuslin.IsRational`: rational modules.

## Main statements

* `Published5.FriedlanderSuslin.IsRational.exists_comod`: a rational module comes from a comodule.
* `Published5.FriedlanderSuslin.mapExactFunctor_restrictRep`: restriction of classes in two steps.
-/

universe u

noncomputable section

open TensorProduct CategoryTheory Abelian Limits
open scoped ModuleCat

namespace Published5.FriedlanderSuslin

variable {k O : Type u} [Field k] [AddCommMonoid O] [Module k O]

section Contract

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The value of a functional in the second factor. -/
def contract (φ : Hopf.Dual k O) (M : Type*) [AddCommGroup M] [Module k M] : M ⊗[k] O →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k O φ).lTensor M

/-- The value at a pure tensor. -/
@[simp]
theorem contract_tmul (φ : Hopf.Dual k O) (m : M) (a : O) : contract φ M (m ⊗ₜ a) = φ a • m := by
  simp only [contract, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

/-- Functionals in the second factor commute with maps of the first. -/
theorem contract_rTensor (φ : Hopf.Dual k O) (f : M →ₗ[k] N) (t : M ⊗[k] O) :
    contract φ N (f.rTensor O t) = f (contract φ M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The functionals separate tensors.** -/
theorem eq_of_contract {t t' : M ⊗[k] O} (h : ∀ φ, contract φ M t = contract φ M t') : t = t' := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := O)
  let b := Module.Free.chooseBasis k O
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  have key : ∀ t : M ⊗[k] O, TensorProduct.equivFinsuppOfBasisRight b t i =
      contract ((Hopf.Dual.linearEquiv k O).symm (b.coord i)) M t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      rw [contract_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul]
      rfl
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add]
  rw [key, key, h]

/-- The value of two functionals in the last two factors. -/
def contract₂ (φ ψ : Hopf.Dual k O) (M : Type*) [AddCommGroup M] [Module k M] :
    M ⊗[k] (O ⊗[k] O) →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ (Hopf.Dual.dualDistrib k O (φ ⊗ₜ ψ)).lTensor M

/-- Two functionals, one after the other. -/
theorem contract_contract (φ ψ : Hopf.Dual k O) (z : (M ⊗[k] O) ⊗[k] O) :
    contract φ M (contract ψ (M ⊗[k] O) z) = contract₂ φ ψ M (TensorProduct.assoc k M O O z) := by
  refine LinearMap.congr_fun (f := contract φ M ∘ₗ contract ψ (M ⊗[k] O))
    (g := contract₂ φ ψ M ∘ₗ (TensorProduct.assoc k M O O).toLinearMap)
    (TensorProduct.ext_threefold fun m a b => ?_) z
  simp only [LinearMap.comp_apply, contract_tmul, map_smul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, contract₂, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_smul]
  exact congrArg (· • m) (mul_comm _ _)

/-- The product of functionals is convolution. -/
theorem contract_mul [Coalgebra k O] (φ ψ : Hopf.Dual k O) (t : M ⊗[k] O) :
    contract (φ * ψ) M t = contract₂ φ ψ M ((Coalgebra.comul (R := k) (A := O)).lTensor M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    rw [contract_tmul, Hopf.Dual.mul_apply_eq_dualDistrib]
    simp [contract₂]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The unit functional is the counit. -/
theorem contract_one [Coalgebra k O] (t : M ⊗[k] O) : contract (1 : Hopf.Dual k O) M t =
    TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := O)).lTensor M t) :=
  rfl

/-- The value at a multiple of a functional. -/
theorem contract_smul (c : k) (φ : Hopf.Dual k O) (t : M ⊗[k] O) :
    contract (c • φ) M t = c • contract φ M t := by
  simp only [contract, map_smul, LinearMap.lTensor_smul, LinearMap.comp_apply, LinearMap.smul_apply]

end Contract

section Functor

variable [Coalgebra k O]

variable (k O) in
/-- Comodules as modules over the dual algebra. -/
abbrev toModule : Comod.{u, u, u} k O ⥤ ModuleCat.{u} (Hopf.Dual k O) :=
  restrictRep (AlgHom.id k (Hopf.Dual k O))

/-- The scalars of a comodule are those of the module. -/
theorem toModule_field_smul (M : Comod.{u, u, u} k O) (c : k) (m : M.carrier) :
    (c • (show (toModule k O).obj M from m) : (toModule k O).obj M) = (c • m : M.carrier) := by
  show contract (algebraMap k (Hopf.Dual k O) c) M.carrier (M.coact m) = c • m
  rw [Algebra.algebraMap_eq_smul_one, contract_smul, contract_one, M.counit_apply,
    TensorProduct.rid_tmul, one_smul]

instance : (toModule k O).Faithful where
  map_injective h := Comod.hom_ext (LinearMap.ext fun m => ConcreteCategory.congr_hom h m)

/-- A map of modules between comodules is a map of comodules. -/
instance : (toModule k O).Full where
  map_surjective {M N} g := by
    let g₀ : M.carrier →ₗ[k] N.carrier :=
      { toFun := fun m => g m
        map_add' := map_add g.hom
        map_smul' := fun c m => (congrArg g (toModule_field_smul M c m)).symm.trans
          ((map_smul (g.hom.restrictScalars k) c _).trans (toModule_field_smul N c (g m))) }
    refine ⟨Comod.ofHom g₀ (LinearMap.ext fun m => eq_of_contract fun φ => ?_), rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, contract_rTensor]
    exact (map_smul g.hom φ (show (toModule k O).obj M from m)).symm

end Functor

section Restriction

/-- Equal exact functors have the same maps of classes. -/
theorem heq_mapExactFunctor {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasExt C] [HasExt D] {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (h : F = G) {X Y : C} {n : ℕ} (e : Ext X Y n) :
    HEq (e.mapExactFunctor F) (e.mapExactFunctor G) := by
  subst h
  rfl

variable [Coalgebra k O] {H H' : Type u} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']

/-- **Restriction of a class in two steps.** -/
theorem mapExactFunctor_restrictRep (ψ : H →ₐ[k] Hopf.Dual k O) (χ : H' →ₐ[k] H)
    {M N : Comod.{u, u, u} k O} {d : ℕ} (e : Ext M N d) :
    e.mapExactFunctor (restrictRep (ψ.comp χ)) =
      (e.mapExactFunctor (restrictRep ψ)).mapExactFunctor
        (ModuleCat.restrictScalars.{u} χ.toRingHom) := by
  have : PreservesFiniteLimits (restrictRep ψ ⋙ ModuleCat.restrictScalars.{u} χ.toRingHom) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (restrictRep ψ ⋙ ModuleCat.restrictScalars.{u} χ.toRingHom) :=
    comp_preservesFiniteColimits _ _
  have h : restrictRep (ψ.comp χ) =
      restrictRep ψ ⋙ ModuleCat.restrictScalars.{u} χ.toRingHom := rfl
  rw [← StatementNotions.EtaleCohomology.mapExactFunctor_functor_comp]
  exact eq_of_heq (heq_mapExactFunctor h e)

end Restriction

section Rational

variable [Coalgebra k O]

/-- A module over the functionals is rational when the values of the functionals at an element are
those of a tensor. -/
def IsRational (N : ModuleCat.{u} (Hopf.Dual k O)) : Prop :=
  ∀ n : N, ∃ t : N ⊗[k] O, ∀ φ : Hopf.Dual k O, φ • n = contract φ N t

omit [Coalgebra k O] in
/-- A tensor whose values lie in the image of a map comes from the source. -/
theorem exists_rTensor_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) {t : N ⊗[k] O} (ht : ∀ φ, contract φ N t ∈ LinearMap.range f) :
    ∃ s : M ⊗[k] O, f.rTensor O s = t := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := O)
  refine (rTensor_exact O (f := f) (g := (LinearMap.range f).mkQ)
    (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _) t).1
      (eq_of_contract fun φ => ?_)
  rw [contract_rTensor, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 (ht φ)

/-- A submodule of a module consists of rational elements when they are rational there. -/
theorem isRational_of_injective {N : ModuleCat.{u} (Hopf.Dual k O)} {N' : Type*} [AddCommGroup N']
    [Module k N'] [Module (Hopf.Dual k O) N'] [IsScalarTower k (Hopf.Dual k O) N']
    (f : N →ₗ[Hopf.Dual k O] N') (hf : Function.Injective f)
    (h : ∀ n : N, ∃ t : N' ⊗[k] O, ∀ φ : Hopf.Dual k O, φ • f n = contract φ N' t) :
    IsRational N := fun n => by
  obtain ⟨t, ht⟩ := h n
  obtain ⟨s, rfl⟩ := exists_rTensor_eq (f.restrictScalars k) fun φ =>
    ⟨φ • n, (map_smul f φ n).trans (ht φ)⟩
  exact ⟨s, fun φ => hf ((map_smul f φ n).trans ((ht φ).trans (contract_rTensor φ _ s)))⟩

omit [Coalgebra k O] in
/-- Pairs of functionals separate tensors. -/
theorem eq_of_contract₂ {M : Type*} [AddCommGroup M] [Module k M] {t t' : M ⊗[k] (O ⊗[k] O)}
    (h : ∀ φ ψ, contract₂ φ ψ M t = contract₂ φ ψ M t') : t = t' := by
  refine (TensorProduct.assoc k M O O).symm.injective
    (eq_of_contract fun ψ => eq_of_contract fun φ => ?_)
  rw [contract_contract, contract_contract, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, h]

/-- **A rational module comes from a comodule.** -/
theorem IsRational.exists_comod {N : ModuleCat.{u} (Hopf.Dual k O)} (h : IsRational N) :
    ∃ M : Comod.{u, u, u} k O, Nonempty ((toModule k O).obj M ≅ N) := by
  choose c hc using h
  let coact : N →ₗ[k] N ⊗[k] O :=
    { toFun := c
      map_add' := fun m n => eq_of_contract fun φ => by
        rw [map_add, ← hc, ← hc, ← hc, smul_add]
      map_smul' := fun a n => eq_of_contract fun φ => by
        rw [RingHom.id_apply, map_smul, ← hc, ← hc, smul_comm] }
  have hcoact : ∀ (φ : Hopf.Dual k O) n, contract φ N (coact n) = φ • n := fun φ n => (hc n φ).symm
  let M : Comod.{u, u, u} k O :=
    { carrier := N
      coact := coact
      coassoc := LinearMap.ext fun n => eq_of_contract₂ fun φ ψ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          ← contract_contract, contract_rTensor, hcoact, hcoact, ← contract_mul, hcoact, mul_smul]
      counit := LinearMap.ext fun n => (TensorProduct.rid k N).injective (by
        rw [LinearMap.comp_apply, ← contract_one, hcoact, one_smul, LinearMap.flip_apply,
          TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul]) }
  let e : (toModule k O).obj M ≃ₗ[Hopf.Dual k O] N :=
    { toFun := fun n => n
      map_add' := fun _ _ => rfl
      map_smul' := fun φ n => hcoact φ n
      invFun := fun n => n
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨M, ⟨e.toModuleIso⟩⟩

end Rational

end Published5.FriedlanderSuslin
