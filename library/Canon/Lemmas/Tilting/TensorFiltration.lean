/-
Filtrations of tensor products of modules over a bialgebra.
-/
import Canon.Lemmas.Tilting.Filtration
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Filtrations of tensor products

Let `A` be a bialgebra over a field `k`.  The tensor product over `k` of two `A`-modules is an
`A`-module through the coproduct, and tensoring with a fixed module is exact.  Hence a
filtration of `V` with subquotients `W i` gives a filtration of `V ⊗ X` with subquotients
`W i ⊗ X`, and likewise in the second factor.

* `Tilting.HasFiltration.of_exact`: the middle term of a short exact sequence whose outer terms
  have filtrations with subquotients in a family has such a filtration.
* `Tilting.tensorModule`: the module structure of a tensor product of modules over a bialgebra.
* `Tilting.HasFiltration.tensor`: if `V` and `X` have filtrations with subquotients in a family
  `W`, and every `W i ⊗ W j` has a filtration with subquotients in a family `W'`, then `V ⊗ X`
  has a filtration with subquotients in `W'`.
-/

namespace Tilting

open Hopf
open scoped TensorProduct

section Exact

variable {A : Type*} [Ring A] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)]
variable {V' V V'' : Type*} [AddCommGroup V'] [Module A V'] [AddCommGroup V] [Module A V]
  [AddCommGroup V''] [Module A V'']

/-- The middle term of a short exact sequence `0 → V' → V → V'' → 0` whose outer terms have
filtrations with subquotients in the family `W` has such a filtration. -/
theorem HasFiltration.of_exact (f : V' →ₗ[A] V) (g : V →ₗ[A] V'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (h' : HasFiltration A W V')
    (h'' : HasFiltration A W V'') : HasFiltration A W V := by
  refine HasFiltration.of_submodule_quotient (LinearMap.range f) ?_ ?_
  · exact h'.of_linearEquiv (LinearEquiv.ofInjective f hf)
  · have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.1 hfg
    exact h''.of_linearEquiv
      ((g.quotKerEquivOfSurjective hg).symm.trans (Submodule.quotEquivOfEq _ _ hker))

/-- Induction along a filtration: a property of submodules that holds for the zero submodule
and passes from `N` to `N'` whenever `N ≤ N'` and `N'` maps onto a member of the family with
kernel `N`, holds for the whole module. -/
theorem HasFiltration.submodule_induction {P : Submodule A V → Prop} (h : HasFiltration A W V)
    (h0 : P ⊥)
    (hstep : ∀ (N N' : Submodule A V) (hle : N ≤ N') (i : ι) (g : N' →ₗ[A] W i),
      Function.Surjective g → Function.Exact (Submodule.inclusion hle) g → P N → P N') :
    P ⊤ := by
  rw [hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule A V,
      Relation.ReflTransGen (IsFiltrationStep W) (⊥ : Submodule A V) N → P N from H ⊤ h
  intro N hN
  induction hN with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨hle, i, ⟨e⟩⟩ := hs
    refine hstep _ _ hle i (e.toLinearMap ∘ₗ (Submodule.mkQ _)) ?_ ?_ ih
    · exact e.surjective.comp (Submodule.mkQ_surjective _)
    · rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
        Submodule.ker_mkQ, Submodule.range_inclusion]
      rfl

end Exact

section Tensor

/-- The tensor product over `k` of two modules `V` and `X` over a bialgebra `A` over `k`, on
which `a` acts through its coproduct, as `∑ a₁ ⊗ a₂`. -/
def TensorModule (k A V X : Type*) [CommSemiring k] [Semiring A] [AddCommMonoid V] [Module k V]
    [Module A V] [AddCommMonoid X] [Module k X] [Module A X] : Type _ :=
  V ⊗[k] X

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Bialgebra k A]
  (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  (X : Type*) [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]

namespace TensorModule

noncomputable instance instAddCommGroup : AddCommGroup (TensorModule k A V X) := by
  delta TensorModule; infer_instance

noncomputable instance instModuleBase : Module k (TensorModule k A V X) := by
  delta TensorModule; infer_instance

noncomputable instance instModule : Module A (TensorModule k A V X) :=
  Module.compHom (V ⊗[k] X) (tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k X)).toRingHom

instance instIsScalarTower : IsScalarTower k A (TensorModule k A V X) :=
  ⟨fun c a (t : V ⊗[k] X) =>
    show tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k X) (c • a) t =
      c • tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k X) a t by
    rw [map_smul, LinearMap.smul_apply]⟩

/-- The tensor product of vector spaces, identified with the tensor product module. -/
noncomputable def mk : V ⊗[k] X ≃ₗ[k] TensorModule k A V X :=
  LinearEquiv.refl k (V ⊗[k] X)

variable {V X}

/-- In the tensor product module, `a` acts as the image of its coproduct. -/
theorem smul_mk (a : A) (t : V ⊗[k] X) :
    a • mk k A V X t = mk k A V X (tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k X) a t) :=
  rfl

end TensorModule

variable {V X} {V' : Type*} [AddCommGroup V'] [Module k V'] [Module A V'] [IsScalarTower k A V']

/-- A linear map of modules over the bialgebra, tensored on the right with the module `X`. -/
noncomputable def rTensorHom (f : V →ₗ[A] V') :
    TensorModule k A V X →ₗ[A] TensorModule k A V' X where
  toFun := TensorProduct.map (f.restrictScalars k) (LinearMap.id : X →ₗ[k] X)
  map_add' := map_add _
  map_smul' a t :=
    (IsRepHom.tensor (ρ := Algebra.lsmul k k V) (ρ' := Algebra.lsmul k k V')
      (f := f.restrictScalars k) (fun a => LinearMap.ext fun v => f.map_smul a v)
      (IsRepHom.id (Algebra.lsmul k k X))).apply a t

/-- A linear map of modules over the bialgebra, tensored on the left with the module `X`. -/
noncomputable def lTensorHom (f : V →ₗ[A] V') :
    TensorModule k A X V →ₗ[A] TensorModule k A X V' where
  toFun := TensorProduct.map (LinearMap.id : X →ₗ[k] X) (f.restrictScalars k)
  map_add' := map_add _
  map_smul' a t :=
    (IsRepHom.tensor (σ := Algebra.lsmul k k V) (σ' := Algebra.lsmul k k V')
      (h := f.restrictScalars k) (IsRepHom.id (Algebra.lsmul k k X))
      (fun a => LinearMap.ext fun v => f.map_smul a v)).apply a t

variable {V'' : Type*} [AddCommGroup V''] [Module k V''] [Module A V''] [IsScalarTower k A V'']
variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]

/-- Tensoring on the right with `X` is exact: if the outer terms of a short exact sequence
`0 → V' → V → V'' → 0`, tensored with `X`, have filtrations with subquotients in the family
`W`, so has `V ⊗ X`. -/
theorem HasFiltration.rTensor_of_exact (f : V' →ₗ[A] V) (g : V →ₗ[A] V'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h' : HasFiltration A W (TensorModule k A V' X))
    (h'' : HasFiltration A W (TensorModule k A V'' X)) :
    HasFiltration A W (TensorModule k A V X) :=
  HasFiltration.of_exact (rTensorHom k A (X := X) f) (rTensorHom k A (X := X) g)
    (Module.Flat.rTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
    (LinearMap.rTensor_surjective X (g := g.restrictScalars k) hg)
    (rTensor_exact X (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) h' h''

/-- Tensoring on the left with `X` is exact: if the outer terms of a short exact sequence
`0 → V' → V → V'' → 0`, tensored with `X`, have filtrations with subquotients in the family
`W`, so has `X ⊗ V`. -/
theorem HasFiltration.lTensor_of_exact (f : V' →ₗ[A] V) (g : V →ₗ[A] V'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h' : HasFiltration A W (TensorModule k A X V'))
    (h'' : HasFiltration A W (TensorModule k A X V'')) :
    HasFiltration A W (TensorModule k A X V) :=
  HasFiltration.of_exact (lTensorHom k A (X := X) f) (lTensorHom k A (X := X) g)
    (Module.Flat.lTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
    (LinearMap.lTensor_surjective X (g := g.restrictScalars k) hg)
    (lTensor_exact X (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) h' h''

end Tensor

section Induction

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Bialgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {X : Type*} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, Module A (W i)] [∀ i, IsScalarTower k A (W i)]
variable {ι' : Type*} {W' : ι' → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module A (W' i)]

omit [Bialgebra k A] [IsScalarTower k A V] [IsScalarTower k A X] in
/-- The tensor product of a zero module with any module is zero. -/
theorem TensorModule.subsingleton_left [Subsingleton V] :
    Subsingleton (TensorModule k A V X) := by
  have key : ∀ t : V ⊗[k] X, t = 0 := fun t =>
    TensorProduct.induction_on t rfl
      (fun v x => by rw [Subsingleton.elim v 0, TensorProduct.zero_tmul])
      (fun a b ha hb => by rw [ha, hb, add_zero])
  exact ⟨fun a b => (key a).trans (key b).symm⟩

omit [Bialgebra k A] [IsScalarTower k A V] [IsScalarTower k A X] in
/-- The tensor product of any module with a zero module is zero. -/
theorem TensorModule.subsingleton_right [Subsingleton X] :
    Subsingleton (TensorModule k A V X) := by
  have key : ∀ t : V ⊗[k] X, t = 0 := fun t =>
    TensorProduct.induction_on t rfl
      (fun v x => by rw [Subsingleton.elim x 0, TensorProduct.tmul_zero])
      (fun a b ha hb => by rw [ha, hb, add_zero])
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- If `V` has a filtration with subquotients `W i`, and every `W i ⊗ X` has a filtration with
subquotients in the family `W'`, then `V ⊗ X` has a filtration with subquotients in `W'`. -/
theorem HasFiltration.rTensor (hV : HasFiltration A W V)
    (h : ∀ i, HasFiltration A W' (TensorModule k A (W i) X)) :
    HasFiltration A W' (TensorModule k A V X) := by
  have h0 : HasFiltration A W' (TensorModule k A (⊥ : Submodule A V) X) :=
    haveI := TensorModule.subsingleton_left k A (V := (⊥ : Submodule A V)) (X := X)
    hasFiltration_of_subsingleton W'
  have H := hV.submodule_induction
    (P := fun N : Submodule A V => HasFiltration A W' (TensorModule k A N X)) h0
    (fun N N' hle i g hg hfg hN => HasFiltration.rTensor_of_exact k A (Submodule.inclusion hle) g
      (Submodule.inclusion_injective hle) hg hfg hN (h i))
  refine HasFiltration.rTensor_of_exact k A (⊤ : Submodule A V).subtype
    (0 : V →ₗ[A] (⊥ : Submodule A V)) (Submodule.injective_subtype _)
    (fun y => ⟨0, Subsingleton.elim _ _⟩) ?_ H h0
  rw [LinearMap.exact_iff, LinearMap.ker_zero, Submodule.range_subtype]

/-- If `X` has a filtration with subquotients `W i`, and every `V ⊗ W i` has a filtration with
subquotients in the family `W'`, then `V ⊗ X` has a filtration with subquotients in `W'`. -/
theorem HasFiltration.lTensor (hX : HasFiltration A W X)
    (h : ∀ i, HasFiltration A W' (TensorModule k A V (W i))) :
    HasFiltration A W' (TensorModule k A V X) := by
  have h0 : HasFiltration A W' (TensorModule k A V (⊥ : Submodule A X)) :=
    haveI := TensorModule.subsingleton_right k A (V := V) (X := (⊥ : Submodule A X))
    hasFiltration_of_subsingleton W'
  have H := hX.submodule_induction
    (P := fun N : Submodule A X => HasFiltration A W' (TensorModule k A V N)) h0
    (fun N N' hle i g hg hfg hN => HasFiltration.lTensor_of_exact k A (Submodule.inclusion hle) g
      (Submodule.inclusion_injective hle) hg hfg hN (h i))
  refine HasFiltration.lTensor_of_exact k A (⊤ : Submodule A X).subtype
    (0 : X →ₗ[A] (⊥ : Submodule A X)) (Submodule.injective_subtype _)
    (fun y => ⟨0, Subsingleton.elim _ _⟩) ?_ H h0
  rw [LinearMap.exact_iff, LinearMap.ker_zero, Submodule.range_subtype]

/-- If `V` and `X` have filtrations with subquotients in a family `W`, and every tensor product
`W i ⊗ W j` has a filtration with subquotients in a family `W'`, then `V ⊗ X` has a filtration
with subquotients in `W'`. -/
theorem HasFiltration.tensor (hV : HasFiltration A W V) (hX : HasFiltration A W X)
    (h : ∀ i j, HasFiltration A W' (TensorModule k A (W i) (W j))) :
    HasFiltration A W' (TensorModule k A V X) :=
  hV.rTensor k A fun i => hX.lTensor k A (h i)

end Induction

end Tilting
