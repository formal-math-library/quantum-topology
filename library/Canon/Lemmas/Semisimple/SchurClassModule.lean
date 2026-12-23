import Canon.Lemmas.Semisimple.SchurClass
import Canon.Lemmas.Algebra.SimpleDecomposition
import Canon.Lemmas.Algebra.SimpleOfEnd
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Retract

/-!
# Schur classes of semisimple modules

Let `R` be an algebra over a field `K`. A *Schur module* (`Canon.IsSchurModule`) is a semisimple
and finitely generated `R`-module in which the endomorphisms of every simple submodule are the
scalars of `K`. The spaces of maps between two Schur modules are finite dimensional, of the same
dimension in both directions, and a class of Schur modules that is closed under binary direct
sums and direct summands is a Schur class of the category of `R`-modules
(`ModuleCat.isSchurClass_of_isSchurModule`), so that the dimensions of the spaces of morphisms
between its members obey the counting rules of `CategoryTheory.ObjectProperty.IsSchurClass`.

## Main definitions and statements

* `Canon.IsSchurModule`: semisimple, finitely generated, scalar endomorphisms on the simple
  submodules.
* `Canon.IsSchurModule.of_injective`, `Canon.IsSchurModule.pi`: submodules and finite products
  of Schur modules are Schur modules.
* `Canon.IsSchurModule.finite_linearMap`, `Canon.IsSchurModule.finrank_linearMap_comm`: maps
  between Schur modules.
* `ModuleCat.isSchurClass_of_isSchurModule`: the Schur class.
-/

open Module

namespace Canon

section Scalar

variable (K : Type*) [Field K] (R : Type*) [Ring R] [Algebra K R]

/-- The endomorphisms of the `R`-module `T` are the scalars of `K`. -/
def HasScalarEnd (T : Type*) [AddCommGroup T] [Module R T] : Prop :=
  ∀ f : T →ₗ[R] T, ∃ z : K, ∀ x, f x = algebraMap K R z • x

variable {K R}

/-- A module isomorphic to one with scalar endomorphisms has scalar endomorphisms. -/
theorem HasScalarEnd.congr {T T' : Type*} [AddCommGroup T] [Module R T] [AddCommGroup T']
    [Module R T'] (e : T ≃ₗ[R] T') (h : HasScalarEnd K R T) : HasScalarEnd K R T' := fun f => by
  obtain ⟨z, hz⟩ := h (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap)
  refine ⟨z, fun x => ?_⟩
  have h1 := hz (e.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  rw [← e.apply_symm_apply (f x), h1, map_smul, LinearEquiv.apply_symm_apply]

/-- Scalar endomorphisms, in terms of an action of `K` on the module. -/
theorem HasScalarEnd.exists_eq_smul_id {T : Type*} [AddCommGroup T] [Module R T] [Module K T]
    [IsScalarTower K R T] (h : HasScalarEnd K R T) (f : T →ₗ[R] T) :
    ∃ c : K, f = c • LinearMap.id := by
  obtain ⟨z, hz⟩ := h f
  exact ⟨z, LinearMap.ext fun x => by
    rw [hz, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]⟩

variable (K R)

/-- A module over an algebra `R` over a field `K` is a *Schur module* when it is semisimple and
finitely generated and the endomorphisms of each of its simple submodules are the scalars
of `K`. -/
def IsSchurModule (W : Type*) [AddCommGroup W] [Module R W] : Prop :=
  IsSemisimpleModule R W ∧ Module.Finite R W ∧
    ∀ S : Submodule R W, IsSimpleModule R S → HasScalarEnd K R S

end Scalar

namespace IsSchurModule

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]
variable {W : Type*} [AddCommGroup W] [Module R W]
variable {W' : Type*} [AddCommGroup W'] [Module R W']

/-- A module that embeds in a Schur module is a Schur module. -/
theorem of_injective (f : W' →ₗ[R] W) (hf : Function.Injective f) (h : IsSchurModule K R W) :
    IsSchurModule K R W' := by
  obtain ⟨hss, hfin, hsch⟩ := h
  have hss' : IsSemisimpleModule R W' := IsSemisimpleModule.of_injective f hf
  refine ⟨hss', ?_, fun S hS => ?_⟩
  · obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range f)
    have h1 : Function.Surjective
        ((LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
          (LinearMap.range f).projectionOnto C hC) := by
      intro x
      refine ⟨f x, ?_⟩
      rw [LinearMap.comp_apply]
      have h2 : (LinearMap.range f).projectionOnto C hC (f x) =
          LinearEquiv.ofInjective f hf x :=
        Submodule.projectionOnto_apply_left hC (LinearEquiv.ofInjective f hf x)
      rw [h2]
      exact (LinearEquiv.ofInjective f hf).symm_apply_apply x
    exact Module.Finite.of_surjective _ h1
  · have e : ↥S ≃ₗ[R] ↥(S.map f) := Submodule.equivMapOfInjective f hf S
    have hS' : IsSimpleModule R ↥(S.map f) := IsSimpleModule.congr e.symm
    exact (hsch (S.map f) hS').congr e.symm

/-- A module isomorphic to a Schur module is a Schur module. -/
theorem congr (e : W' ≃ₗ[R] W) (h : IsSchurModule K R W) : IsSchurModule K R W' :=
  h.of_injective e.toLinearMap e.injective

/-- A finite product of Schur modules is a Schur module. -/
theorem pi {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (h : ∀ i, IsSchurModule K R (V i)) : IsSchurModule K R (Π i, V i) := by
  have hss : ∀ i, IsSemisimpleModule R (V i) := fun i => (h i).1
  have hfin : ∀ i, Module.Finite R (V i) := fun i => (h i).2.1
  refine ⟨inferInstance, inferInstance, fun S hS => ?_⟩
  have hnt := IsSimpleModule.nontrivial R ↥S
  obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
  have hne : ∃ i, (x : Π i, V i) i ≠ 0 := by
    by_contra hall
    exact hx (Subtype.ext (funext fun i => not_not.1 fun hi => hall ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := hne
  let g : ↥S →ₗ[R] V i := LinearMap.proj i ∘ₗ S.subtype
  have hg : Function.Injective g := by
    rcases LinearMap.injective_or_eq_zero g with hg | hg
    · exact hg
    · exact absurd (LinearMap.congr_fun hg x) hi
  have e : ↥S ≃ₗ[R] ↥(LinearMap.range g) := LinearEquiv.ofInjective g hg
  have hS' : IsSimpleModule R ↥(LinearMap.range g) := IsSimpleModule.congr e.symm
  exact ((h i).2.2 _ hS').congr e.symm

end IsSchurModule

section Decomposition

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {W : Type*} [AddCommGroup W] [Module R W]
variable {W' : Type*} [AddCommGroup W'] [Module R W'] [Module K W'] [IsScalarTower K R W']

/-- If `W` is a finite direct sum of simple modules and `T` is a simple module whose
endomorphisms are scalars, the maps from `W` to `T` form a finite-dimensional space. -/
theorem finite_linearMap_of_simple_decomposition {n : ℕ} {S : Fin n → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] (e : W ≃ₗ[R] Π₀ i, S i)
    (hS : ∀ i, IsSimpleModule R (S i)) [IsSimpleModule R W']
    (hT : ∀ f : W' →ₗ[R] W', ∃ c : K, f = c • LinearMap.id) :
    Module.Finite K (W →ₗ[R] W') := by
  classical
  have e2 : (W →ₗ[R] W') ≃ₗ[K] (Π i, (S i →ₗ[R] W')) :=
    (LinearEquiv.congrLeft W' K e).trans (DFinsupp.lsum K).symm
  have hfin : ∀ i, Module.Finite K (S i →ₗ[R] W') := by
    intro i
    have := hS i
    by_cases h : Nonempty (S i ≃ₗ[R] W')
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_linearMap_to_simple_of_linearEquiv h.some hT]
        exact Nat.one_pos)
    · have : Subsingleton (S i →ₗ[R] W') :=
        ⟨fun f g => by
          rw [linearMap_eq_zero_of_not_nonempty_linearEquiv h f,
            linearMap_eq_zero_of_not_nonempty_linearEquiv h g]⟩
      infer_instance
  exact Module.Finite.equiv e2.symm

open Classical in
/-- The maps between two finite direct sums of simple modules, those of the target with scalar
endomorphisms, form a space of finite dimension the number of pairs of isomorphic summands. -/
theorem finrank_linearMap_of_simple_decompositions {n m : ℕ} {S : Fin n → Type*}
    {S' : Fin m → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    [∀ j, AddCommGroup (S' j)] [∀ j, Module R (S' j)] [∀ j, Module K (S' j)]
    [∀ j, IsScalarTower K R (S' j)] (e : W ≃ₗ[R] Π₀ i, S i) (e' : W' ≃ₗ[R] Π₀ j, S' j)
    (hS : ∀ i, IsSimpleModule R (S i)) (hS' : ∀ j, IsSimpleModule R (S' j))
    (hsch : ∀ j, ∀ f : S' j →ₗ[R] S' j, ∃ c : K, f = c • LinearMap.id) :
    Module.Finite K (W →ₗ[R] W') ∧
      finrank K (W →ₗ[R] W') = ∑ j, ∑ i, if Nonempty (S i ≃ₗ[R] S' j) then 1 else 0 := by
  have e1 : (W →ₗ[R] W') ≃ₗ[K] (Π j, (W →ₗ[R] S' j)) :=
    linearMapPiEquiv W (e'.trans DFinsupp.linearEquivFunOnFintype)
  have hfin : ∀ j, Module.Finite K (W →ₗ[R] S' j) := fun j =>
    have := hS' j
    finite_linearMap_of_simple_decomposition e hS (hsch j)
  refine ⟨Module.Finite.equiv e1.symm, ?_⟩
  rw [e1.finrank_eq, Module.finrank_pi_fintype K]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hS' j
  rw [finrank_linearMap_of_simple_decomposition e hS (hsch j), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]

end Decomposition

namespace IsSchurModule

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]
variable {W : Type*} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower K R W]
variable {W' : Type*} [AddCommGroup W'] [Module R W'] [Module K W'] [IsScalarTower K R W']

omit [Module K W] [IsScalarTower K R W] in
/-- The maps between two Schur modules form a finite-dimensional space. -/
theorem finite_linearMap (h : IsSchurModule K R W) (h' : IsSchurModule K R W') :
    Module.Finite K (W →ₗ[R] W') := by
  obtain ⟨hss, hfin, -⟩ := h
  obtain ⟨hss', hfin', hsch'⟩ := h'
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R W
  obtain ⟨m, S', e', hS'⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R W'
  exact (finrank_linearMap_of_simple_decompositions e e' hS hS'
    fun j => (hsch' (S' j) (hS' j)).exists_eq_smul_id).1

/-- The spaces of maps between two Schur modules have the same dimension in both directions. -/
theorem finrank_linearMap_comm (h : IsSchurModule K R W) (h' : IsSchurModule K R W') :
    finrank K (W →ₗ[R] W') = finrank K (W' →ₗ[R] W) := by
  classical
  obtain ⟨hss, hfin, hsch⟩ := h
  obtain ⟨hss', hfin', hsch'⟩ := h'
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R W
  obtain ⟨m, S', e', hS'⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R W'
  rw [(finrank_linearMap_of_simple_decompositions e e' hS hS'
      fun j => (hsch' (S' j) (hS' j)).exists_eq_smul_id).2,
    (finrank_linearMap_of_simple_decompositions e' e hS' hS
      fun i => (hsch (S i) (hS i)).exists_eq_smul_id).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact if_congr ⟨fun ⟨g⟩ => ⟨g.symm⟩, fun ⟨g⟩ => ⟨g.symm⟩⟩ rfl rfl

end IsSchurModule

end Canon

namespace ModuleCat

open CategoryTheory Limits ModuleCat.Algebra

universe v u

variable {K : Type*} [Field K] {R : Type u} [Ring R] [Algebra K R]

/-- **Schur classes of modules.** Let `R` be an algebra over a field `K`. A class of `R`-modules
that is closed under binary direct sums and direct summands and whose members are Schur modules
(semisimple, finitely generated, with scalar endomorphisms on the simple submodules) is a Schur
class of the category of `R`-modules. -/
theorem isSchurClass_of_isSchurModule (L : ObjectProperty (ModuleCat.{v} R))
    (hbiprod : ∀ {A B : ModuleCat.{v} R}, L A → L B → L (A ⊞ B))
    (hretract : ∀ {A B : ModuleCat.{v} R}, Retract A B → L B → L A)
    (hL : ∀ {A : ModuleCat.{v} R}, L A → Canon.IsSchurModule K R A) : L.IsSchurClass K where
  prop_of_iso e h := hretract (Retract.ofIso e.symm) h
  prop_biprod := hbiprod
  finite {A B} hA hB :=
    have := (hL hA).finite_linearMap (hL hB)
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := K) (M := A) (N := B)).symm
  finrank_comm {A B} hA hB := by
    rw [(ModuleCat.homLinearEquiv (S := K) (M := A) (N := B)).finrank_eq,
      (ModuleCat.homLinearEquiv (S := K) (M := B) (N := A)).finrank_eq]
    exact (hL hA).finrank_linearMap_comm (hL hB)
  exists_iso_biprod {T Z} hT hZ h1 hne := by
    have hssT := (hL hT).1
    have hssZ := (hL hZ).1
    have hsT : IsSimpleModule R T := by
      refine Canon.isSimpleModule_of_finrank_end_eq_one (K := K) ?_
      rw [← (ModuleCat.homLinearEquiv (S := K) (M := T) (N := T)).finrank_eq]
      exact h1
    obtain ⟨f, hf⟩ : ∃ f : T ⟶ Z, f ≠ 0 := by
      by_contra hall
      have : Subsingleton (T ⟶ Z) :=
        ⟨fun f g => by
          rw [not_not.1 fun hf => hall ⟨f, hf⟩, not_not.1 fun hg => hall ⟨g, hg⟩]⟩
      exact hne (Module.finrank_zero_of_subsingleton)
    have hinj : Function.Injective f.hom := by
      rcases LinearMap.injective_or_eq_zero f.hom with h | h
      · exact h
      · exact absurd (ModuleCat.hom_ext h) hf
    obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range f.hom)
    let e : (T × C) ≃ₗ[R] Z :=
      ((LinearEquiv.ofInjective f.hom hinj).prodCongr (LinearEquiv.refl R C)).trans
        (Submodule.prodEquivOfIsCompl _ _ hC)
    refine ⟨ModuleCat.of R C, ?_, ⟨e.symm.toModuleIso ≪≫
      (ModuleCat.biprodIsoProd T (ModuleCat.of R C)).symm⟩⟩
    refine hretract ⟨ModuleCat.ofHom C.subtype,
      ModuleCat.ofHom (C.projectionOnto _ hC.symm), ?_⟩ hZ
    ext x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC.symm x)

end ModuleCat
