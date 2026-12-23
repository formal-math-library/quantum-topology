/-
Modules of finite length and semisimple modules in the language of the category of modules.
-/
import Canon.Lemmas.TensorCat.SimpleBicone
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Finite length and semisimplicity of modules, read in the category of modules

For a ring `R`, Mathlib's `IsFiniteLength R M` and `IsSemisimpleModule R M` are read in the
category `ModuleCat R`, in Mathlib's terms alone:

* a module of finite length is reached from a zero object by finitely many extensions by
  simple objects (`TensorCat.moduleCat_induction_of_isFiniteLength`), and finite length
  passes along such an extension (`TensorCat.moduleCat_isFiniteLength_of_simple_cokernel`);
* the length of a module grows by one along such an extension
  (`TensorCat.moduleCat_length_of_simple_cokernel`);
* a module that is a biproduct of finitely many simple objects is semisimple and finitely
  generated (`TensorCat.moduleCat_isSemisimpleModule_of_bicone`), and conversely
  (`TensorCat.moduleCat_exists_bicone_simple`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Ring

variable {R : Type u} [Ring R]

/-- A zero object of the category of modules is a module of finite length. -/
theorem moduleCat_isFiniteLength_of_isZero {M : ModuleCat.{v} R} (h : IsZero M) :
    IsFiniteLength R M := by
  have := ModuleCat.subsingleton_of_isZero h
  exact IsFiniteLength.of_subsingleton

/-- If `i : X ⟶ Y` is a monomorphism of modules with a cokernel `p : Y ⟶ Z` onto a simple
module and `X` has finite length, then `Y` has finite length. -/
theorem moduleCat_isFiniteLength_of_simple_cokernel {X Y Z : ModuleCat.{v} R} (i : X ⟶ Y)
    (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : IsFiniteLength R X)
    (hZ : Simple Z) : IsFiniteLength R Y := by
  obtain ⟨hp⟩ := hp
  have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 hi
  let e : Z ≅ ModuleCat.of R (Y ⧸ LinearMap.range i.hom) :=
    IsColimit.coconePointUniqueUpToIso hp (ModuleCat.cokernelIsColimit i)
  have : IsSimpleModule R (Y ⧸ LinearMap.range i.hom) :=
    (simple_iff_isSimpleModule (R := R)).1 (Simple.of_iso e.symm)
  exact IsFiniteLength.of_simple_quotient (N := LinearMap.range i.hom)
    ((LinearEquiv.ofInjective i.hom hinj).isFiniteLength hX)

/-- If `i : X ⟶ Y` is a monomorphism of modules with a cokernel `p : Y ⟶ Z` onto a simple
module, then the length of `Y` is the length of `X` plus one. -/
theorem moduleCat_length_of_simple_cokernel {X Y Z : ModuleCat.{v} R} (i : X ⟶ Y) (p : Y ⟶ Z)
    (w : i ≫ p = 0) (hi : Mono i) (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w)))
    (hZ : Simple Z) : Module.length R Y = Module.length R X + 1 := by
  obtain ⟨hp⟩ := hp
  have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 hi
  let e : Z ≅ ModuleCat.of R (Y ⧸ LinearMap.range i.hom) :=
    IsColimit.coconePointUniqueUpToIso hp (ModuleCat.cokernelIsColimit i)
  have : IsSimpleModule R (Y ⧸ LinearMap.range i.hom) :=
    (simple_iff_isSimpleModule (R := R)).1 (Simple.of_iso e.symm)
  rw [Module.length_eq_add_of_exact i.hom (LinearMap.range i.hom).mkQ hinj
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range i.hom),
    Module.length_eq_one R (Y ⧸ LinearMap.range i.hom)]

/-- Induction along extensions by simple modules: a property of objects of the category of
modules that holds for zero objects, and passes from `X` to `Y` whenever `i : X ⟶ Y` is a
monomorphism with a cokernel `p : Y ⟶ Z` onto a simple object, holds for every module of
finite length. -/
theorem moduleCat_induction_of_isFiniteLength {P : ModuleCat.{v} R → Prop}
    (zero : ∀ X : ModuleCat.{v} R, IsZero X → P X)
    (step : ∀ {X Y Z : ModuleCat.{v} R} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    {M : Type v} [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    P (ModuleCat.of R M) := by
  induction h with
  | @of_subsingleton M _ _ _ => exact zero _ (ModuleCat.isZero_of_subsingleton _)
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hex : Function.Exact N.subtype N.mkQ := LinearMap.exact_subtype_mkQ N
    exact step (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; exact hex.apply_apply_eq_zero x)
      ((ModuleCat.mono_iff_injective _).2 N.injective_subtype)
      ⟨ModuleCat.isColimitCokernelCofork _ _ hex N.mkQ_surjective⟩ ih inferInstance

/-- A module that is isomorphic to the point of a biproduct bicone of finitely many simple
objects of the category of modules is a semisimple module, and is finitely generated. -/
theorem moduleCat_isSemisimpleModule_of_bicone {M : ModuleCat.{v} R} {n : ℕ}
    {S : Fin n → ModuleCat.{v} R} (b : Bicone S) (hS : ∀ i, Simple (S i)) (hb : b.IsBilimit)
    (f : M ≅ b.pt) : IsSemisimpleModule R M ∧ Module.Finite R M := by
  have hsimple : ∀ i, IsSimpleModule R (S i) := fun i =>
    (simple_iff_isSimpleModule' (S i)).1 (hS i)
  let e : M ≅ ModuleCat.of R (∀ i, S i) :=
    f ≪≫ hb.isLimit.conePointUniqueUpToIso (biproduct.isLimit S) ≪≫ ModuleCat.biproductIsoPi S
  have hfin : ∀ i, Module.Finite R (S i) := fun i => inferInstance
  exact ⟨IsSemisimpleModule.congr e.toLinearEquiv, Module.Finite.equiv e.toLinearEquiv.symm⟩

/-- A finitely generated semisimple module is isomorphic to the point of a biproduct bicone
of finitely many simple objects of the category of modules. -/
theorem moduleCat_exists_bicone_simple (M : Type v) [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [Module.Finite R M] :
    ∃ (n : ℕ) (S : Fin n → ModuleCat.{v} R) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (ModuleCat.of R M ≅ b.pt) := by
  classical
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R M
  let T : Fin n → ModuleCat.{v} R := fun i => ModuleCat.of R (S i)
  have e' : M ≃ₗ[R] (∀ i, T i) := e.trans (DFinsupp.linearEquivFunOnFintype)
  exact ⟨n, T, biproduct.bicone T, fun i => simple_iff_isSimpleModule.2 (hS i),
    ⟨biproduct.isBilimit T⟩, ⟨e'.toModuleIso ≪≫ (ModuleCat.biproductIsoPi T).symm⟩⟩

end Ring

end TensorCat
