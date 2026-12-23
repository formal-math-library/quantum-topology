/-
Coproducts of simple objects in the category of modules over a ring.
-/
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Direct sums of simple modules

In the category of modules over a ring, the objects that are coproducts of a family of simple
objects, finite or not, are the semisimple modules of Mathlib. The statements are about an
object `M` of `ModuleCat R` that is isomorphic to the point of a colimit cofan over a family of
simple objects indexed by a type of the universe of the morphisms, written out as
`∃ (ι : Type v) (S : ι → ModuleCat R) (c : Cofan S), (∀ i, Simple (S i)) ∧
Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt)`. They use Mathlib only.

* `TensorCat.moduleCat_exists_cofan_simple_iff`: such modules are the semisimple modules.
* `TensorCat.moduleCat_exists_cofan_simple_of_isSemisimpleRing`: over a semisimple ring, for
  instance over a field, every module is one.
* `TensorCat.isSemisimpleModule_finsupp_nat`, `TensorCat.not_isFiniteLength_finsupp_nat`: over
  a field the space of finitely supported sequences is semisimple and has infinite length.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

section Ring

variable {R : Type u} [Ring R]

open DirectSum in
/-- In the category of modules over a ring, a module that is isomorphic to a coproduct of a
family of simple modules is a semisimple module: the coproduct is the direct sum of the
family. -/
theorem moduleCat_isSemisimpleModule_of_cofan {ι : Type v} {S : ι → ModuleCat.{v} R}
    {c : Cofan S} (hc : IsColimit c) (hS : ∀ i, Simple (S i)) {M : ModuleCat.{v} R}
    (e : M ≅ c.pt) : IsSemisimpleModule R M := by
  classical
  have : ∀ i, IsSimpleModule R (S i) := fun i => (simple_iff_isSimpleModule' (S i)).1 (hS i)
  have e' : M ≅ ModuleCat.of R (⨁ i, S i) :=
    e ≪≫ hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit S)
  have h : IsSemisimpleModule R (⨁ i, S i) :=
    inferInstanceAs (IsSemisimpleModule R (Π₀ i, S i))
  exact IsSemisimpleModule.congr e'.toLinearEquiv

/-- In the category of modules over a ring, a semisimple module is a coproduct of a family of
simple modules: it is the direct sum of a set of simple submodules. -/
theorem moduleCat_exists_cofan_simple (M : ModuleCat.{v} R) [IsSemisimpleModule R M] :
    ∃ (ι : Type v) (S : ι → ModuleCat.{v} R) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt) := by
  classical
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
  exact ⟨s, fun m => ModuleCat.of R m.1, ModuleCat.coproductCocone _,
    fun m => simple_iff_isSimpleModule.2 (hs m), ⟨ModuleCat.coproductCoconeIsColimit _⟩,
    ⟨LinearEquiv.toModuleIso e⟩⟩

/-- In the category of modules over a ring, the coproducts of families of simple modules are
the semisimple modules, of finite length or not. -/
theorem moduleCat_exists_cofan_simple_iff (M : ModuleCat.{v} R) :
    (∃ (ι : Type v) (S : ι → ModuleCat.{v} R) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt)) ↔
      IsSemisimpleModule R M :=
  ⟨fun ⟨_, _, _, hS, ⟨hc⟩, ⟨e⟩⟩ => moduleCat_isSemisimpleModule_of_cofan hc hS e,
    fun _ => moduleCat_exists_cofan_simple M⟩

/-- Over a semisimple ring every module, finitely generated or not, is a coproduct of a family
of simple modules. -/
theorem moduleCat_exists_cofan_simple_of_isSemisimpleRing [IsSemisimpleRing R]
    (M : ModuleCat.{v} R) :
    ∃ (ι : Type v) (S : ι → ModuleCat.{v} R) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt) :=
  moduleCat_exists_cofan_simple M

end Ring

section Field

variable (k : Type u) [Field k]

/-- Over a field the space of finitely supported sequences is a semisimple module. -/
theorem isSemisimpleModule_finsupp_nat : IsSemisimpleModule k (ℕ →₀ k) :=
  inferInstance

/-- Over a field the space of finitely supported sequences is not a module of finite length:
it is not finitely generated. -/
theorem not_isFiniteLength_finsupp_nat : ¬ IsFiniteLength k (ℕ →₀ k) := by
  intro h
  have h1 : IsNoetherian k (ℕ →₀ k) := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).1
  have h2 : Module.Finite k (ℕ →₀ k) := inferInstance
  rcases Module.finite_finsupp_self_iff.1 h2 with h3 | h3
  · exact not_subsingleton k h3
  · exact not_finite ℕ

end Field

end TensorCat
