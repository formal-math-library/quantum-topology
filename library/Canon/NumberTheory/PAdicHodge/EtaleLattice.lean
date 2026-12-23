import Canon.NumberTheory.LocalField.RamificationFiltration.Upper
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.FieldTheory.Normal.Closure


universe w w' u v

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

def modPowSystem : ℕᵒᵖ ⥤ ModuleCat.{w} ℤ_[p] where
  obj n := ModuleCat.of ℤ_[p] (ULift.{w} (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n.unop}))
  map f := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (p : ℤ_[p]) (leOfHom f.unop))) ∘ₗ ULift.moduleEquiv.toLinearMap)
  map_id n := ModuleCat.hom_ext (LinearMap.ext fun ⟨x⟩ => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg ULift.up (Submodule.factor_mk le_rfl y))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun ⟨x⟩ => congrArg ULift.up
    (Submodule.factor_comp_apply
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : ℤ_[p]) (leOfHom f.unop)))
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : ℤ_[p]) (leOfHom g.unop)))
      x).symm)

end PadicInt

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (p : ℕ) [Fact p.Prime]
  [HasSheafify J (ModuleCat.{w} ℤ_[p])] [HasExt.{w'} (Sheaf J (ModuleCat.{w} ℤ_[p]))]

def padicCohomology (i : ℕ) : Submodule ℤ_[p] (∀ n : ℕ,
    Ext ((constantSheaf J (ModuleCat.{w} ℤ_[p])).obj (ModuleCat.of ℤ_[p] (ULift.{w} ℤ_[p])))
      ((constantSheaf J _).obj ((PadicInt.modPowSystem.{w} p).obj (op n))) i) :=
  ⨅ n : ℕ, LinearMap.eqLocus
    (Ext.postcompOfLinear (Ext.mk₀ ((constantSheaf J _).map
        ((PadicInt.modPowSystem p).map (homOfLE (Nat.le_add_right n 1)).op))) ℤ_[p] _
        (add_zero i) ∘ₗ
      LinearMap.proj (n + 1))
    (LinearMap.proj n)

abbrev padicCohomologyModTorsion (i : ℕ) : Type w' :=
  padicCohomology J p i ⧸ Submodule.torsion ℤ_[p] (padicCohomology J p i)

end CategoryTheory.Sheaf

namespace IntermediateField

variable (A : Type*) {K L : Type*} [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- The extension `E/K` is arithmetically profinite: for every real `v` the upper ramification group
`Gal(M/K)^v` and the group `Gal(M/E)` generate an open subgroup of `Gal(M/K)`, with `M` the Galois
closure of `E/K` in `L`; equivalently, `G_K^v G_E` is open in `G_K`. Finite extensions count. For
`E/K` Galois the condition is that the groups `Gal(E/K)^v` are open. Brinon and Conrad ask for the
groups `Gal(M/K)^v` to be open in all cases; this is more, since `M` may contain an infinite
unramified extension of `K` when `E` contains none. `L` has to contain the conjugates of `E`, so that
`M` is a Galois closure (`IsNormalClosure`). `A` is the ring of integers of the local field `K`; this
is not required.
See more: Wintenberger, Ann. Sci. École Norm. Sup. 16 (1983), 1.2.1.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 209, prose. -/
def IsArithmeticallyProfinite (E : IntermediateField K L)
    [IsNormalClosure K E (normalClosure K E L)] : Prop :=
  ∀ v : ℝ, IsOpen ((InfiniteGalois.upperRamificationGroup A K (normalClosure K E L) v ⊔
    (restrict E.le_normalClosure).fixingSubgroup : Subgroup Gal(normalClosure K E L/K)) :
      Set Gal(normalClosure K E L/K))

end IntermediateField
