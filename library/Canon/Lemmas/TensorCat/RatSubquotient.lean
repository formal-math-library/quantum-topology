import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.CharZero

/-!
# The group with two elements and the rational numbers

The group with two elements is a simple abelian group which is a subquotient of the additive
group of rational numbers (a quotient of the subgroup of integers), but neither a subgroup
nor a quotient of it. These facts, stated for the category of `ℤ`-modules, tell subquotients
from subobjects and from quotients.
-/

namespace TensorCat.RatSubquotient

open CategoryTheory

/-- The group with two elements is a simple object of the category of `ℤ`-modules. -/
theorem simple_zmod_two : Simple (ModuleCat.of ℤ (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : IsSimpleModule ℤ (ZMod 2) :=
    (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := ZMod 2)
      (ZMod.intCast_surjective)).2 inferInstance
  exact simple_of_isSimpleModule

/-- Every additive map from the group with two elements to the rational numbers is zero. -/
theorem zmod_two_to_rat_apply (f : ZMod 2 →ₗ[ℤ] ℚ) (x : ZMod 2) : f x = 0 := by
  have h : (2 : ℤ) • f x = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • x = 0 := by
      revert x; decide
    rw [this, map_zero]
  simpa using h

/-- Every additive map from the rational numbers to the group with two elements is zero. -/
theorem rat_to_zmod_two_apply (g : ℚ →ₗ[ℤ] ZMod 2) (x : ℚ) : g x = 0 := by
  have h : g x = (2 : ℤ) • g (x / 2) := by
    rw [← map_smul]
    congr 1
    simp
    ring
  rw [h]
  generalize g (x / 2) = y
  revert y; decide

/-- No morphism from the group with two elements to the rational numbers is a
monomorphism. -/
theorem not_mono_zmod_two_rat (f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℚ) : ¬ Mono f := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective f).1 h
  have h₁ : f.hom (1 : ZMod 2) = f.hom (0 : ZMod 2) := by
    rw [zmod_two_to_rat_apply, zmod_two_to_rat_apply]
  exact absurd (hinj h₁) (by decide)

/-- No morphism from the rational numbers to the group with two elements is an
epimorphism. -/
theorem not_epi_rat_zmod_two (g : ModuleCat.of ℤ ℚ ⟶ ModuleCat.of ℤ (ZMod 2)) : ¬ Epi g := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective g).1 h (1 : ZMod 2)
  have h₁ : g.hom x = 0 := rat_to_zmod_two_apply g.hom x
  have h₂ : (0 : ZMod 2) = 1 := by rw [← h₁]; exact hx
  exact absurd h₂ (by decide)

/-- The inclusion of the integers into the rational numbers, as a monomorphism of
`ℤ`-modules. -/
theorem mono_int_rat :
    Mono (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ) :=
  (ModuleCat.mono_iff_injective _).2 Int.cast_injective

/-- Every simple `ℤ`-module is a quotient of the integers. -/
theorem exists_epi_int_simple (S : ModuleCat.{0} ℤ) [Simple S] :
    ∃ q : ModuleCat.of ℤ ℤ ⟶ S, Epi q := by
  have : Nontrivial S := by
    have := (simple_iff_isSimpleModule' S).1 inferInstance
    exact IsSimpleModule.nontrivial ℤ S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  let q : ModuleCat.of ℤ ℤ ⟶ S := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ S x)
  have hq : q ≠ 0 := by
    intro h
    apply hx
    have := congrArg (fun f => f.hom (1 : ℤ)) h
    simpa [q] using this
  exact ⟨q, epi_of_nonzero_to_simple hq⟩

end TensorCat.RatSubquotient
