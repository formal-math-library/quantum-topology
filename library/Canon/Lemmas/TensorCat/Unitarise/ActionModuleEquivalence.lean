/-
Module equivalences between C*-module categories are isomorphic to unitary module equivalences.
-/
import Canon.Lemmas.TensorCat.Unitarise.ActionEquivalence
import Canon.TensorCat.CStarModule

/-!
# Module equivalences of C*-module categories

The form for `TensorCat.IsCStarModuleCategory` of the unitarisation of module functors: a
`ℂ`-linear module equivalence is isomorphic, by a module natural isomorphism, to a module
equivalence that commutes with the daggers and has unitary lineators.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [IsCStarModuleCategory C N]

/-- **A linear module equivalence of C*-module categories is isomorphic, as a module functor, to
a unitary module equivalence.** -/
theorem exists_iso_unitary_leftLinear_of_isEquivalence (F : M ⥤ N) [F.LeftLinear C] [F.Additive]
    [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
      IsDaggerFunctor G ∧
      (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
      ∀ (c : C) (m : M), μₗ F c m ≫ i.hom.app (c ⊙ₗ m) = c ⊴ₗ i.hom.app m ≫ μₗ G c m := by
  have : IsCStarCat M :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : IsCStarCat N :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  obtain ⟨G, hGl, i, hadd, hlin, hdag, hμ, hnat⟩ := exists_iso_unitary_leftLinear (C := C) F
  exact ⟨G, hGl, i, Functor.isEquivalence_of_iso i, hadd, hlin, hdag, hμ, hnat⟩

end TensorCat
