/-
Ostrik's theorem: an indecomposable semisimple module category is the category of right modules
of a separable algebra.
-/
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.TensorCat.CentralAlgebra.AveragingDatum
import Canon.Lemmas.TensorCat.CentralAlgebra.NaturalSection
import Canon.Lemmas.TensorCat.Dual.CanonicalSeparable
import Canon.Lemmas.TensorCat.IndecomposableGenerator

/-!
# Semisimple module categories are categories of modules over separable algebras

Let `C` be a fusion category over an algebraically closed field `k` of characteristic `0` and
`M` a semisimple module category over `C`, indecomposable as a module category.

* `TensorCat.Ostrik.isSeparableAlgebra_endMon_of_charZero`: the internal endomorphisms of a
  generator of a semisimple module category form a separable algebra. The evaluations have
  natural sections by semisimplicity, and averaging makes them compatible with the action.
* `TensorCat.Ostrik.exists_isSeparableAlgebra_rightMod_equivalence`: `M` is equivalent, as a
  linear module category, to the right modules of a separable algebra of `C`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M]

omit [MonoidalLinear k C] in
include k in
/-- The internal endomorphisms of a generator of a semisimple module category over a fusion
category in characteristic `0` form a separable algebra. -/
theorem isSeparableAlgebra_endMon_of_charZero {m : M} (ih : ∀ n : M, InternalHom C m n)
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    IsSeparableAlgebra (endMon ih).X := by
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  obtain ⟨D, hD⟩ := exists_averagingDatum_of_charZero k C
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hgen
  exact isSeparableAlgebra_endMon_of_natural_section k ih (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    D hD q hqn hq

/-- **Ostrik's theorem**: an indecomposable semisimple module category over a fusion category in
characteristic `0` is equivalent, as a linear module category, to the category of right modules
of a separable algebra. -/
theorem exists_isSeparableAlgebra_rightMod_equivalence
    (hind : IsIndecomposableModuleCategory C M) :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧
      ∃ (F : M ⥤ TensorCat.RightMod A.X) (_ : F.LeftLinear C) (_ : F.Additive),
        F.Linear k ∧ F.IsEquivalence := by
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory k hind
  have hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n := fun n => by
    obtain ⟨X, ⟨r⟩⟩ := isGeneratedBy_of_isIndecomposableModuleCategory k hind m n
    exact ⟨X, r.i, r.r, r.retract⟩
  have ih : ∀ n : M, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  have hiso : ∀ (X : C) (n : M), IsIso (tau ih X n) := fun X n => isIso_tau ih X (Xᘁ) n
  have hsep := isSeparableAlgebra_endMon_of_charZero k ih hgen
  have : IsIdempotentComplete M := by
    let _ := IsLocallyFinite.toAbelian k M
    infer_instance
  have hadd := toRightModule_additive k ih
  exact ⟨endMon ih, hsep, toRightModule ih, toRightModuleLeftLinear ih hiso, hadd,
    toRightModule_linear k ih,
    toRightModule_isEquivalence ih (fun X => hiso X m) hgen hsep⟩

end TensorCat.Ostrik
