/-
Module categories over the dual numbers: one that is not exact, and an action that is not a
module category.
-/
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.TensorCat.ModuleCategory

/-!
# A module category that is not exact, and an action that is not a module category

If the unit object of the acting category is projective, then in an exact module category
every object is projective, because acting by the unit object changes nothing up to
isomorphism (`TensorCat.IsExactModuleCategory.projective_of_projective_unit`).

Finitely generated modules over the dual numbers `k[ε]` contain the module `(ε)`, which is not
projective. This gives three statements about module categories.

* `TensorCat.isModuleCategory_vecAction`, `TensorCat.not_isExactModuleCategory_vecAction`:
  finite-dimensional vector spaces act on finitely generated modules over `k[ε]` by
  `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`. This is a module category that is not exact: the unit object `k` is
  projective, `(ε)` is not.
* `TensorCat.not_isModuleCategory_dualNumber`: finitely generated modules over `k[ε]` acting on
  themselves by the tensor product are not a module category, because the module product is
  not exact in the first variable: tensoring with `(ε)` does not preserve the monomorphism
  `(ε) ⟶ k[ε]`.
* `TensorCat.not_isExactModuleCategory_dualNumber`: a fortiori that action is not an exact
  module category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

section Abstract

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- In an exact module category over a category whose unit object is projective, every object
is projective: `m` is isomorphic to `𝟙_ C ⊙ₗ m`. -/
theorem IsExactModuleCategory.projective_of_projective_unit [h : IsExactModuleCategory k C M]
    (hu : Projective (𝟙_ C)) (m : M) : Projective m :=
  Projective.of_iso (λₗ[C] m) (h.projective_actionObj (𝟙_ C) m hu)

end Abstract

section DualNumber

variable (k : Type u) [Field k]

/-- The action of finite-dimensional vector spaces on finitely generated modules over the dual
numbers is bilinear on morphisms. -/
theorem actionLinear_vecAction :
    letI := vecAction k
    ActionLinear k (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) := by
  let _ := vecAction k
  exact
    { add_actionHomLeft := fun f g m => vecAction_add_actionHomLeft k f g m
      actionHomRight_add := fun V _ _ f g => vecAction_actionHomRight_add k V f g
      smul_actionHomLeft := fun r _ _ f m => vecAction_smul_actionHomLeft k r f m
      actionHomRight_smul := fun r V _ _ f => vecAction_actionHomRight_smul k r V f }

/-- Finitely generated modules over the dual numbers, with the action of finite-dimensional
vector spaces `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`, are a module category over the category of
finite-dimensional vector spaces. -/
theorem isModuleCategory_vecAction :
    letI := vecAction k
    IsModuleCategory k (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) := by
  let _ := vecAction k
  exact
    { toIsLocallyFinite := isLocallyFinite_dualNumber k
      toActionLinear := actionLinear_vecAction k
      preservesFiniteLimits_actionRight := fun m => vecAction_preservesFiniteLimits k m
      preservesFiniteColimits_actionRight := fun m => vecAction_preservesFiniteColimits k m }

/-- The module category of finitely generated modules over the dual numbers over the category
of finite-dimensional vector spaces is not exact: the unit object `k` is projective, but
acting by it on the module `(ε)` gives a module that is not projective. -/
theorem not_isExactModuleCategory_vecAction :
    letI := vecAction k
    ¬ IsExactModuleCategory k (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) := by
  let _ := vecAction k
  intro h
  exact not_projective_epsObj k (IsExactModuleCategory.projective_of_projective_unit k
    (FGModuleCat.{u} k) (fgModuleCat_projective (𝟙_ (FGModuleCat.{u} k))) (epsObj k))

/-- The category of finitely generated modules over the dual numbers, acting on itself by its
tensor product, is not a module category: the module product is not exact in the first
variable, since tensoring with `(ε)` does not preserve the monomorphism `(ε) ⟶ k[ε]`. -/
theorem not_isModuleCategory_dualNumber :
    ¬ IsModuleCategory k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)) := by
  intro h
  have := h.preservesFiniteLimits_actionRight (epsObj k)
  have := mono_epsIncl k
  exact not_mono_epsIncl_whiskerRight k
    (inferInstanceAs (Mono ((actionRight (FGModuleCat.{u} (DualNumber k)) (epsObj k)).map
      (epsIncl k))))

/-- The category of finitely generated modules over the dual numbers, acting on itself by its
tensor product, is not an exact module category: the unit object is projective, but acting by
it on the module `(ε)` gives a module that is not projective. -/
theorem not_isExactModuleCategory_dualNumber :
    ¬ IsExactModuleCategory k (FGModuleCat.{u} (DualNumber k))
      (FGModuleCat.{u} (DualNumber k)) := by
  intro h
  exact not_projective_epsObj k (IsExactModuleCategory.projective_of_projective_unit k _
    (projective_unit_fgModuleCat (DualNumber k)) (epsObj k))

end DualNumber

end TensorCat
