/-
The ribbon category of local modules: the two presentations agree.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.Equivalence
import Canon.Lemmas.Links5.Proofs.LocalModules.Twist
import Canon.Lemmas.Ostrik.RigidAlgebra.Separable
import Canon.Published5.LocalModules.RibbonCategory

/-!
# The ribbon category of local modules

The published ribbon category `Published5.LocalModules.ribbonCategory` of local modules over a
rigid algebra and the ribbon category `Canon.LocalModules.ribbonCategory` of the proofs, in which
modules are idempotents of free modules, are equivalent as braided monoidal categories with a twist
(`exists_ribbonEquivalence`). Duals are unique up to isomorphism, so they agree too.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Links5

open Canon

/-- In a category with coequalizers idempotents split. -/
theorem isIdempotentComplete_of_hasCoequalizers (C : Type u) [Category.{v} C] [HasCoequalizers C] :
    IsIdempotentComplete C := by
  rw [← Idempotents.isIdempotentComplete_iff_opposite,
    Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable [RigidCategory C] [RibbonCategory C] {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The published ribbon category of local modules is the ribbon category of the proofs.**  There
is a braided monoidal equivalence between them that carries the twist to the twist. -/
theorem exists_ribbonEquivalence (h : IsRigidAlgebra k (otherTwist C) A)
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) :
    ∃ (F : (Published5.LocalModules.ribbonCategory h hθ).Obj ⥤ LocalModules A) (_ : F.Braided),
      F.IsEquivalence ∧ ∀ M,
        F.map ((Published5.LocalModules.ribbonCategory h hθ).twist.hom.app M) =
          ((LocalModules.ribbonCategory hθ).twist (F.obj M)).hom := by
  have hA : IsSeparableAlgebra A := (h.isCondensable hθ).2.1
  have := isIdempotentComplete_of_hasCoequalizers C
  exact ⟨localToRetract hA, (inferInstance : (localToRetract hA).Braided),
    (inferInstance : (localToRetract hA).IsEquivalence), localToRetract_map_twist_app hA hθ⟩

end Links5
