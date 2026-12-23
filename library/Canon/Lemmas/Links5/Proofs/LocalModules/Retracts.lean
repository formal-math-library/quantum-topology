/-
The two categories of retracts of free modules over a commutative algebra of a braided category.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.FreeModules
import Canon.Lemmas.Links5.Proofs.LocalModules.KaroubiTensor
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Completion

/-!
# Retracts of free modules

Let `A` be a commutative algebra of a braided monoidal category `C`.  The isomorphism
`Links5.extendFree A` of the two categories of free modules extends to their idempotent
completions `TensorCat.ProjMod A` and `Canon.ModuleCompletion (centralOf A)`.

## Main definitions

* `Links5.extendProj A`: the functor between the completions, a monoidal equivalence.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj

namespace Links5

open Canon Canon.CentralAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A]

/-- The functor between the two categories of retracts of free modules. -/
def extendProj : TensorCat.ProjMod A ⥤ ModuleCompletion (centralOf A) :=
  (functorExtension₂ _ _).obj (extendFree A)

/-- The functor between the retracts of free modules is given by that between the free modules. -/
theorem extendProj_map_f {P Q : TensorCat.ProjMod A} (f : P ⟶ Q) :
    ((extendProj A).map f).f = (extendFree A).map f.f :=
  rfl

instance : (extendProj A).Faithful :=
  functorExtension₂_obj_faithful (extendFree A)

instance : (extendProj A).Full :=
  functorExtension₂_obj_full (extendFree A)

instance : (extendProj A).EssSurj :=
  functorExtension₂_obj_essSurj (extendFree A) fun X => ⟨⟨X.of⟩, 𝟙 X, 𝟙 X, Category.comp_id _⟩

instance : (extendProj A).IsEquivalence where

variable [IsCommMonObj A]

instance : (extendProj A).Monoidal :=
  karoubiExtensionMonoidal (extendFree A)

/-- The tensorator of the functor between the retracts of free modules is the product of the
idempotents. -/
theorem extendProj_μ_f (P Q : TensorCat.ProjMod A) :
    (Functor.LaxMonoidal.μ (extendProj A) P Q).f =
      (extendFree A).map P.p ⊗ₘ (extendFree A).map Q.p := by
  change ((extendFree A).map P.p ⊗ₘ (extendFree A).map Q.p) ≫
    ((extendFree A).map P.p ⊗ₘ (extendFree A).map Q.p) ≫ 𝟙 _ = _
  rw [Category.comp_id, tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, P.idem,
    Q.idem]

end Links5
