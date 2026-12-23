/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.Proofs.SplitOpposite
import Canon.Lemmas.Supplements.IdempotentCompletion.Basic
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitIdempotents
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictCategories

/-!
# Splitting of idempotents in the infinity-category of a rigid braided category

## Main result

* `Supplements.splitIdempotents_iff_categories`: idempotents split in a rigid braided category
  exactly if they do in its infinity-category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion InfinityCat
open AdditionalLemmas.SegalCompletion (replacement)

namespace Supplements

/-- **Idempotents split in a rigid braided category exactly if they do in its
infinity-category.** -/
theorem splitIdempotents_iff_categories (C : RigidBraided) : splitIdempotents C ↔
    InfinityCat.SplitsIdempotents ((RigidBraided.categories.obj C).obj (op ![⦋1⦌, ⦋1⦌])) := by
  let X : InftyNCat.{0} 1 :=
    ⟨(shiftIndexFunctor 2 1).op ⋙ C.diagram, isCompleteNFoldSegal_underlying C.property.1⟩
  have e : (lastRows (EquivalenceCategory.forget _)).obj (C, op ![⦋1⦌, ⦋1⦌]) =
      simplicialRow.obj X.obj :=
    congrArg (fun F : SimplexCategory ⥤ (Fin 3 → SimplexCategory) => F.op ⋙ C.diagram)
      (show (𝟭 _).prod' ((Functor.const _).obj ![⦋1⦌, ⦋1⦌]) ⋙ appendEntry =
        Functor.pi' (fun _ : Fin 1 => 𝟭 SimplexCategory) ⋙ shiftIndexFunctor 2 1 from
          Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)
  have e' : (RigidBraided.categories.obj C).obj (op ![⦋1⦌, ⦋1⦌]) = segalRow.obj X :=
    ObjectProperty.FullSubcategory.ext
      (congrArg (fun Y => (replacement.obj Y).flip.obj (op ⦋0⦌)) e)
  rw [e']
  exact (splitsIdempotents_segalRow_iff X).symm

end Supplements
