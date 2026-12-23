import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ActiveSliceSifted
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionAdapter
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.HomSpaceKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# The universal extension of an algebra over little discs

An algebra over little discs in a good symmetric monoidal quasicategory extends to a section over
all discs and families whose value at every tuple is a colimit, kept by every map of the diagram,
over the discs over it. Its restriction to each manifold is the topological chiral homology of
the algebra.

## Main results

* `Canon.DiscsAndFamilies.exists_universalExtension`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite

universe u

namespace Canon.DiscsAndFamilies

open RelativeExtension

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}}

theorem not_isDiscVertex_tuplePoint (T : FamilyTuple n) : ¬ IsDiscVertex (tuplePoint.{u} T) :=
  Bool.noConfusion

/-- The active discs over a tuple are weakly contractible, being sifted. -/
theorem isWeakEquivalence_terminal_activeSlice (T : FamilyTuple n) :
    IsWeakEquivalence (terminal.from (activeSlice T : SSet.{0})) := by
  let e : (activeSlice T : SSet.{0}) ⟶ SSet.uliftFunctor.{0, 0}.obj (activeSlice T : SSet.{0}) :=
    { app := fun _ ↦ ↾ULift.up, naturality := fun _ _ _ ↦ rfl }
  have : IsIso e := ⟨{ app := fun _ ↦ ↾ULift.down, naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  rw [← terminal.comp_from e]
  exact (IsWeakEquivalence.of_isIso e).comp (isSifted_activeSlice T).isWeakEquivalence_terminal

/-- An algebra over little discs in a good symmetric monoidal quasicategory extends to a section
over discs and families with colimit cocones on the discs over every tuple. -/
theorem exists_universalExtension (hS : S.IsGood) (D : DiscAlgebra n S) :
    ∃ Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True,
      (∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
        Φ.toNerveSection.app ((inclDiscs n).app m σ) = D.toSection.app σ) ∧
      ∀ T c (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := IsDiscVertex) Φ (tuplePoint T) h)
          (vertexValue _ Φ (tuplePoint T) h) := by
  have hX : SSet.Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)) :=
    SSet.quasicategory_uliftFunctor (nerve n)
  obtain ⟨Φ, hΦ, hcol⟩ := @exists_extension _ _ _ (upMap.{u + 1} (toGamma n).toNerve) _ _
    hX S.isQuasicategory (discPartialSection D) fun x hx ↦ by
      obtain ⟨T, rfl⟩ := exists_eq_tuplePoint x hx
      exact exists_isColimitCylinder_discSlice hS D T (isSifted_activeSlice T)
        (isWeakEquivalence_terminal_activeSlice T)
  exact ⟨Φ, toNerveSection_inclDiscs hΦ, fun T ↦ hcol _ (not_isDiscVertex_tuplePoint T)⟩

end Canon.DiscsAndFamilies
