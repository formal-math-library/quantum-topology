/-
Trivial fibrations and classifying maps in homology.
-/
import Canon.Lemmas.StableMappingClass.Classifying.SimplicialAction
import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso

/-!
# Classifying maps in homology

A trivial fibration is an isomorphism in homology, so a quotient of a trivially fibrant simplicial
set by a simplicial group with contractible components has the homology of the group of
components.

## Main results

* `StableMappingClass.Classifying.isHomologyIso_of_trivialFibrations`
* `StableMappingClass.Classifying.SimplicialAction.exists_isHomologyIso`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace StableMappingClass.Classifying

variable {X Y : SSet.{u}} (k : Type u) [CommRing k]

/-- **Trivial fibrations induce isomorphisms in homology.** -/
theorem isHomologyIso_of_trivialFibrations {f : X ⟶ Y} (hf : SSet.trivialFibrations f) :
    IsHomologyIso k f := by
  obtain ⟨s, H, hs, h₀, h₁⟩ := exists_section_cylinder hf
  exact (IsHomologyIso.of_retraction f hs
    { h := H, h₀ := h₀, h₁ := h₁, rel := by ext d x; exact x.1.2.elim }).2

/-- **The quotient has the homology of the group of components.** -/
theorem SimplicialAction.exists_isHomologyIso {E Q : SSet.{u}} {G : Type u} [Group G]
    (A : SimplicialAction E Q G) (hE : SSet.trivialFibrations (toUnit E))
    (hA : SSet.trivialFibrations (toUnit A.kernel)) :
    ∃ f : Q ⟶ barSSet G, A.freeQuotient.IsClassifying f ∧ IsHomologyIso k f := by
  obtain ⟨f, hf, hf'⟩ := A.exists_classifyingMap hE hA
  exact ⟨f, hf, isHomologyIso_of_trivialFibrations k hf'⟩

end StableMappingClass.Classifying
