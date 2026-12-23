/-
Comparison of two presentations of a category with enough compact projectives.
-/
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.PrTensor.CompactProjective

/-!
# Two presentations of enough compact projectives

The library says that a linear category has enough compact projectives in two ways: a small
class of compact projective objects (`CategoryTheory.Linear.IsCompactProjective`) whose closure under
small colimits is everything, and `PrTensor.HasEnoughCompactProjectives`, a family of compact
projective objects (`PrTensor.IsCompactProjective`) indexed by a small type with the same
closure, in a category with small colimits. The lemmas here pass from one to the other.

* `PrTensorLemmas.isCompactProjective_iff`: the two notions of compact projective object.
* `PrTensorLemmas.exists_small_generating_of_hasEnoughCompactProjectives`,
  `PrTensorLemmas.hasEnoughCompactProjectives_of_exists_small_generating`,
  `PrTensorLemmas.exists_small_generating_iff_hasEnoughCompactProjectives`: the two notions of
  enough compact projectives.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]

/-- The two notions of compact projective object of the library agree. -/
theorem isCompactProjective_iff (x : A) :
    CategoryTheory.Linear.IsCompactProjective k x ↔ PrTensor.IsCompactProjective k x :=
  Iff.rfl

/-- A category with enough compact projectives in the sense of
`PrTensor.HasEnoughCompactProjectives` has a small class of compact projective objects whose
closure under small colimits is everything: the class of the objects of a generating
family. -/
theorem exists_small_generating_of_hasEnoughCompactProjectives
    (h : PrTensor.HasEnoughCompactProjectives k A) :
    ∃ P : ObjectProperty A, ObjectProperty.Small.{u} P ∧
      (∀ X, P X → CategoryTheory.Linear.IsCompactProjective k X) ∧
        P.colimitsClosure (fun J : Cat.{u, u} => J) = ⊤ := by
  obtain ⟨-, ι, G, hcp, hgen⟩ := h
  refine ⟨ObjectProperty.ofObj G, inferInstance, ?_, hgen⟩
  rintro _ ⟨i⟩
  exact hcp i

/-- A linear category with small colimits and a small class of compact projective objects
whose closure under small colimits is everything has enough compact projectives in the sense
of `PrTensor.HasEnoughCompactProjectives`: the class is the class of the objects of a family
indexed by a small type. -/
theorem hasEnoughCompactProjectives_of_exists_small_generating [HasColimitsOfSize.{u, u} A]
    (h : ∃ P : ObjectProperty A, ObjectProperty.Small.{u} P ∧
      (∀ X, P X → CategoryTheory.Linear.IsCompactProjective k X) ∧
        P.colimitsClosure (fun J : Cat.{u, u} => J) = ⊤) :
    PrTensor.HasEnoughCompactProjectives k A := by
  obtain ⟨P, hP, hcp, hgen⟩ := h
  have hPG : ObjectProperty.ofObj
      (fun i : Shrink.{u} (Subtype P) => (((equivShrink (Subtype P)).symm i).1 : A)) = P := by
    ext X
    rw [ObjectProperty.ofObj_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((equivShrink (Subtype P)).symm i).2
    · intro hX
      exact ⟨equivShrink (Subtype P) ⟨X, hX⟩, by simp⟩
  refine ⟨inferInstance, Shrink.{u} (Subtype P),
    fun i => ((equivShrink (Subtype P)).symm i).1,
    fun i => hcp _ ((equivShrink (Subtype P)).symm i).2, ?_⟩
  rw [hPG]
  exact hgen

variable (A) in
/-- In a linear category with small colimits, a small class of compact projective objects
whose closure under small colimits is everything exists exactly when the category has enough
compact projectives in the sense of `PrTensor.HasEnoughCompactProjectives`. -/
theorem exists_small_generating_iff_hasEnoughCompactProjectives [HasColimitsOfSize.{u, u} A] :
    (∃ P : ObjectProperty A, ObjectProperty.Small.{u} P ∧
      (∀ X, P X → CategoryTheory.Linear.IsCompactProjective k X) ∧
        P.colimitsClosure (fun J : Cat.{u, u} => J) = ⊤) ↔
      PrTensor.HasEnoughCompactProjectives k A :=
  ⟨hasEnoughCompactProjectives_of_exists_small_generating k,
    exists_small_generating_of_hasEnoughCompactProjectives k⟩

end PrTensorLemmas
