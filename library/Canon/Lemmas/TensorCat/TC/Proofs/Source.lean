import Canon.Lemmas.TensorCat.TC.Proofs.Equivalences
import Canon.Lemmas.TensorCat.TC.Proofs.Unique

/-!
# The labels of the 3-category of finite tensor categories are a harmless choice

A presentation chooses labels for the cells of a model of the 3-category of finite tensor
categories.  Any other model has a presentation with the same labels, up to the equivalence of the
two models: maps that preserve the labels join the two presentations.

## Main result

* `TensorCat.TCPresentation.exists_isJoined`
-/

universe w

open CategoryTheory HigherCat ComparisonTheorems.TCPresentation

namespace TensorCat.TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {T A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- **Every model has the labels of any other.** Let `P` be a presentation of the 3-category `T` of
finite tensor categories. Every model `A` of this 3-category has a presentation that maps preserving
the labels join to `P`. -/
theorem exists_isJoined (P : TCPresentation k T) (hA : IsTC k A) :
    ∃ P' : TCPresentation k A, P.IsJoined P' := by
  obtain ⟨E, a, b, kE, ha, hb⟩ := P.isTC.exists_span hA
  have hE := BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise a kE ha
    P.monoidal
  obtain ⟨E', s, r, t, -, rfl, kE', hr, ht⟩ :=
    FusionFieldTheory.exists_trivialFibration_factorisation a ha kE P.isTC.1
  obtain ⟨Q, hQ⟩ := exists_preservesLabels_of_fibration ht
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise t kE'
      (fun m => (ht m).isWeakEquivalence_app) P.monoidal) P
  obtain ⟨P', hP'⟩ := (Q.isWeakEquivalence_iff
    (BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_target b hA.1 hb hE)
      (r ≫ b)).1 fun m K => ((hr m).isWeakEquivalence_app K).comp (hb m K)
  exact ⟨P', E', Q, t, r ≫ b, hQ, hP'⟩

end TensorCat.TCPresentation
