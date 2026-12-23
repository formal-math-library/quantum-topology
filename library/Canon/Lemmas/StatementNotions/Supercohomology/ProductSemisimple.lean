import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Semisimple
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowSummands

/-!
# Completed products are locally finite semisimple

Let `X` and `V` be linear Gray categories over super vector spaces with finite semisimple categories
of 1-morphisms.  So are those of their product over super vector spaces, completed by the summands
of 1-morphisms.

* `isFiniteSemisimple_arrowSummands_over`: the completed product.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type}
  {X V : CentralCat.{u, u} k ι (SuperVec k).1} {i j : ι}

/-- The categories of 1-morphisms of a completed product over super vector spaces are finite
semisimple if those of the factors are. -/
theorem isFiniteSemisimple_arrowSummands_over
    (hX : ∀ x y : X.toGrayCat.hom i j, Linear.IsFiniteSemisimple k (x ⟶ y))
    (hV : ∀ x y : V.toGrayCat.hom i j, Linear.IsFiniteSemisimple k (x ⟶ y))
    (P Q : (arrowSummands.obj (over X V)).toGrayCat.hom i j) :
    Linear.IsFiniteSemisimple k (P ⟶ Q) := by
  let D := restricted (𝟭 (SuperVec k).1) V
  have h (P Q : (relativeProduct X D).hom i j) : Linear.IsFiniteSemisimple k
      ((arrowInclusion.app (relativeProduct X D)).obj i j P ⟶
        (arrowInclusion.app (relativeProduct X D)).obj i j Q) := by
    let Φ := arrowInclusion.app (relativeProduct X D)
    have h := isDenseEmbedding_arrowInclusion (relativeProduct X D)
    have := h.full P Q
    have := isIdempotentComplete_arrowFunctor (Φ.obj i j P) (Φ.obj i j Q)
    obtain ⟨_, _⟩ := (Φ.fn i j).linear P Q
    exact isFiniteSemisimple_of_factors (hX (Pair.fst P) (Pair.fst Q))
      (hV (Pair.snd (D := D) P) (Pair.snd (D := D) Q)) ((Φ.fn i j).map P Q) h.exists_retract
  obtain ⟨_, ⟨⟨P, rfl⟩⟩⟩ := P
  obtain ⟨_, ⟨⟨Q, rfl⟩⟩⟩ := Q
  exact h P Q

end FurtherProofs.MultifusionClassification
