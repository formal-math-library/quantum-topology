import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.AtVertex

/-!
# Squares between even cells as a context
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace StatementNotions.EvenCells

open FurtherProofs FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {n : ℕ} {X : BimoduleContext k n} {ℓ : ZMod 2 → (SuperVec k).1}
  (c : EvenCells X.toCentralCat ℓ) (t : Fin (n + 1))

/-- Tensoring with an object of even cells is an equivalence. -/
theorem isEquivalence_right (a b i : Fin (n + 1)) :
    (X.toCentralCat.toGrayCat.right (i := i) (c.obj a b)).IsEquivalence := by
  obtain ⟨_, _, _, h, h'⟩ := c.isInvertible_obj a b
  exact isEquivalence_right_of_invertible h h'

theorem fst_squares_surjective (i j : Fin (n + 1)) :
    Function.Surjective ((pathCatFst X.toCentralCat (c.obj · t)).functor.obj i j) :=
  fst_surjective (c.isEquivalence_left i t t)

theorem isWeakEquivalence_fst : LinearGrayCat.Functor.IsWeakEquivalence
    (pathCatFst X.toCentralCat (c.obj · t)).functor :=
  isWeakEquivalence_of_surjective (c.fst_squares_surjective t)
    fun i _ => isEquivalence_fstFun (c.isEquivalence_left i t t).1

theorem isWeakEquivalence_toVertex :
    LinearGrayCat.Functor.IsWeakEquivalence (c.toVertex t).functor :=
  isWeakEquivalence_of_surjective (fun i j => snd_surjective (c.isEquivalence_right j t i))
    fun i j => isEquivalence_sndFun (fun i => (c.isEquivalence_left i t t).1)
      (c.isEquivalence_right j t i).1

/-- The squares between the objects over a vertex, as a context. -/
def squareContext : BimoduleContext k n :=
  ⟨pathCat X.toCentralCat (c.obj · t), InvertibleContext.of_isWeakEquivalence X.isInvertible
    (pathCatFst X.toCentralCat _) (c.isWeakEquivalence_fst t) (hasDuals_of_surjective _
      (c.fst_squares_surjective t) (c.isWeakEquivalence_fst t).isEquivalence
        X.isInvertible.hasDuals)⟩

/-- The first side of squares. -/
def squareFst : c.squareContext t ⟶ X := ⟨_, c.isWeakEquivalence_fst t⟩

/-- The second side of squares. -/
noncomputable def squareSnd : c.squareContext t ⟶ (BimoduleContext.reindex fun _ => t).obj X :=
  ⟨_, c.isWeakEquivalence_toVertex t⟩

end StatementNotions.EvenCells
