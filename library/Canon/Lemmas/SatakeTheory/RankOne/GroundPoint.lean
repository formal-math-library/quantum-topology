import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint

/-!
# The rational point of the spectrum of the ground field

Over `k` the spectrum of `k` is the terminal scheme. The inverse of its map to the chosen terminal
object is given by an existence statement, so that no proof compares the two objects.

## Main results

* `SatakeTheory.RankOne.exists_groundPoint`.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.RankOne

/-- A scheme over `S` whose structure morphism is the identity is terminal. -/
theorem exists_inverse_toUnit {S : Scheme.{u}} (f : S ⟶ S) (hf : f = 𝟙 S) :
    ∃ s : 𝟙_ (Over S) ⟶ Over.mk f, s ≫ toUnit _ = 𝟙 _ ∧ toUnit _ ≫ s = 𝟙 _ := by
  subst hf
  exact ⟨𝟙 _, toUnit_unique _ _, toUnit_unique _ _⟩

open ClassicalLanglands.Picard in
/-- The map from the spectrum of the ground field to the terminal scheme is invertible. -/
theorem exists_groundPoint (k : Type u) [Field k] :
    ∃ s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ specOver k k,
      s ≫ toUnit _ = 𝟙 _ ∧ toUnit _ ≫ s = 𝟙 _ :=
  exists_inverse_toUnit _ (Spec.map_id (CommRingCat.of k))

end SatakeTheory.RankOne
