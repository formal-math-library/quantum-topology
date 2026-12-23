/-
One crossing determines the braiding of the category of framed tangles.
-/
import Canon.Lemmas.TensorCat.BraidingOnDuals
import Canon.Tangle.FramedRibbon

/-!
# The braiding of the category of framed tangles

In the braiding of the category of framed tangles the strands of one word pass over the strands of
another.  It is determined by the case of one strand that passes over one strand, for the other
words are made of the generating object by duals and tensor products.

## Main results

* `TangleB.FT.eq_braidedCategory_iff`: the braiding is the only one with this crossing.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

/-- A property of words that holds for the empty word and the two letters and is inherited by tensor
products holds for every word. -/
theorem word_induction {P : FT → Prop} (h1 : P (𝟙_ FT)) (h : ∀ s, P (of [s]))
    (ht : ∀ v w, P v → P w → P (v ⊗ w)) : ∀ v, P v := by
  suffices h' : ∀ v : List Bool, P (of v) from h'
  intro v
  induction v with
  | nil => exact h1
  | cons s v hv => exact ht (of [s]) (of v) (h s) hv

/-- **`TangleB.FT.braidedCategory` is the only braiding of the category of framed tangles in which a
strand passes over a strand**: the braiding of the generating object with itself is the class of the
crossing of two strands in which the one from the bottom left is in front. -/
theorem eq_braidedCategory_iff {b : BraidedCategory FT} :
    b = FT.braidedCategory ↔ IsMember (b.braiding (of [true]) (of [true])).hom
      (FramedTangleB.crossing true false false) := by
  have hc : (braidedCategory.braiding (of [true]) (of [true])).hom =
      FramedHom.crossing true true true :=
    wordFunctor.map_injective ((cancel_epi (Functor.LaxMonoidal.μ wordFunctor _ _)).1
      ((mapsToBraiding_braid_true [true] [true]).trans
        (mapsToBraiding_crossing_true true true).symm))
  refine ⟨fun h => h ▸ ⟨_, hc⟩, fun ⟨_, h⟩ => ?_⟩
  let c : BraidedCategory FT := braidedCategory
  have : ExactPairing (of [true]) (of [false]) := strandPairing true
  have h0 (t : Bool) : b.braiding (of [true]) (of [t]) = c.braiding (of [true]) (of [t]) := by
    cases t
    · exact BraidedCategory.braiding_rightDual_eq' (X := of [true]) (Iso.ext (h.trans hc.symm))
    · exact Iso.ext (h.trans hc.symm)
  have hl (s t : Bool) : b.braiding (of [s]) (of [t]) = c.braiding (of [s]) (of [t]) := by
    cases s
    · exact BraidedCategory.braiding_rightDual_eq (X := of [true]) (h0 t)
    · exact h0 t
  have key : b.braiding = c.braiding := by
    funext v w
    induction v using word_induction with
    | h1 => exact Iso.ext ((@braiding_tensorUnit_left _ _ _ b w).trans
        (@braiding_tensorUnit_left _ _ _ c w).symm)
    | ht v v' h h' => exact BraidedCategory.braiding_tensor_eq h h'
    | h s =>
      induction w using word_induction with
      | h1 => exact Iso.ext ((@braiding_tensorUnit_right _ _ _ b _).trans
          (@braiding_tensorUnit_right _ _ _ c _).symm)
      | ht w w' h h' => exact BraidedCategory.braiding_tensor_eq' h h'
      | h t => exact hl s t
  change b = c
  clear_value c
  cases b
  cases c
  congr

end TangleB.FT
