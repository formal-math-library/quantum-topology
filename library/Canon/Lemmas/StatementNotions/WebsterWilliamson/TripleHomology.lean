import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.WeightHomology
import Canon.StatementNotions.WebsterWilliamson

/-!
# The geometric invariant of a braid word

The geometric invariant of a closed braid is the triply graded homology of its Rouquier complex.

## Main results

* `WebsterWilliamson.nonempty_homology_equiv`.
-/

open Soergel

namespace WebsterWilliamson

/-- **The geometric invariant is triply graded homology.** -/
theorem nonempty_homology_equiv (n : ℕ) (w : List (Fin (n - 1) × Bool)) (j k l : ℤ) :
    Nonempty (homology n w j k l ≃ₗ[ℂ] tripleHomology (rouquierEK ℂ n w) (-k)
      (j + k - Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  OpenBraid.nonempty_closure_homology_equiv (L := homology.walls n w) (List.map_ofFn ..) _ (by ring)
    (by ring) _

end WebsterWilliamson
