/-
The closing map of a plat does not see the regularising factors of its braid part.
-/
import Canon.Lemmas.StrandChord.PlatClosure
import Canon.Lemmas.StrandChord.PlatRegularise

/-!
# Regularising factors under the closing map of a plat

The braid part of a plat with `2 * n` strands comes with regularising factors: above it an
exponential `exp (∑ λ j • C j)` of the sums `C j` of the chords from the places below `j` to the
place `j`, and below it such an exponential carried to the strands by the permutation of the
braid.  The closing map `Plat.kappa` obeys the rules for caps and cups and kills the chord of a
cap on top and the chord of a cup at the bottom, so it kills every product with an upper factor
`C j` and every product with a carried lower factor `C j`, and degree by degree it does not see
the regularising factors.

* `StrandChord.Plat.kappa_chordSum_mul`, `StrandChord.Plat.kappa_mul_pull_chordSum`: the
  products with a factor `C j` are killed.
* `StrandChord.Plat.kappa_component_regularise`: the regularising factors are not seen, degree
  by degree.
-/

namespace StrandChord

namespace Plat

open CompletedChordAlgebra GradedCompletion

variable (R : Type*) [CommRing R] {n k : ℕ} (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n)

/-- The closing map of a plat kills the products whose upper factor is the sum of the chords
from the places below `j` to the place `j`. -/
theorem kappa_chordSum_mul (j : Fin (2 * n)) (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f (ChordAlgebra.chordSum R j * X) = 0 :=
  ChordAlgebra.map_chordSum_mul_eq_zero (kappa R τ f) even odd val_even val_odd
    (fun k₀ _ hg C X => kappa_cap R τ f k₀ hg C X) (kappa_chord_top R τ f) j X

/-- The closing map of a plat kills the products whose lower factor is the sum of the chords
from the places below `j` to the place `j`, carried to the strands by the permutation of the
plat. -/
theorem kappa_mul_pull_chordSum (j : Fin (2 * n)) (X : ChordAlgebra R (Fin (2 * n))) :
    kappa R τ f
      (X * ChordAlgebra.pull R (fun a => some (τ.symm a)) (ChordAlgebra.chordSum R j)) = 0 :=
  ChordAlgebra.map_mul_pull_chordSum_eq_zero (kappa R τ f) even odd val_even val_odd τ
    (fun k₀ _ hg X C => kappa_cup R τ f k₀ hg X C) (kappa_chord_bot R τ f) j X

variable [Algebra ℚ R]

/-- **The regularising factors die under the closing map of a plat**: degree by degree, the
closing map does not see an upper factor `exp (∑ λ j • C j)` nor a lower factor
`exp (∑ μ j • C j)` carried to the strands by the permutation of the plat. -/
theorem kappa_component_regularise (lam mu : Fin (2 * n) → R)
    (X : CompletedChordAlgebra R (Fin (2 * n))) (d : ℕ) :
    kappa R τ f (component (ChordAlgebra.degreePart R (Fin (2 * n))) d
        (exp (∑ j, lam j • chordSum R j) * X *
          permute R τ (exp (∑ j, mu j • chordSum R j)))) =
      kappa R τ f (component (ChordAlgebra.degreePart R (Fin (2 * n))) d X) :=
  map_component_regularise (kappa R τ f) τ (kappa_chordSum_mul R τ f)
    (kappa_mul_pull_chordSum R τ f) lam mu X d

end Plat

end StrandChord
