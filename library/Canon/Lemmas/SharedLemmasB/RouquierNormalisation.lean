import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Soergel.RouquierWord

/-!
# Two normalisations of the Rouquier complex of a braid word

The complex of a braid word in the normalisation of Elias and Khovanov is that in the
normalisation of Elias and Hogancamp of the word with every letter inverted in its place, the
internal degree being lowered by the exponent sum of the word.

## Main results

* `SharedLemmasB.rouquierEK_homotopyEquivalent_rouquierComplex`: this comparison.
-/

open Soergel Braid

namespace SharedLemmasB

/-- The complexes `Soergel.rouquierEK` and `Soergel.rouquierComplex` of a braid word `w` agree up
to homotopy equivalence, once every letter is inverted in its place and the internal degree is
lowered by the exponent sum of `w`. -/
theorem rouquierEK_homotopyEquivalent_rouquierComplex (k : Type) [CommRing k] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    (rouquierEK k n w).HomotopyEquivalent ((rouquierComplex k n (flipLetters w)).shift
      (-Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) 0) :=
  (Singular.htpyEquiv_rouquierEK_shift w).homotopyEquivalent

end SharedLemmasB
