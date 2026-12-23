import Canon.Lemmas.Soergel.Symmetrizer.WordAction
import Canon.Lemmas.Soergel.TorusInduction.FamilyExpansion

/-!
# Rouquier complexes of words and series of binary sequences

The proof of the theorem of Elias and Hogancamp on torus links lets braid words act on complexes
of graded bimodules, and has the family `f_v` of binary sequences as power series. The action on
the regular bimodule gives the Rouquier complexes, and the power series are the expansions of the
rational functions `f_v`.

## Main results

* `Published3.Links.wordTensor_regular`
* `Published3.Links.expansionCoeff_family_eq_series`
-/

namespace Published3.Links

/-- The Rouquier complex of a braid word is the action of the word on the regular bimodule. -/
theorem wordTensor_regular (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Soergel.wordTensor w (Soergel.regular k n) = Soergel.rouquierEH k n w :=
  rfl

/-- The action of a braid word on a complex of graded bimodules is the tensor product with the
Rouquier complex of the word, up to homotopy equivalence. -/
theorem htpyEquiv_wordTensor {k : Type} [CommRing k] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (W : Soergel.BimoduleComplex k n) :
    (Soergel.wordTensor w W).HtpyEquiv ((Soergel.rouquierEH k n w).tensor W) :=
  Soergel.htpyEquiv_wordTensor W w

/-- The power series of a binary sequence is the expansion of its rational function in powers of
`q`: in the gradings `Q`, `A`, `T`, with `q = Q²`, `t = T²Q⁻²` and `a = AQ⁻²`, all coefficients
agree. -/
theorem expansionCoeff_family_eq_series (v : List Bool) (i j k : ℤ) :
    HogancampMellit.expansionCoeff (EliasHogancamp.family v) i j k =
      (EliasHogancamp.qatCoeff (EliasHogancamp.series v) i j k : ℚ) :=
  EliasHogancamp.expansionCoeff_family v i j k

end Published3.Links
