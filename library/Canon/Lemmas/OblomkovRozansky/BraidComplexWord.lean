import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FewStrands
import Canon.OblomkovRozansky.BraidComplex
import Canon.OblomkovRozansky.SheafFunctor

/-!
# The complex of a braid, from any of its words

The complex of a braid on the free flag Hilbert scheme is defined with one word of the braid.  Every
word of the braid gives the same complex in the derived category, both as the restriction to the
closure of the product of its letters and as the pullback of the reduced factorization.

## Main results

* `OblomkovRozansky.nonempty_braidComplex_mk`: all words give the same complex.
* `OblomkovRozansky.nonempty_braidComplex_sheafFunctor`: the complex is a pullback from the reduced
  space.
-/

open Braid CategoryTheory FurtherTheory FurtherTheory.FewStrands MatrixFactorization

noncomputable section

namespace OblomkovRozansky

variable {n : ℕ}

/-- **All words of a braid give the same complex**: the complex of the braid of the word `w` is, up
to isomorphism in the derived category, the restriction to the closure of the product of the letters
of `w`. -/
theorem nonempty_braidComplex_mk (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (stableQuasiIsos n).Q.obj (closureComplex (wordFactorization w))) :=
  nonempty_closure_word (W := wordFactorization) rfl (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (exists_braidWord (BraidGroup.mk n (FreeGroup.mk w))).choose_spec

/-- **The complex of a braid is the pullback `j_e^*` of its reduced factorization**: the functor
`sheafFunctor n` takes the product of the letters of a word to the reduced space and pulls it back
along `(X, Y, v) ↦ (X, 1, Y)`, and its value is the complex of the braid. -/
theorem nonempty_braidComplex_sheafFunctor (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (sheafFunctor n).obj ((homotopyClass n).obj (wordFactorization w))) := by
  obtain ⟨e⟩ := nonempty_braidComplex_mk w
  obtain ⟨f⟩ := nonempty_closure_iso (wordFactorization w)
  exact ⟨e ≪≫ ((stableQuasiIsos n).Q.mapIso f).symm⟩

end OblomkovRozansky

end
