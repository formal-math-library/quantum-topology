import Canon.Lemmas.OblomkovRozansky.BraidComplexWord
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.SheafComplex

/-!
# The normalised complex of a braid, as a pullback from the reduced space

The complex `S_β` of a braid, with the action of the scalings on pp. 20-21 of Oblomkov–Rozansky,
is the pullback `j_e^*` of the reduced factorization of any word of the braid, and its
hypercohomology is that of any complex isomorphic to this pullback in the derived category.

## Main results

* `FurtherTheory.nonempty_braidSheafComplex_sheafFunctor`
* `FurtherTheory.nonempty_unshiftedHypercohomology_sheafFunctor`
-/

open Braid CategoryTheory MatrixFactorization OblomkovRozansky
open FurtherNotions.OblomkovRozansky FurtherTheory.CrossingTwist

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The product of the crossings in a word, with the action of the scalings in which it gives the
complex of the braid. -/
abbrev scaledProduct (w : List (Fin (n - 1) × Bool)) :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
  (homotopyClass n).obj ((crossingProduct w).twist
    (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w)))

/-- **The complex `S_β` is the pullback `j_e^*` of the product of the crossings of `β` on the
reduced space**, for every word of the braid. -/
theorem nonempty_braidSheafComplex_sheafFunctor (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (sheafFunctor n).obj (scaledProduct w)) := by
  obtain ⟨e⟩ := nonempty_braidSheafComplex_mk w
  obtain ⟨f⟩ := nonempty_closure_iso ((crossingProduct w).twist
    (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w)))
  exact ⟨e ≪≫ (closureFunctor_obj _).some ≪≫ ((stableQuasiIsos n).Q.mapIso f).symm⟩

/-- **The spaces `ℍ^m(β)` are the hypercohomology of `S ⊗ Λ^m ℬ`** for every complex `S` that is
the pullback `j_e^*` of the product of the crossings on the reduced space, up to isomorphism in the
derived category. -/
theorem nonempty_unshiftedHypercohomology_sheafFunctor {w : List (Fin (n - 1) × Bool)}
    {S : PeriodicComplex n}
    (h : Nonempty ((stableQuasiIsos n).Q.obj S ≅ (sheafFunctor n).obj (scaledProduct w)))
    (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ) :
    Nonempty (unshiftedHypercohomology (BraidGroup.mk n (FreeGroup.mk w)) m ε i ≃ₗ[ℂ]
      (S.tensorExteriorDual m).Hypercohomology (-i.1) (m - i.2) ε) := by
  obtain ⟨s⟩ := h
  obtain ⟨e⟩ := nonempty_braidSheafComplex_sheafFunctor w
  exact nonempty_hypercohomology_of_iso (e ≪≫ s.symm) m (-i.1) (m - i.2) ε

end FurtherTheory

end
