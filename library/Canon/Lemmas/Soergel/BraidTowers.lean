import Canon.Lemmas.Soergel.RouquierModel

/-!
# Crossings of either sign in the model of the Rouquier complex

The model of the Rouquier complex of a braid word applies one of the functors `Fp`, `Fm` for
every letter.  This file names the functor of a crossing by its sign and records that the models
of two words of one braid are homotopy equivalent.

* `Soergel.BimoduleComplex.crossingModel s i j X`: `Fm i j X` for `s = true` and `Fp i j X` for
  `s = false`.
* `Soergel.BimoduleComplex.modelOn_cons`: the model for a word that begins with a letter.
* `Soergel.rouquierModel_htpyEquiv_of_mk_eq`: the models of two words of one braid are homotopy
  equivalent.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The model of the tensor product of the complex of a crossing of the strands `i`, `j` with
`X`, by the sign of the crossing: `Fm i j X`, the complex of the inverse of a generator, for
`true`, and `Fp i j X`, the complex of a generator, for `false`.  The sign is that of Khovanov
and Rozansky, whose positive crossing is the inverse of a generator here. -/
def BimoduleComplex.crossingModel (s : Bool) (i j : Fin n) (X : BimoduleComplex k n) :
    BimoduleComplex k n :=
  bif s then Fm i j X else Fp i j X

/-- The model for a word that begins with a letter: the model of the crossing of the opposite
sign, a generator being marked `true` in a word and `false` as a crossing. -/
theorem BimoduleComplex.modelOn_cons (i : Fin (n - 1)) (e : Bool)
    (w : List (Fin (n - 1) × Bool)) (Z : BimoduleComplex k n) :
    modelOn ((i, e) :: w) Z = crossingModel (!e) (lo n i) (hi n i) (modelOn w Z) := by
  cases e <;> rfl

variable (k n) in
/-- The models of the Rouquier complexes of two words that represent the same braid are homotopy
equivalent. -/
theorem rouquierModel_htpyEquiv_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv (rouquierModel k n w) (rouquierModel k n w') :=
  ((rouquierEH_htpyEquiv_rouquierModel w).symm.trans
    (rouquierEH_htpyEquiv_of_mk_eq k n w w' h)).trans (rouquierEH_htpyEquiv_rouquierModel w')

end Soergel
