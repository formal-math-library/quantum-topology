import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts

/-!
# The degrees of the root vectors of a braiding of Cartan type

The proof of finite generation for pointed Hopf algebras records the root of each letter of a
longest word by its coefficients on the simple roots, as natural numbers. They are the coefficients
of the official root of the letter.

## Main results

* `Published3.Links.PointedRoots.rootDeg_eq_wordRoot`: the coefficients agree.
-/

namespace Published3.Links.PointedRoots

open GarsideBaxter.FiniteGeneration.Pointed

/-- **The root of a letter.** For each position `r` of the longest word of a braiding of finite
Cartan type, the degree of the root vector in the letter `a` is the coefficient of the simple root
`a` in the official root of that position. -/
theorem rootDeg_eq_wordRoot {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    {q : ι → ι → k} (T : CartanTypeDatum q) (r : Fin T.w.length) (a : ι) :
    (T.rootDeg r a : ℤ) = T.C.wordRoot T.w r a :=
  Int.toNat_of_nonneg
    (QuantumGroup.CartanDatum.IsReducedWord.wordRoot_nonneg T.C T.longest.1 r a)

end Published3.Links.PointedRoots
