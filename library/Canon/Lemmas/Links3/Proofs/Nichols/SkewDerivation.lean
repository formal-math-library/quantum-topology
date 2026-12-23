import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Derivation
import Canon.Published3.Nichols.SkewDerivation

/-!
# Skew derivations of the free algebra

The skew derivations that the proofs on Nichols algebras use are the official ones, for a braiding
matrix whose entries are units.

## Main results

* `rightD_eq`, `leftD_eq`: the right and the left skew derivations agree.
-/

namespace Published3.Links.SkewDerivation

open Nichols

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ) (i : I)

/-- **The right skew derivations agree.** -/
theorem rightD_eq : GarsideBaxter.FiniteGeneration.Pointed.rightD (fun i j => (q i j : k)) i =
    rightDerivation q i := by
  simp [GarsideBaxter.FiniteGeneration.Pointed.rightD,
    GarsideBaxter.FiniteGeneration.Pointed.rightHom, rightDerivation, rescale, eq_comm]

/-- **The left skew derivations agree.** -/
theorem leftD_eq : GarsideBaxter.FiniteGeneration.Pointed.leftD (fun i j => (q i j : k)) i =
    leftDerivation q i := by
  simp [GarsideBaxter.FiniteGeneration.Pointed.leftD,
    GarsideBaxter.FiniteGeneration.Pointed.leftHom, leftDerivation, rescale, eq_comm]

end Published3.Links.SkewDerivation
