import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Datum
import Canon.Published3.Nichols.TwistEquivalence

/-!
# Braidings with the same diagram

`GarsideBaxter.FiniteGeneration.Pointed.HasSameDiagram f g` says that two matrices of scalars have
the same diagonal and the same products of opposite entries.  For the matrices of two braidings of
diagonal type, whose entries are not zero, this is twist-equivalence.

## Main results

* `Published3.Links.SameDiagram.hasSameDiagram_iff`
-/

namespace Published3.Links.SameDiagram

open GarsideBaxter.FiniteGeneration.Pointed (HasSameDiagram)

/-- **Twist-equivalence.** The matrices of two braidings of diagonal type have the same diagonal and
edges if and only if the braidings are twist-equivalent. -/
theorem hasSameDiagram_iff {I k : Type*} [Field k] (q q' : I → I → kˣ) :
    HasSameDiagram (fun i j => (q i j : k)) (fun i j => (q' i j : k)) ↔
      Nichols.IsTwistEquivalent q q' := by
  simp [HasSameDiagram, Nichols.IsTwistEquivalent, Units.ext_iff]

end Published3.Links.SameDiagram
