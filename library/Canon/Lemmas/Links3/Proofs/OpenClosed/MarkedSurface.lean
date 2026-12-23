import Canon.Lemmas.OpenClosedTFT.Marked.WordUnique

/-!
# Equivalence of marked surfaces

The proofs on open-closed cobordisms use compact oriented surfaces with marked circles and intervals
in the boundary. A cobordism with parametrised pieces of its two ends is such a surface, and two
cobordisms with the same ends are equivalent in the official sense `OpenClosedBordism.Equiv` exactly
when their marked surfaces are.
-/

namespace Published3.Links

open OpenClosedTFT

/-- **Equivalent cobordisms.** Let the ends `X` and `Y` be cut into parametrised circles and
intervals. Two open-closed cobordisms from `X` to `Y` are equivalent exactly when the surfaces
marked by these pieces are equivalent. -/
theorem openClosedBordism_equiv_agreement {X Y : CompactOrientedCurve} {γ α γ' α' : Type}
    (P : CurvePieces X.orientation γ α) (Q : CurvePieces (-Y.orientation) γ' α')
    (W W' : OpenClosedBordism X Y) :
    W.Equiv W' ↔
      (MarkedSurface.ofBordism W P Q).Equiv (MarkedSurface.ofBordism W' P Q) :=
  ⟨MarkedSurface.ofBordism_equiv P Q, MarkedSurface.equiv_of_ofBordism⟩

end Published3.Links
