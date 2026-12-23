import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Canon.Published3.Surface.CornerPoint

/-!
# The marked point at a corner of a face

In a compact Hausdorff surface with finitely many marked points a face tends to exactly one marked
point at each of its corners.  The proofs take this point; officially it is given by the relation
`Published3.IsCornerPoint`.
-/

namespace Published3.Links.CornerPoint

/-- **The marked point at a corner.**  In a compact Hausdorff surface a point is the marked point at
a corner of a face exactly when it is the point that the proofs take there. -/
theorem isCornerPoint_iff {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {P : Finset K} {F E : Type*} (T : Surface.IdealTriangulation ↥((P : Set K)ᶜ) F E) (f : F)
    (k : Fin 3) (p : K) :
    Published3.IsCornerPoint T f k p ↔
      (GarsideBaxter.DonaldsonThomas.cornerPoint T (f, k) : K) = p :=
  GarsideBaxter.DonaldsonThomas.cornerTendsto_iff T

end Published3.Links.CornerPoint
