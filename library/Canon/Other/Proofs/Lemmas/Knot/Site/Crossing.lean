import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Site.Model

/-!
# Sites drawn as crossings

A configuration is drawn as crossings when the link is in general position, the two strands of
each site cross once in the projection, with one sign for all sites, the caps of each site have
embedded shadows, and over the shadows of strands and caps of a site lies nothing else of the
link or of another site. The surgery at a site then is the oriented smoothing of its crossing.
-/

noncomputable section

open Set Metric

namespace Canon

namespace BandConfiguration

variable {X : Link} {ι : Type*} (C : BandConfiguration X ι)

/-- The shadow of a point of the model of a site once it is placed. -/
def siteShadow (i : ι) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((C.place i).toFun 1 p 0, (C.place i).toFun 1 p 1)

/-- The part of the plane under the strands and the caps of a site. -/
def siteTrace (i : ι) : Set (ℝ × ℝ) := C.siteShadow i '' (siteStrands ∪ siteCaps)

/-- The sites are drawn as crossings of sign `s`: the strand at `x = 1` goes over the other, the
two cross at the middle only, and the caps are drawn embedded, away from the rest of the link. -/
structure IsCrossingConfiguration (s : Bool) : Prop where
  generic : X.IsGeneric
  column : ∀ i, ∀ x ∈ X.image, ((x 0, x 1) : ℝ × ℝ) ∈ C.siteTrace i → x ∈ C.site i
  disjoint_trace : Pairwise fun i j => Disjoint (C.siteTrace i) (C.siteTrace j)
  injOn_caps : ∀ i, InjOn (C.siteShadow i) siteCaps
  immersed_caps : ∀ i, ∀ p ∈ siteCaps, fderiv ℝ (C.siteShadow i) p (siteField p) ≠ 0
  crossing : ∀ i, C.siteShadow i (EuclideanSpace.single 0 1) =
    C.siteShadow i (EuclideanSpace.single 0 (-1))
  higher : ∀ i, (C.place i).toFun 1 (EuclideanSpace.single 0 (-1)) 2 <
    (C.place i).toFun 1 (EuclideanSpace.single 0 1) 2
  sign : ∀ i, (s = true ↔ 0 < Link.planeCross
    (fderiv ℝ (C.siteShadow i) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
    (fderiv ℝ (C.siteShadow i) (EuclideanSpace.single 0 (-1)) (-EuclideanSpace.single 1 1)))
  eq_or_middle : ∀ i, ∀ p ∈ siteStrands, ∀ q ∈ siteStrands,
    C.siteShadow i p = C.siteShadow i q → p = q ∨ p 1 = 0 ∧ q 1 = 0

end BandConfiguration

end Canon
