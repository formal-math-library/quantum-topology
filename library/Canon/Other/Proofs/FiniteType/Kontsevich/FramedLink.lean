import Canon.Other.Proofs.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.FiniteType.LinkDeframing
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul
import Canon.Other.Proofs.Knot.Framed.FramingNumber

/-!
# The framed and the modified Kontsevich integral of links

The universal Vassiliev–Kontsevich invariant of an oriented framed link is obtained from the
preliminary integral: each component takes one factor `ν`, the inverse of the integral of the
hump, for each maximum of the height, the result is deframed, and each component takes the
exponential of half its framing number times the one-chord diagram `Θ`. The modified invariant
takes one more `ν` on each component.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

/-- A series of framed diagrams on the circle acting on a series of framed diagrams on a skeleton
by connected sum at one component. -/
def CircleChordSeries.connectSumAt {R : Type*} [CommRing R] {X : Skeleton} (c : X.Component)
    (z : CircleChordSeries R) (Y : ∀ m, FramedChordSpace R X m) (m : ℕ) :
    FramedChordSpace R X m :=
  ∑ p ∈ (Finset.antidiagonal m).attach,
    FramedChordSpace.connectSumAt c (Finset.mem_antidiagonal.1 p.2) (Y p.1.1)
      (CircleChordSeries.component R p.1.2 z)

/-- The one-chord diagram `Θ` as a series, in degree one. -/
def thetaSeries : CircleChordSeries ℂ :=
  CircleChordSeries.mk (Pi.single 1 (FramedChordSpace.ofDiagram ℂ ChordDiagram.theta))

/-- The exponential of half of `w` times `Θ`. -/
def framingFactor (w : ℤ) : CircleChordSeries ℂ :=
  GradedCompletion.exp (((w : ℂ) / 2) • thetaSeries)
    (by simp [thetaSeries, CircleChordSeries.mk, map_smul])

end FiniteType

/-- A series `ν` acting on the `i`-th circle with exponent half the number of critical points
of the height on that component, that is the number of its maxima, for all components. -/
def Link.maximaCorrection (L : Link) (ν : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m :=
  (List.finRange L.numComponents).foldr
    (fun i => UnframedCircleSeries.connectSumAt (.inl i) (ν ^ (L.numCriticalPoints i / 2))) Y

namespace SpatialFramedLink

/-- A series of diagrams on the components of the framed link, each component taking the
connected sum with the series `z i`. -/
def actOnComponents (F : SpatialFramedLink) (z : Fin F.numComponents → CircleChordSeries ℂ)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m :=
  (List.finRange F.numComponents).foldr
    (fun i => CircleChordSeries.connectSumAt (.inl i) (z i)) Y

/-- `J` is the universal Vassiliev–Kontsevich invariant of the oriented framed link `F`, computed
on `F` itself, a Morse link: its preliminary integral with `ν` on each component once for each
maximum, deframed, times `exp (w Θ / 2)` on each component of framing number `w`, where `ν` is the
inverse of the integral of the hump.

-/
def IsFramedKontsevichIntegral (F : SpatialFramedLink)
    (J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) : Prop :=
  ∃ (Z : ∀ m, ChordSpace ℂ (Skeleton.circles F.numComponents) m)
    (H : ∀ m, ChordSpace ℂ Skeleton.circle m) (ν : UnframedCircleSeries ℂ),
    F.toLink.IsKontsevichIntegral Z ∧ hump.IsKontsevichIntegral H ∧
      ν * UnframedCircleSeries.mk H = 1 ∧
      J = F.actOnComponents (fun i => framingFactor (F.framingNumber i))
        fun m => ChordSpace.deframeOnComponents (F.toLink.maximaCorrection ν Z m)

/-- `J` is the modified invariant `Ž` of the oriented framed link `F`: the universal
Vassiliev–Kontsevich invariant with one more `ν` on each component, `ν` being the invariant of
the unknot with framing zero.

-/
def IsModifiedKontsevichIntegral (F : SpatialFramedLink)
    (J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) : Prop :=
  ∃ (J' : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m)
    (H : ∀ m, ChordSpace ℂ Skeleton.circle m) (ν : UnframedCircleSeries ℂ),
    F.IsFramedKontsevichIntegral J' ∧ hump.IsKontsevichIntegral H ∧
      ν * UnframedCircleSeries.mk H = 1 ∧ J = F.actOnComponents (fun _ => ν.deframe) J'

end SpatialFramedLink

end Canon
