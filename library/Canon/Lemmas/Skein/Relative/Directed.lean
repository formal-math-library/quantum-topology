/-
Links and skein modules of directed bands, whatever their contact with the boundary.
-/
import Canon.Skein.Relative

/-!
# Links of directed bands

The systems of bands of `Skein.IsRelLinkParam`: their rectangles respect the directions of the
framed points, and may be tangent to the boundary of the region in their ends.  The relative framed
links of `Skein.IsDirectedRelLink` are those whose rectangles are transverse to the boundary.  This
file has the links, isotopies, skein triples, slides and the skein module of the wider systems, with
which the lemmas on relative framed links work.

## Main definitions

* `Skein.Directed.IsRelLink I N ξ L`: the set `L` is swept out by directed bands.
* `Skein.Directed.RelSkeinModule o N ξ R A`: the Kauffman bracket skein module of these sets.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Directed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The subset `L` of `W` is a *relative framed link* in the region `N` with the framed points
`ξ`: a union of finitely many pairwise disjoint bands, each a smoothly embedded closed annulus in
the interior of `N` or a smoothly embedded rectangle that meets the boundary of `N` exactly in
its two ends, such that the ends of the rectangles are exactly the framed points.  See
`Skein.IsRelLinkParam` for the conditions on the bands.  With no framed points, `L` is a framed
link in the interior of `N`.

Each framed point has a direction, like the two parametrised arcs to which Przytycki and Sikora
attach their special framed arcs (with the first arc reversed those are the bands used here).
Every system of bands that meet the intervals either way round is a link for some choice of
directions, and the skein relations keep the directions.  On two intervals in the boundary of a
thickened surface the two choices give the two parities of half twists, and flat bands represent
one parity only. -/
def IsRelLink [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (L : Set W) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
    IsRelLinkParam I N ξ b a ∧ L = bandSet b ∪ arcSet a

/-- The relative framed link `L`, in the region `N` with the framed points `ξ`, is a *framing* of
the system of curves `K`: for some parametrisation of the bands of `L`, the set `K` is the union
of the centre lines of the bands, the circles `b i (s, 0)` and the arcs `a j (s, 0)` with
`0 ≤ s ≤ 1`.  The arcs of `K` end at the centres of the framed points. -/
def IsRelFramingOf [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (L K : Set W) : Prop :=
  IsRelLink I N ξ L ∧
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
    IsRelLinkParam I N ξ b a ∧ L = bandSet b ∪ arcSet a ∧
    K = {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x}

/-- Two relative framed links `L` and `L'` in the region `N` with the framed points `ξ` are
joined by an isotopy of bands: there is a family of parametrised bands, depending smoothly on a
real parameter `u` jointly with the variables of the bands, which parametrises a relative framed
link with the framed points `ξ` for every `u` in `[0, 1]`, the link `L` for `u = 0` and the link
`L'` for `u = 1`.  The ends of the rectangles stay on the framed points throughout. -/
def RelBandIsotopic [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (L L' : Set W) : Prop :=
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1)

/-- The type of relative framed links in the region `N` with the framed points `ξ`. -/
abbrev RelLink [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) :
    Type _ :=
  {L : Set W // IsRelLink I N ξ L}

/-- Two relative framed links in the region `N` with the framed points `ξ` are *isotopic*: they
are joined by a finite chain of relative framed links with the framed points `ξ` in which each
link and the next are joined, in one direction or the other, by an isotopy of bands
(`Skein.RelBandIsotopic`): a smooth one-parameter family of relative framed links, the ends of
whose rectangles stay on the framed points.  The links of the family are relative framed links
in the sense of `Skein.IsRelLink`, so their bands respect the directions of the framed points
throughout.  An ambient isotopy of `W` that carries the region onto itself and fixes every point
of its boundary moves each relative framed link through such a family.  The manifold `W` may have
any dimension; the source's case is dimension three. -/
def RelIsotopic [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) :
    RelLink I N ξ → RelLink I N ξ → Prop :=
  Relation.EqvGen fun L L' => RelBandIsotopic I N ξ L.1 L'.1

/-- The set of isotopy classes of relative framed links in the region `N` with the framed points
`ξ`: the quotient of the type of relative framed links by isotopy (`Skein.RelIsotopic`). -/
abbrev RelLinkClass [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W) :
    Type _ :=
  Quot (RelIsotopic I N ξ)

variable {I} [IsManifold I ∞ W]

/-- The relative framed links `Lp`, `L0`, `Li` in the region `N` of the oriented manifold `W`,
with the framed points `ξ`, are *skein related*, a skein triple `(L₊, L₀, L∞)`: they are the same
outside a small closed ball in the interior of `N`, and an orientation preserving coordinate map
`φ` carries the standard pictures in a cube of Euclidean 3-space onto their parts in this ball.
The pictures are a crossing of two flat bands, whose upper band runs along the first axis when
seen from positive third coordinate, and its two smoothings: `L₀` joins each end of the upper
band to the end of the lower band that comes next clockwise, `L∞` to the one that comes next
anticlockwise.  The two bands of the crossing are fragments of the link `Lp`: each is a lengthwise
piece of one of its bands, closed or not, with cross-sections going to cross-sections, so that
`Lp` itself crosses in the ball and not a finger pushed out from the side of one of its bands.

All three are relative framed links in the sense of `Skein.IsRelLink`: rectangles respect the
directions of the framed points, and closed bands are annuli, a curve whose regular neighbourhood
is a Möbius band being framed with a half twist.  An oriented coordinate ball exists only in
dimension three, so there are no skein triples in other dimensions. -/
def IsRelSkeinTriple [T2Space W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (Lp L0 Li : Set W) : Prop :=
  IsRelLink I N ξ L0 ∧ IsRelLink I N ξ Li ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- The relative framed link `L'` is the disjoint union of the relative framed link `L` and a
trivial framed knot: there is an oriented coordinate ball `φ` of `W` whose image lies in the
interior of the region `N` and misses `L`, and `L'` is the union of `L` and the image of the
standard flat annulus. -/
def IsRelTrivialUnion [T2Space W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (L L' : Set W) : Prop :=
  IsRelLink I N ξ L ∧ IsRelLink I N ξ L' ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    Disjoint (φ '' standardBall) L ∧ L' = L ∪ φ '' standardAnnulus

/-- The relative framed link `L'` is obtained from the relative framed link `L` of the region `N`
by *sliding an arc over the 2-handle* `h`, which is attached to `N` along `γ`: there are a cocore
of the handle and a family of parametrised relative framed links of `N ∪ h`, smooth in the time
`u` in `[0, 1]`, with every end held on its framed point, such that

* the family starts at `L` and finishes at `L'`, both of which lie in `N`;
* it is supported in a small neighbourhood `U` of the handle (`Skein.IsHandleNhd`) whose closure
  misses the framed points: outside `U` the link is the same at all times, in particular `L` and
  `L'` agree there;
* the centre lines meet the cocore at one moment `u₀` only, and then in one point only;
* there the centre line of one band, closed or not, crosses the cocore transversely
  (`Skein.CrossesCocoreAt`).

The relation does not use the orientation of `W`; it is an argument as for the skein module. -/
def IsArcSlide [T2Space W] (_o : Manifold.Orientation I W) (N h γ : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (L L' : Set W) : Prop :=
  IsTwoHandleAttachment I N h γ (N ∪ h) ∧ IsRelLink I N ξ L ∧ IsRelLink I N ξ L' ∧
  ∃ η : EuclideanSpace ℝ (Fin 3) → W, IsHandleParam I N h γ η ∧
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I (N ∪ h) ξ (b u) (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1) ∧
    (∃ U : Set W, IsHandleNhd I η U ∧ (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ closure U) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (bandSet (b u) ∪ arcSet (a u)) \ U = L \ U) ∧
    ∃ u₀ ∈ Ioo (0 : ℝ) 1,
      (∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ →
        Disjoint (relCoreSet (b u) (a u)) (η '' standardCocore)) ∧
      (∃ x, relCoreSet (b u₀) (a u₀) ∩ η '' standardCocore = {x}) ∧
      ((∃ i s, CrossesCocoreAt I η (fun q => b q.1 i (q.2, 0)) (u₀, s)) ∨
        ∃ j, ∃ s ∈ Ioo (0 : ℝ) 1, CrossesCocoreAt I η (fun q => a q.1 j (q.2, 0)) (u₀, s))

/-- The generators of the submodule of skein relations in the free module on isotopy classes of
relative framed links: the elements `L₊ - A L₀ - A⁻¹ L∞` for skein triples, and the elements
`L ⊔ O + (A² + A⁻²) L` for a relative framed link `L` and its union `L ⊔ O` with a trivial framed
knot. -/
def relSkeinRelators [T2Space W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) : Set (RelLinkClass I N ξ →₀ R) :=
  {x | ∃ Lp L0 Li : RelLink I N ξ, IsRelSkeinTriple o N ξ Lp.1 L0.1 Li.1 ∧
      x = Finsupp.single (Quot.mk _ Lp) 1 - (A : R) • Finsupp.single (Quot.mk _ L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ Li) 1} ∪
    {x | ∃ L L' : RelLink I N ξ, IsRelTrivialUnion o N ξ L.1 L'.1 ∧
      x = Finsupp.single (Quot.mk _ L') 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Finsupp.single (Quot.mk _ L) 1}

set_option backward.inferInstanceAs.wrap false in
/-- The relative Kauffman bracket skein module of the region `N` of the oriented manifold `W`
with the framed points `ξ` on its boundary, over the commutative ring `R` at the unit `A`: the
free `R`-module on the isotopy classes of relative framed links, divided by the submodule
generated by the skein expressions `L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple of relative
framed links, and `L ⊔ O + (A² + A⁻²) L`, one for each relative framed link `L` and each union of
`L` with a trivial framed knot.

The framed points have directions, which the bands of the links respect (`Skein.IsRelLink`).  When
`N` is all of `W` and there are two framed points, the skein module of all systems of bands that end
in the two intervals, run through either way at each of them, is the product of the modules for the
two choices of directions (`Skein.EitherWay.exists_linearEquiv_prod`). -/
def RelSkeinModule [T2Space W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  (RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (relSkeinRelators o N ξ R A)
deriving AddCommGroup, Module R

namespace RelSkeinModule

variable [T2Space W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The class of the subset `L` of `W` in the relative Kauffman bracket skein module: the class
of the relative framed link `L` when `L` is one, and `0` for every other subset. -/
def mk (L : Set W) : RelSkeinModule o N ξ R A :=
  if h : IsRelLink I N ξ L then Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, h⟩) 1)
  else 0

end RelSkeinModule

end Skein.Directed
