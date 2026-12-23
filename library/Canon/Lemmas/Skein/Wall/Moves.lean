/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Stated
import Canon.Skein.TangleLift

/-!
# Moves of stated tangles relative to a wall

Let `c` be a curve in the interior of a surface `S`, for instance an ideal arc along which `S` is
cut, and `c × ℝ` the *wall* over it in the thickened surface.  The stated tangles that can be cut
along the wall are those which are vertically transverse to `c`
(`Skein.StatedTangle.IsVerticallyTransverse`).  Two such tangles that are isotopic need not be
isotopic through such tangles: a strand may be pushed through the wall, and two crossings of the
wall may exchange their heights.  This file defines these moves, by standard pictures in a chart
of `S` in which `c` is a coordinate line, and the pictures of the relations of the stated skein
module that do not touch the wall.

## Main definitions

* `Skein.wallDisc`, `Skein.wallBall`, `Skein.IsOrientedWallDisc o c ψ`: the standard square, the
  standard box, and the oriented charts of `S` in which `c` is the line `x₀ = 0`.
* `Skein.wallStrand`, `Skein.wallFinger`, `Skein.wallStrands`, `Skein.wallStrandsExchanged`: the
  standard pictures.
* `Skein.StatedTangle.IsWallTransverse c T`: `T` has a parametrisation which crosses `c × ℝ`
  vertically and transversally, with distinct heights over each connected component of `c`.
* `Skein.StatedTangle.IsWallIsotopic c T T'`: an isotopy through tangles transverse to `c`.
* `Skein.StatedTangle.IsWallCupMove o c T T'`: `T'` is `T` with a finger pushed through the wall.
* `Skein.StatedTangle.IsWallHeightExchange o c T T'`: two consecutive crossings of the wall
  exchange their heights.
* `Skein.StatedTangle.IsSkeinTripleOff`, `Skein.StatedTangle.IsTrivialLoopUnionOff`,
  `Skein.StatedTangle.IsTrivialArcUnionOff`, `Skein.StatedTangle.IsStateExchangeOff`: the pictures
  of the defining relations of the stated skein module whose ball or half-ball does not meet the
  wall.

Heights are compared on one connected component of `c` only.  For a disconnected `c` the heights
of crossings of different components are independent: two strands far from each other, one
through each component, exchange their heights by an isotopy which no chart of the wall sees.

## Main results

* `Skein.StatedTangle.isWallTransverse_iff`: for a connected `c`, transversality to the wall is
  vertical transversality to `c`.
* `Skein.StatedTangle.IsWallIsotopic.isWallTransverse_left`, `isWallTransverse_right`: the two
  ends of a wall isotopy are transverse to the wall.
* `Skein.StatedTangle.IsSkeinTripleOff.isSkeinTriple` and its three companions: a picture off the
  wall is a picture.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The standard square of the plane: both coordinates in `[-3, 3]`. -/
abbrev wallDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ k, |x k| ≤ 3}

/-- The standard box of the thickened plane: the points over the standard square with height in
`[-3, 3]`. -/
abbrev wallBall : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  wallDisc ×ˢ Icc (-3) 3

/-- The map `ψ` from the plane to the oriented surface `S` is an orientation-preserving chart of
`S` in which the curve `c` is the line `x₀ = 0`: it is smooth, at every point its differential is
a linear isomorphism carrying the standard orientation of the plane to the orientation of `S`, it
is injective on the standard square, and a point of the plane goes to `c` exactly when its
coordinate `x₀` vanishes.  The last condition is asked on the whole plane, not only on the
standard square: the two closed half-planes `x₀ ≤ 0` and `x₀ ≥ 0` are then charts at the
boundary of the two sides of `c`, for the surface cut along `c`. -/
def IsOrientedWallDisc (o : Manifold.Orientation I S) (c : Set S)
    (ψ : EuclideanSpace ℝ (Fin 2) → S) : Prop :=
  ContMDiff (𝓡 2) I ∞ ψ ∧ (Manifold.Orientation.euclidean 2).Preserves o ψ ∧
    InjOn ψ wallDisc ∧ ∀ x, (ψ x ∈ c ↔ x 0 = 0)

/-- The standard strand beside the wall `x₀ = 0`: the vertical ribbon of half-width `1/4` over
the line `x₀ = -1`, its middle line at height `ε x₁ / 2`. -/
abbrev wallStrand (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 0 = -1 ∧ |p.2 - ε * p.1 1 / 2| ≤ 1 / 4}

/-- The standard finger through the wall `x₀ = 0`: the vertical ribbon of half-width `1/4` over
the curve `x₀ = 2 * smoothTransition (1 - x₁²) - 1`, its middle line at height `ε x₁ / 2`.  The
curve is the line `x₀ = -1` where `x₁² ≥ 1`, reaches `x₀ = 1` at `x₁ = 0`, and crosses the wall
twice, transversally, at `x₁ = ± 1/√2`, where the middle line is at the heights `± ε / (2 √2)`:
the two crossings have disjoint ranges of heights, inside `[-1, 1]`. -/
abbrev wallFinger (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 0 = 2 * Real.smoothTransition (1 - p.1 1 * p.1 1) - 1 ∧
    |p.2 - ε * p.1 1 / 2| ≤ 1 / 4}

/-- Two standard strands through the wall `x₀ = 0`: the vertical ribbons of half-width `1/4` over
the lines `x₁ = 1` and `x₁ = -1`, at the heights `1/2` and `-1/2`. -/
abbrev wallStrands : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 = 1 ∧ |p.2 - 1 / 2| ≤ 1 / 4} ∪ {p | p.1 1 = -1 ∧ |p.2 + 1 / 2| ≤ 1 / 4}

/-- The two standard strands through the wall with their heights exchanged on the wall: over the
line `x₁ = 1` the middle line is at height `1/2 - smoothTransition (1 - x₀²)`, over the line
`x₁ = -1` at the opposite height.  They agree with `Skein.wallStrands` where `x₀² ≥ 1`, and on
the wall `x₀ = 0` the heights are `-1/2` and `1/2`. -/
abbrev wallStrandsExchanged : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 = 1 ∧ |p.2 - (1 / 2 - Real.smoothTransition (1 - p.1 0 * p.1 0))| ≤ 1 / 4} ∪
    {p | p.1 1 = -1 ∧ |p.2 + (1 / 2 - Real.smoothTransition (1 - p.1 0 * p.1 0))| ≤ 1 / 4}

namespace StatedTangle

/-- The stated tangle `T` is *transverse to the wall* over the curve `c`: it has a
parametrisation by bands, as in `Skein.IsTangleParam`, which crosses `c × ℝ` vertically and
transversally (`Skein.IsVerticalCrossing`) at all its points over `c`, and two different points
of `T` over one connected component of `c` have different heights.  One parametrisation serves
all the components of `c`: the side of a band which is the upper one is the same at all its
crossings of the wall.  Heights are compared on one component only.  For a connected `c`, such as
an ideal arc, this is vertical transversality to `c` (`Skein.StatedTangle.isWallTransverse_iff`).

Vertical transversality to each component of `c` separately is weaker, and does not suffice to
cut a tangle along the wall: a closed band may cross one component of `c` with one of its sides
up and another component with the other side up, each crossing being vertical, and then the
pieces between the two components are not bands with ends run through upwards. -/
def IsWallTransverse (c : Set S) (T : StatedSurfaceTangle I S) : Prop :=
  ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ),
    IsTangleParam I (I.boundary S) cl a ∧ T.1 = (bandSystemSet cl a, bandEnds a σ) ∧
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c → IsVerticalCrossing I c (cl i) p) ∧
    (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c → IsVerticalCrossing I c (a j) p) ∧
    ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ c → q.1 ∈ c →
      connectedComponentIn c p.1 = connectedComponentIn c q.1 → p.2 = q.2 → p = q

omit [FiniteDimensional ℝ E] in
/-- For a connected curve, transversality to the wall is vertical transversality to the curve. -/
theorem isWallTransverse_iff {c : Set S} (hc : IsPreconnected c)
    (T : StatedSurfaceTangle I S) : T.IsWallTransverse c ↔ T.IsVerticallyTransverse c := by
  constructor
  · rintro ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, h₃⟩
    refine ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, fun p hp q hq hpc hqc h => ?_⟩
    exact h₃ p hp q hq hpc hqc
      ((hc.connectedComponentIn hpc).trans (hc.connectedComponentIn hqc).symm) h
  · rintro ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, h₃⟩
    exact ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, fun p hp q hq hpc hqc _ h => h₃ p hp q hq hpc hqc h⟩

/-- **Wall isotopy.**  The stated tangles `T` and `T'` of `S` are joined by an isotopy through
stated tangles that are transverse to the wall over `c`: a smooth family of parametrisations by
bands which, for every `u ∈ [0, 1]`, is a tangle, crosses `c × ℝ` vertically and transversally,
and has distinct heights over each connected component of `c`; the ends keep their states. -/
def IsWallIsotopic (c : Set S) (T T' : StatedSurfaceTangle I S) : Prop :=
  ∃ (n m : ℕ) (cl : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (σ : Fin m → Bool → ℤˣ),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) cl a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (cl u) (a u) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl u i p).1 ∈ c →
        IsVerticalCrossing I c (cl u i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (a u j p).1 ∈ c → IsVerticalCrossing I c (a u j) p) ∧
      ∀ p ∈ bandSystemSet (cl u) (a u), ∀ q ∈ bandSystemSet (cl u) (a u),
        p.1 ∈ c → q.1 ∈ c → connectedComponentIn c p.1 = connectedComponentIn c q.1 →
        p.2 = q.2 → p = q) ∧
    T.1 = (bandSystemSet (cl 0) (a 0), bandEnds (a 0) σ) ∧
    T'.1 = (bandSystemSet (cl 1) (a 1), bandEnds (a 1) σ)

omit [FiniteDimensional ℝ E] in
/-- The first tangle of a wall isotopy is transverse to the wall. -/
theorem IsWallIsotopic.isWallTransverse_left {c : Set S} {T T' : StatedSurfaceTangle I S}
    (h : IsWallIsotopic c T T') : T.IsWallTransverse c := by
  obtain ⟨n, m, cl, a, σ, -, hu, hT, -⟩ := h
  obtain ⟨hp, h₁, h₂, h₃⟩ := hu 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨n, m, cl 0, a 0, σ, hp, hT, h₁, h₂, ?_⟩
  rw [hT]
  exact h₃

omit [FiniteDimensional ℝ E] in
/-- The last tangle of a wall isotopy is transverse to the wall. -/
theorem IsWallIsotopic.isWallTransverse_right {c : Set S} {T T' : StatedSurfaceTangle I S}
    (h : IsWallIsotopic c T T') : T'.IsWallTransverse c := by
  obtain ⟨n, m, cl, a, σ, -, hu, -, hT'⟩ := h
  obtain ⟨hp, h₁, h₂, h₃⟩ := hu 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨n, m, cl 1, a 1, σ, hp, hT', h₁, h₂, ?_⟩
  rw [hT']
  exact h₃

/-- **Cup move through the wall.**  The stated tangle `T'` is the stated tangle `T` with a finger
pushed through the wall over `c`: there are an oriented chart `ψ` of `S` in which `c` is the line
`x₀ = 0`, a smooth change of heights `f` and a sign `ε = ± 1` such that inside the image under
`ψ × f` of the standard box `T` is the image of the standard strand beside the wall and `T'` the
image of the standard finger through the wall, both of slope `ε`; the two tangles coincide
outside the box and have the same states; and no point of `T` over the connected component of
`c` through the chart has its height in `f '' [-1, 1]`, so that the two new crossings of `T'`
with the wall are consecutive in the order of the heights on that component. -/
def IsWallCupMove (o : Manifold.Orientation I S) (c : Set S)
    (T T' : StatedSurfaceTangle I S) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ) (ε : ℝ),
    IsOrientedWallDisc o c ψ ∧ IsHeightChange f ∧ (ε = 1 ∨ ε = -1) ∧
    T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallStrand ε ∩ wallBall) ∧
    T'.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallFinger ε ∩ wallBall) ∧
    T.1.1 \ Prod.map ψ f '' wallBall = T'.1.1 \ Prod.map ψ f '' wallBall ∧
    T.1.2 = T'.1.2 ∧
    ∀ p ∈ T.1.1, p.1 ∈ connectedComponentIn c (ψ 0) → p.2 ∉ f '' Icc (-1) 1

/-- **Height exchange on the wall.**  The stated tangle `T'` is the stated tangle `T` with the
heights of two consecutive crossings of the wall over `c` exchanged: there are an oriented chart
`ψ` of `S` in which `c` is the line `x₀ = 0` and a smooth change of heights `f` such that inside
the image under `ψ × f` of the standard box `T` is the image of the two standard strands through
the wall and `T'` the image of the same strands with their heights exchanged on the wall; the
two tangles coincide outside the box and have the same states; and no other point of `T` over
the connected component of `c` through the chart has its height in `f '' [-1, 1]`, so that the
two crossings are consecutive in the order of the heights on that component. -/
def IsWallHeightExchange (o : Manifold.Orientation I S) (c : Set S)
    (T T' : StatedSurfaceTangle I S) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ),
    IsOrientedWallDisc o c ψ ∧ IsHeightChange f ∧
    T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallStrands ∩ wallBall) ∧
    T'.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallStrandsExchanged ∩ wallBall) ∧
    T.1.1 \ Prod.map ψ f '' wallBall = T'.1.1 \ Prod.map ψ f '' wallBall ∧
    T.1.2 = T'.1.2 ∧
    ∀ p ∈ T.1.1 \ Prod.map ψ f '' wallBall, p.1 ∈ connectedComponentIn c (ψ 0) →
      p.2 ∉ f '' Icc (-1) 1

variable {L : Type*}

/-- A skein triple *off the wall* over `c`: the stated boundary tangles `Tp`, `TA`, `TB` form a
skein triple (`Skein.StatedTangle.IsSkeinTriple`) by an oriented coordinate ball the image of
whose standard ball does not meet `c × ℝ`, and the parametrisation of `Tp` of which the two
ribbons of the crossing are lengthwise pieces crosses `c × ℝ` vertically and transversally
(`Skein.IsVerticalCrossing`): the crossing and the wall are seen in one parametrisation. -/
def IsSkeinTripleOff (o : Manifold.Orientation I S) (c : Set S) {X : Set S}
    (Tp TA TB : StatedTangle I X L) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    Disjoint (φ '' standardBall) (Prod.fst ⁻¹' c) ∧
    (∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X cl a ∧ Tp.1.1 = bandSystemSet cl a ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c →
        IsVerticalCrossing I c (cl i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c → IsVerticalCrossing I c (a j) p) ∧
      (IsCrossStrip cl φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip cl φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
    Tp.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
    TA.1.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
    TB.1.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
    Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall ∧
    Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall ∧
    Tp.1.2 = TA.1.2 ∧ Tp.1.2 = TB.1.2

/-- A skein triple off the wall is a skein triple. -/
theorem IsSkeinTripleOff.isSkeinTriple {o : Manifold.Orientation I S} {c : Set S} {X : Set S}
    {Tp TA TB : StatedTangle I X L} (h : IsSkeinTripleOff o c Tp TA TB) :
    IsSkeinTriple o Tp TA TB := by
  obtain ⟨φ, hφ, -, ⟨n, m, cl, a, hp, hT, -, -, ho, hu⟩, h⟩ := h
  exact ⟨φ, hφ, ⟨n, m, cl, a, hp, hT, ho, hu⟩, h⟩

/-- A union with a trivial loop *off the wall* over `c`: the stated boundary tangle `T'` is the
union of `T` and a trivial loop (`Skein.StatedTangle.IsTrivialLoopUnion`) by an oriented
coordinate ball the image of whose standard ball does not meet `c × ℝ`. -/
def IsTrivialLoopUnionOff (o : Manifold.Orientation I S) (c : Set S) {X : Set S}
    (T T' : StatedTangle I X L) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    Disjoint (φ '' standardBall) (Prod.fst ⁻¹' c) ∧
    Disjoint (φ '' standardBall) T.1.1 ∧
    T'.1.1 = T.1.1 ∪ φ '' standardAnnulus ∧ T'.1.2 = T.1.2

/-- A union with a trivial loop off the wall is a union with a trivial loop. -/
theorem IsTrivialLoopUnionOff.isTrivialLoopUnion {o : Manifold.Orientation I S} {c : Set S}
    {X : Set S} {T T' : StatedTangle I X L} (h : IsTrivialLoopUnionOff o c T T') :
    IsTrivialLoopUnion o T T' := by
  obtain ⟨φ, hφ, -, h⟩ := h
  exact ⟨φ, hφ, h⟩

/-- A union with a trivial arc at the boundary *off the wall* over `c`: the stated tangle `T'` is
the union of `T` and a trivial arc with the labels `μ`, `ν`
(`Skein.StatedTangle.IsTrivialArcUnion`) by a chart at the boundary and a change of heights for
which the image of the standard half-ball does not meet `c × ℝ`. -/
def IsTrivialArcUnionOff (o : Manifold.Orientation I S) (c : Set S) (μ ν : L)
    (T T' : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' c) ∧
    Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1 ∧
    NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
    T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc ∧
    T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν

omit [FiniteDimensional ℝ E] in
/-- A union with a trivial arc off the wall is a union with a trivial arc. -/
theorem IsTrivialArcUnionOff.isTrivialArcUnion {o : Manifold.Orientation I S} {c : Set S}
    {μ ν : L} {T T' : StatedTangle I (I.boundary S) L} (h : IsTrivialArcUnionOff o c μ ν T T') :
    IsTrivialArcUnion o μ ν T T' := by
  obtain ⟨ψ, f, hψ, hf, -, h⟩ := h
  exact ⟨ψ, f, hψ, hf, h⟩

/-- An exchange of states at the boundary *off the wall* over `c`: the stated tangles `T₁`, `T₂`,
`T₃` are related by an exchange of the labels `μ`, `ν` (`Skein.StatedTangle.IsStateExchange`) by
a chart at the boundary and a change of heights for which the image of the standard half-ball
does not meet `c × ℝ`. -/
def IsStateExchangeOff (o : Manifold.Orientation I S) (c : Set S) (μ ν : L)
    (T₁ T₂ T₃ : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' c) ∧
    T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
    T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
    T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T₃.1.1 \ Prod.map ψ f '' standardHalfBall ∧
    T₂.1.1 = T₁.1.1 ∧
    NoEndBetween I T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
    T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
    T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ

omit [FiniteDimensional ℝ E] in
/-- An exchange of states off the wall is an exchange of states. -/
theorem IsStateExchangeOff.isStateExchange {o : Manifold.Orientation I S} {c : Set S}
    {μ ν : L} {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L}
    (h : IsStateExchangeOff o c μ ν T₁ T₂ T₃) : IsStateExchange o μ ν T₁ T₂ T₃ := by
  obtain ⟨ψ, f, hψ, hf, -, h⟩ := h
  exact ⟨ψ, f, hψ, hf, h⟩

end StatedTangle

end Skein
