/-
The relative Kauffman skein module of the cylinder: definitions of the proof that stacking makes
it an algebra.
-/
import Canon.Skein.RelativeKauffman
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# Stacking relative links of the cylinder: definitions

The framed points lie on the two lines `x = 0`, `y = ±1` of the lateral surface of the cylinder
`D² × I`, symmetric under the mirror in the plane `y = 0`.  Seen along the first coordinate axis
the cylinder is a square with the framed points on its top side `y = 1` and on its bottom side
`y = -1`.  The affine map `stackUp` puts a copy of the cylinder of half the size on top of the
copy made by `stackDown`; the two copies touch along the axis `x = y = 0`, where the bottom
points of the upper copy meet the top points of the lower one.  The union of the image of one
relative link under `stackUp` and of another under `stackDown` is a relative link again,
provided the two links are straight near their ends: there their rectangles run along the
chords `x = 0`, `z` constant.

The point `Skein.chordPoint s p` at depth `s` on the chord through `p`, the two affine maps
`Skein.stackUp` and `Skein.stackDown`, and the straight links `Skein.IsStraight d a`,
`Skein.IsStraightLink ξ d L` are defined with the relative Kauffman skein module.  Here:

* `stackSet L₁ L₂`: the stack of two sets.
* `IsStackPts ξ`: framed points on the lines `x = 0`, `y = ±1` of the lateral surface, away from
  the two lids, and symmetric under the mirror in the plane `y = 0`.
* `StraightStep ξ d L L'`: two relative links joined by a family of straight links.
* `IsStraightQuadruple`, `IsStraightTwist`, `IsStraightTrivialUnion`: the relations between
  straight links.
* `straightSet ξ`: the link of the straight bands from each framed point to its mirror image.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- The point at depth `0` of a chord is its end. -/
@[simp]
theorem chordPoint_zero (p : E3) : chordPoint 0 p = p := by
  ext i
  fin_cases i <;> simp [chordPoint]

/-- The stack of two subsets of the cylinder: the first in the upper half-size copy, the second
in the lower one. -/
def stackSet (L₁ L₂ : Set E3) : Set E3 := stackUp '' L₁ ∪ stackDown '' L₂

/-- Framed points of the cylinder that can be stacked: they lie on the lateral surface, in the
plane `x = 0`, hence on the two lines `x = 0`, `y = ±1`, strictly between the two lids, and the
system is symmetric under the mirror in the plane `y = 0`: the mirror image of each framed point,
run through backwards, is a framed point of the system. -/
structure IsStackPts {k : ℕ} (ξ : Fin k → ℝ → E3) : Prop where
  /-- Framed points of the cylinder. -/
  framed : IsFramedPoints 𝓘(ℝ, E3) cyl ξ
  /-- In the plane `x = 0`. -/
  line : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0
  /-- On the lateral surface. -/
  side : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1
  /-- Strictly between the lids. -/
  lid : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ξ i t 2 ∧ ξ i t 2 < 1
  /-- Symmetric under the mirror in the plane `y = 0`, with the directions reversed. -/
  mirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = chordPoint 2 (ξ i (-t))

/-- Straight to a depth, straight to every smaller depth. -/
theorem _root_.Skein.IsStraight.mono {m : ℕ} {a : Fin m → ℝ × ℝ → E3} {d d' : ℝ}
    (h : IsStraight d a) (hd : d' ≤ d) : IsStraight d' a :=
  fun j s hs t ht => h j s ⟨hs.1, hs.2.trans hd⟩ t ht

/-- A straight link is a relative link. -/
theorem _root_.Skein.IsStraightLink.isRelLink {k : ℕ} {ξ : Fin k → ℝ → E3} {d : ℝ} {L : Set E3}
    (h : IsStraightLink ξ d L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L := by
  obtain ⟨n, m, b, a, hpar, -, rfl⟩ := h
  exact ⟨n, m, b, a, hpar, rfl⟩

/-- A link straight to a depth is straight to every smaller depth. -/
theorem _root_.Skein.IsStraightLink.mono {k : ℕ} {ξ : Fin k → ℝ → E3} {d d' : ℝ} {L : Set E3}
    (h : IsStraightLink ξ d L) (hd : d' ≤ d) : IsStraightLink ξ d' L := by
  obtain ⟨n, m, b, a, hpar, hs, hL⟩ := h
  exact ⟨n, m, b, a, hpar, hs.mono hd, hL⟩

/-- The relative links `L` and `L'` are joined by a family of relative links all of whose members
are straight to the depth `d`. -/
def StraightStep {k : ℕ} (ξ : Fin k → ℝ → E3) (d : ℝ) (L L' : Set E3) : Prop :=
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → E3) (a : ℝ → Fin m → ℝ × ℝ → E3),
    IsRelFamily ξ b a ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1)

/-- A Kauffman quadruple of relative links of the cylinder all of which are straight to the depth
`d`; the strips of the two crossings are carried by straight parametrisations.  (The text of
`Skein.Directed.IsRelKauffmanQuadruple` with `IsStraight d a` added four times.) -/
def IsStraightQuadruple (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3)
    (d : ℝ) (Lp Lm L0 Li : Set E3) : Prop :=
  IsStraightLink ξ d L0 ∧ IsStraightLink ξ d Li ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsStraight d a ∧ Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsStraight d a ∧ Lm = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ oppositeOverStrip ∨ IsArcCrossStrip a φ oppositeOverStrip) ∧
      (IsCrossStrip b φ oppositeUnderStrip ∨ IsArcCrossStrip a φ oppositeUnderStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = Lm \ φ '' standardBall ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- A positive twist of the framing between straight relative links of the cylinder.  (The text
of `Skein.Directed.IsRelFramingTwist` with straight links.) -/
def IsStraightTwist (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3) (d : ℝ)
    (L L' : Set E3) : Prop :=
  IsStraightLink ξ d L' ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsStraight d a ∧ L = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ flatStrip ∨ IsArcCrossStrip a φ flatStrip)) ∧
    L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall) ∧
    L \ φ '' standardBall = L' \ φ '' standardBall

/-- The union of a straight relative link of the cylinder with a trivial framed knot.  (The text
of `Skein.Directed.IsRelTrivialUnion` with straight links.) -/
def IsStraightTrivialUnion (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3)
    (d : ℝ) (L L' : Set E3) : Prop :=
  IsStraightLink ξ d L ∧ IsStraightLink ξ d L' ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    Disjoint (φ '' standardBall) L ∧ L' = L ∪ φ '' standardAnnulus

/-- The straight link of the framed points `ξ`: the union of the chords through the points of
the framed points.  For framed points that are symmetric under the mirror in the plane `y = 0`
it consists of one straight band from each framed point to its mirror image. -/
def straightSet {k : ℕ} (ξ : Fin k → ℝ → E3) : Set E3 :=
  {p | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 2, p = chordPoint s (ξ i t)}

end RelKauffmanCylinder

end Skein
