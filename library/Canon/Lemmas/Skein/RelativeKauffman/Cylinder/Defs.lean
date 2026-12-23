/-
The relative Kauffman skein module of the cylinder: definitions of the proof of the basis
theorem.
-/
import Canon.Lemmas.Skein.RelKauffman.Directed

/-!
# Relative links of the cylinder: coned links, blends, shells, outer systems

Definitions used in the proof that the relative Kauffman skein module of the cylinder over a disc
with `2n` framed points on its lateral surface, divided by the relations removing a trivial
component, is free on the `(2n - 1)!!` matchings of the framed points.

* `cyl`, `ctr`, `homothety`, `coneArc`: the cylinder, its centre, homotheties and segments to the
  centre.
* `IsConed ε a`, `IsConedLink ξ ε L`, `ConedStep ξ ε L L'`: relative links whose rectangles are
  cones over the framed points near their ends, and families of such.
* `IsConedQuadruple`, `IsConedTwist`, `IsConedTrivialUnion`: the relations between coned links.
* `IsProfile δ X χ`, `endBlend χ ε a τ`, `endGerm`: the blend of a rectangle with the cones over
  its ends.
* `IsOuterSystem ε ξ m' c`: rectangles outside the cylinder closing a relative link up.
* `IsMotion P`, `IsShellTime ρ κ g g₀ g₁`, `shellSet P ρ g L`: motions of the framed points and
  the shell of a link along a motion.
* `collar`, `stdPts`, `IsStdAngles`: the standard framed points.
* `Matching n`, `IsMatched ξ m L`, `IsConedMatched ξ ε m L`, `qmk`: matchings, links of
  rectangles, classes in the quotient module.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ## 0. Definitions of the proof -/

/-- The cylinder `D² × I` of the statement. -/
abbrev cyl : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

/-- The centre of the cylinder. -/
def ctr : E3 := !₂[0, 0, 1 / 2]

/-- The coordinates of the centre of the cylinder. -/
theorem ctr_apply : ctr 0 = 0 ∧ ctr 1 = 0 ∧ ctr 2 = 1 / 2 := by
  simp [ctr]

/-- The homothety of ratio `ρ` about the centre of the cylinder. -/
def homothety (ρ : ℝ) (p : E3) : E3 := ctr + ρ • (p - ctr)

/-- The point at depth `s` on the segment from `p` to the centre of the cylinder (for negative
`s`: beyond `p`, outside). -/
def coneArc (p : E3) (s : ℝ) : E3 := ctr + (1 - s) • (p - ctr)

/-- The point at depth `0` of the segment from `p` to the centre is `p`. -/
theorem coneArc_zero (p : E3) : coneArc p 0 = p := by
  simp [coneArc]

/-- The rectangles `a` are cones over their ends, to the depth `ε`, at both ends. -/
def IsConed (ε : ℝ) {m : ℕ} (a : Fin m → ℝ × ℝ → E3) : Prop :=
  ∀ j, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (s, t) = coneArc (a j (0, t)) s ∧ a j (1 - s, t) = coneArc (a j (1, t)) s

/-- The perfect matchings of the `2n` framed points: the involutions without fixed point. -/
abbrev Matching (n : ℕ) : Type := {g : Equiv.Perm (Fin (2 * n)) // g * g = 1 ∧ ∀ i, g i ≠ i}

/-- The set `L` is swept out by `n` rectangles and no annulus, and the rectangle that begins or
ends at the framed point `ξ i` ends or begins at the framed point `ξ (m i)`. -/
def IsMatched {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3) (m : Equiv.Perm (Fin (2 * n))) (L : Set E3) :
    Prop :=
  ∃ a : Fin n → ℝ × ℝ → E3, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) a ∧
    L = arcSet a ∧ ∀ j, ∃ i, a j (0, 0) = ξ i 0 ∧ a j (1, 0) = ξ (m i) 0

/-- The same, with rectangles that are cones over their ends to the depth `ε`. -/
def IsConedMatched {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3) (ε : ℝ) (m : Equiv.Perm (Fin (2 * n)))
    (L : Set E3) : Prop :=
  ∃ a : Fin n → ℝ × ℝ → E3, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) a ∧
    IsConed ε a ∧ L = arcSet a ∧ ∀ j, ∃ i, a j (0, 0) = ξ i 0 ∧ a j (1, 0) = ξ (m i) 0

/-- The family of the definition of `Skein.Directed.RelBandIsotopic`, with its smoothness in the
form of normed spaces. -/
def IsRelFamily {k n m : ℕ} (ξ : Fin k → ℝ → E3) (b : ℝ → Fin n → ℝ × ℝ → E3)
    (a : ℝ → Fin m → ℝ × ℝ → E3) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∧
  (∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
    (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b u) (a u)

/-- The set `L` is a relative link of the cylinder with a parametrisation whose rectangles are
cones over their ends to the depth `ε`. -/
def IsConedLink {k : ℕ} (ξ : Fin k → ℝ → E3) (ε : ℝ) (L : Set E3) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsConed ε a ∧ L = bandSet b ∪ arcSet a

/-- The relative links `L` and `L'` are joined by a family of relative links all of whose members
are coned to the depth `ε`. -/
def ConedStep {k : ℕ} (ξ : Fin k → ℝ → E3) (ε : ℝ) (L L' : Set E3) : Prop :=
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → E3) (a : ℝ → Fin m → ℝ × ℝ → E3),
    IsRelFamily ξ b a ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsConed ε (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1)

/-- A Kauffman quadruple of relative links of the cylinder all of which are coned to the depth
`ε`; the strips of the two crossings are carried by coned parametrisations.  (The text of
`Skein.Directed.IsRelKauffmanQuadruple` with `IsConed ε a` added four times.) -/
def IsConedQuadruple (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3) (ε : ℝ)
    (Lp Lm L0 Li : Set E3) : Prop :=
  IsConedLink ξ ε L0 ∧ IsConedLink ξ ε Li ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsConed ε a ∧ Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsConed ε a ∧ Lm = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ oppositeOverStrip ∨ IsArcCrossStrip a φ oppositeOverStrip) ∧
      (IsCrossStrip b φ oppositeUnderStrip ∨ IsArcCrossStrip a φ oppositeUnderStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = Lm \ φ '' standardBall ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- A positive twist of the framing between coned relative links of the cylinder.  (The text of
`Skein.Directed.IsRelFramingTwist` with coned links.) -/
def IsConedTwist (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3) (ε : ℝ)
    (L L' : Set E3) : Prop :=
  IsConedLink ξ ε L' ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a ∧ IsConed ε a ∧ L = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ flatStrip ∨ IsArcCrossStrip a φ flatStrip)) ∧
    L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall) ∧
    L \ φ '' standardBall = L' \ φ '' standardBall

/-- The union of a coned relative link of the cylinder with a trivial framed knot.  (The text of
`Skein.Directed.IsRelTrivialUnion` with coned links.) -/
def IsConedTrivialUnion (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3)
    (ε : ℝ) (L L' : Set E3) : Prop :=
  IsConedLink ξ ε L ∧ IsConedLink ξ ε L' ∧
  ∃ φ : E3 → E3, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior cyl ∧
    Disjoint (φ '' standardBall) L ∧ L' = L ∪ φ '' standardAnnulus

/-- A cut-off profile: smooth, `1` on `x ≤ 1`, `0` on `x ≥ X`, with values in `[0, 1]`,
nonincreasing, and decaying so slowly that `x χ(x)` never decreases faster than at the rate
`δ`. -/
structure IsProfile (δ X : ℝ) (χ : ℝ → ℝ) : Prop where
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The profile is `1` up to `1`. -/
  one : ∀ x, x ≤ 1 → χ x = 1
  /-- The profile vanishes from `X` on. -/
  zero : ∀ x, X ≤ x → χ x = 0
  /-- The values of the profile lie in `[0, 1]`. -/
  mem : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  /-- The profile is nonincreasing. -/
  anti : Antitone χ
  /-- The function `x χ(x)` never decreases faster than at the rate `δ`. -/
  slow : ∀ x, -δ ≤ deriv (fun y => y * χ y) x

/-- The blend of a rectangle with the cones over its two ends: near the end `s = 0` the point
`a (s, t)` is moved the fraction `τ χ(s / ε)` of the way to the point at depth `s` on the segment
from `a (0, t)` to the centre, and likewise near the end `s = 1`. -/
def endBlend (χ : ℝ → ℝ) (ε : ℝ) (a : ℝ × ℝ → E3) (τ : ℝ) (p : ℝ × ℝ) : E3 :=
  a p + τ • (χ (p.1 / ε) • (coneArc (a (0, p.2)) p.1 - a p) +
    χ ((1 - p.1) / ε) • (coneArc (a (1, p.2)) (1 - p.1) - a p))

/-- The rectangle `a j` read from one of its ends: from the end `s = 0` as it is, from the end
`s = 1` backwards and turned over, so that in both cases the end is run through against the
direction of its framed point. -/
def endGerm {m : ℕ} (a : Fin m → ℝ × ℝ → E3) (j : Fin m) (e : Bool) (p : ℝ × ℝ) : E3 :=
  if e then a j (1 - p.1, -p.2) else a j p

/-- An outer system of type `m'`: `n` rectangles outside the cylinder, meeting it exactly in their
ends, which are the framed points, the rectangle that begins or ends at `ξ i` ending or beginning
at `ξ (m' i)`; near its ends each rectangle is the cone from the centre over its end, continued
outwards to the depth `ε`.  (The ends are run through the other way than those of a relative
link, so that the two fit.) -/
def IsOuterSystem (ε : ℝ) {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3) (m' : Equiv.Perm (Fin (2 * n)))
    (c : Fin n → ℝ × ℝ → E3) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
  (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    Function.Injective (fderivWithin ℝ (c j) (Icc 0 1 ×ˢ Icc (-1) 1) p)) ∧
  (∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    c j p = c j' p' → j = j' ∧ p = p') ∧
  (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, c j p ∈ cyl → p.1 = 0 ∨ p.1 = 1) ∧
  (∀ j, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, c j (0, t) = ξ i t ∧ c j (1, t) = ξ (m' i) (-t)) ∧
  (∀ i, ∃ j, c j (0, 0) = ξ i 0 ∨ c j (1, 0) = ξ i 0) ∧
  ∀ j, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
    c j (s, t) = coneArc (c j (0, t)) (-s) ∧ c j (1 - s, t) = coneArc (c j (1, t)) (-s)

/-- A motion of framed points on the lateral surface of the cylinder: a family `P h`, smooth in
the time `h` jointly with the parameter of the points, of systems of framed points of the
cylinder that lie on its lateral surface, for every time in `[0, 1]`. -/
structure IsMotion {k : ℕ} (P : ℝ → Fin k → ℝ → E3) : Prop where
  /-- Smooth in the time jointly with the parameter. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => P q.1 i q.2) (univ ×ˢ Icc (-1) 1)
  /-- Framed points of the cylinder at every time. -/
  framed : ∀ h ∈ Icc (0 : ℝ) 1, IsFramedPoints 𝓘(ℝ, E3) cyl (P h)
  /-- On the lateral surface at every time. -/
  side : ∀ h ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P h i t 0 ^ 2 + P h i t 1 ^ 2 = 1

/-- A time function of a shell: smooth, with values in `[0, 1]` on `[ρ, 1]`, equal to `g₀` up to
the radius `ρ + κ` and to `g₁` from the radius `1 - κ` on. -/
structure IsShellTime (ρ κ : ℝ) (g : ℝ → ℝ) (g₀ g₁ : ℝ) : Prop where
  /-- The inner radius lies strictly between `0` and `1`, the margins are positive. -/
  radius : 0 < ρ ∧ 0 < κ ∧ ρ + 2 * κ < 1
  /-- The time function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- Its values are times of the motion. -/
  mem : ∀ r, g r ∈ Icc (0 : ℝ) 1
  /-- Constant near the inner radius. -/
  inner : ∀ r, r ≤ ρ + κ → g r = g₀
  /-- Constant near the outer radius. -/
  outer : ∀ r, 1 - κ ≤ r → g r = g₁

/-- The shell of a link `L` along a motion `P` of the framed points: the link made smaller by the
homothety of ratio `ρ` about the centre, together with the strips swept out between the radii
`ρ` and `1` by the framed points, made smaller by the homothety of ratio `r`, at the time `g r`
of the motion. -/
def shellSet {k : ℕ} (P : ℝ → Fin k → ℝ → E3) (ρ : ℝ) (g : ℝ → ℝ) (L : Set E3) : Set E3 :=
  homothety ρ '' L ∪
    {p | ∃ i, ∃ r ∈ Icc ρ 1, ∃ t ∈ Icc (-1 : ℝ) 1, p = homothety r (P (g r) i t)}

/-- The radial collar in the plane `z = 1/2`: the point of radius `r` and angle `θ + w t`. -/
def collar (θ w r t : ℝ) : E3 := !₂[r * Real.cos (θ + w * t), r * Real.sin (θ + w * t), 1 / 2]

/-- The standard framed points: short horizontal arcs at mid-height of the lateral surface, the
`i`-th one centred at the angle `θ i`, of angular half-width `w`, run through anticlockwise. -/
def stdPts {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) (i : Fin (2 * n)) (t : ℝ) : E3 :=
  collar (θ i) w 1 t

/-- The angles are increasing and the arcs of half-width `w` about them are pairwise disjoint. -/
structure IsStdAngles {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) : Prop where
  /-- Positive width. -/
  pos : 0 < w
  /-- Consecutive arcs are disjoint. -/
  gap : ∀ i j, i < j → θ i + 2 * w < θ j
  /-- The last arc does not reach the first one round the circle. -/
  wrap : ∀ i j, θ j + 2 * w < θ i + 2 * Real.pi

/-- The class of a relative link in the quotient of the relative Kauffman skein module of the
cylinder by the relations removing a trivial component. -/
abbrev qmk (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ} (ξ : Fin k → ℝ → E3) {R : Type*}
    [CommRing R] (a x : Rˣ) (L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) :
    Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
      Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x :=
  (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ
    (Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L)

end RelKauffmanCylinder

end Skein
