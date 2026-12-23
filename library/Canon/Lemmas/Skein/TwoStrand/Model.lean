/-
The model pictures of the two-strand twist lemma.
-/
import Canon.Skein.Module
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist
import Canon.Lemmas.Skein.TwoStrand.Profile

/-!
# Two parallel bands in a cylinder, twisted once, and their turn-backs

The pictures, in `ℝ³` with coordinates `(p 0, p 1, p 2)`, of the local relation between a full
twist of two parallel bands and the Kauffman bracket: inside the solid cylinder
`Skein.TwoStrand.cylinder δ ρ` about the first axis,

* `Skein.TwoStrand.straightPair h w δ`: two straight bands of half-width `w` in the plane
  `p 2 = 0`, along the lines `p 1 = h` and `p 1 = -h`, parametrised by
  `Skein.TwoStrand.strip h w` and `Skein.TwoStrand.strip (-h) w`;
* `Skein.TwoStrand.twistedPair h w a δ`: the same two bands rotated rigidly about the axis by
  `Surface.twistAngle a`, one full turn by the right-hand rule made over `|p 0| ≤ a`;
* `Skein.TwoStrand.turnBacks h w μ δ`: two bands in the plane `p 2 = 0`, each joining the two
  ends of the straight pair on one side of the cylinder; their tips, of width `μ`, are at
  `|p 0| = 8 μ + μ / 2`, and they are thin, of width `μ`, for `|p 0| ≤ 33 μ`.
-/

open Set

noncomputable section

namespace Skein.TwoStrand

/-- The closed solid cylinder of half-length `δ` and radius `ρ` about the first axis of `ℝ³`. -/
def cylinder (δ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ δ ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2}

/-- The straight band of half-width `w` in the plane `p 2 = 0` along the line `p 1 = h`,
parametrised lengthwise: `strip h w (t, s)` is the point `(t, h + w s, 0)`. -/
def strip (h w : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, h + w * q.2, 0]

/-- The straight pair: the part `|p 0| ≤ δ` of the two bands of half-width `w` in the plane
`p 2 = 0` along the lines `p 1 = h` and `p 1 = -h`. -/
def straightPair (h w δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ δ ∧ p 2 = 0 ∧ |(|p 1|) - h| ≤ w}

/-- The twisted pair: the straight pair rotated rigidly about the first axis, the cross-section
at `p 0 = t` by the angle `Surface.twistAngle a t`, which goes from `0` at `t = -a` to a full
turn at `t = a`, by the right-hand rule. -/
def twistedPair (h w a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Surface.axisTwist (Surface.twistAngle a) '' straightPair h w δ

/-- The distance from the axis at which the legs of the turn-backs run: `8 μ` for `|y| ≤ 32 μ`
and `h` for `33 μ ≤ |y|`. -/
def pinch (h μ y : ℝ) : ℝ :=
  8 * μ + (h - 8 * μ) * Real.smoothTransition ((y ^ 2 / μ ^ 2 - 1024) / 65)

/-- The half-width of the legs of the turn-backs: `μ / 2` for `|y| ≤ 33 μ` and `w` for
`34 μ ≤ |y|`. -/
def taper (w μ y : ℝ) : ℝ :=
  μ / 2 + (w - μ / 2) * Real.smoothTransition ((y ^ 2 / μ ^ 2 - 1089) / 67)

/-- The turn-backs: two bands in the plane `p 2 = 0`, mirror images of each other in the plane
`p 0 = 0`.  For `8 μ ≤ |p 0| ≤ 24 μ` they are the turn-backs of the orbit picture of two strands
(`Skein.TwoStrand.capPair`), enlarged by the factor `8 μ`: bands of width `μ` about the curve
`profile (p 0 / (8 μ)) = corner (1 / 8) (p 1 / (8 μ))`, with their tips at `|p 0| = 8 μ + μ / 2`
and their legs running along `|p 1| = |p 0| - 8 μ` and then along `|p 1| = 8 μ`.  For
`24 μ ≤ |p 0|` they are the pairs of legs `||p 1| - pinch h μ (p 0)| ≤ taper w μ (p 0)`, which
move out to the distance `h` from the axis between `|p 0| = 32 μ` and `|p 0| = 33 μ` and widen
to the half-width `w` between `|p 0| = 33 μ` and `|p 0| = 34 μ`.  So for `34 μ ≤ |p 0| ≤ δ` the
turn-backs agree with the straight pair. -/
def turnBacks (h w μ δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ δ ∧
    ((|p 0| ≤ 24 * μ ∧
        |profile (p 0 / (8 * μ)) - corner (1 / 8) (p 1 / (8 * μ))| ≤ 1 / 16) ∨
      (24 * μ ≤ |p 0| ∧ |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0)))}

end Skein.TwoStrand
