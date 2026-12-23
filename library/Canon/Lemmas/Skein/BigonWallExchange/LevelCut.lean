/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ChartTurnStrip
import Canon.Lemmas.Skein.BigonWallExchange.Form

/-!
# Straightening the strands of a picture at a wall of the strip

After the collar of a germ of a tangle of the thickened strip `[0, 1] × ℝ × ℝ`, the picture of
an exchange of states at a wall lies in the middle third of the strip, next to the level `2/3`
(or `1/3`) of the squeezed wall, and the two strands of the picture go on to the wall as
straight legs.  The strands are made straight from a level `ls` of the squeezed picture on by
moving each point, at its level `x`, towards the segment over the end of its strand by the
fraction `θ x`, where `θ` is a *level cut*: `0` up to a level `lb` and `1` from `ls` on.  This
file has the vocabulary of this move, shared by the two germs of an exchange.

## Main definitions

* `Skein.Bigon.IsLevelCut r θ lb ls`: a level cut at the wall `r`.
* `Skein.Bigon.straightenPt θ y h p`: the point `p` moved at its level towards the point
  `(y, h)` of the segment orthogonal to the walls.
* `Skein.Bigon.pictureEnd ψ f b`, `Skein.Bigon.pictureEndHeight f b`,
  `Skein.Bigon.pictureStrand ψ f b`: the end on the wall, the heights of the transversal of the
  end, and the band of the upper (`b = true`) or lower strand of the picture `(ψ, f)`.
* `Skein.Bigon.straightStrand θ ψ f b`: the squeezed strand, straightened.
* `Skein.Bigon.straightTurn θ ψ f ξ μ`: the squeezed turn of the chart, straightened.
* `Skein.Bigon.strandZone δ`: the distances from its end at which the collar of width `δ` of a
  strand is a leg, a junction, or the squeeze of the strand up to `x₀ = 231/100`.
* `Skein.Bigon.IsPictureRect ψ f y₀ y₁ h₀ h₁`: a rectangle of the wall around the two ends of the
  picture, inside the part of the wall met by the interior of its half-ball.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- A *level cut* at the wall `r` of the strip: a smooth function of the level with values in
`[0, 1]` which vanishes on the levels up to `lb`, seen from the wall, and is `1` on the levels
from `ls` to the wall; the two levels are levels of the middle third of the strip, `lb` the
farther one from the wall. -/
structure IsLevelCut (r : Bool) (θ : ℝ → ℝ) (lb ls : ℝ) : Prop where
  /-- The cut is smooth. -/
  smooth : ContDiff ℝ ∞ θ
  /-- The cut has its values in `[0, 1]`. -/
  mem_Icc : ∀ x, θ x ∈ Icc (0 : ℝ) 1
  /-- The two levels, in the squeezed strip before the wall. -/
  levels : cond r (lb < ls ∧ ls < 2 / 3) (1 / 3 < ls ∧ ls < lb)
  /-- The cut vanishes beyond the level `lb`. -/
  eq_zero : ∀ x, cond r (x ≤ lb) (lb ≤ x) → θ x = 0
  /-- The cut is `1` from the level `ls` to the wall. -/
  eq_one : ∀ x, cond r (ls ≤ x) (x ≤ ls) → θ x = 1

/-- The point `p` of the thickened strip *straightened* towards the line over `y`, at the height
`h`, with the weight `θ` of its level: the level is kept, the second coordinate and the height
are blended. -/
def straightenPt (θ : ℝ → ℝ) (y h : ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  stripPt (p.1.1 : ℝ) ((1 - θ p.1.1) * p.1.2 + θ p.1.1 * y) ((1 - θ p.1.1) * p.2 + θ p.1.1 * h)

/-- The straightening keeps the level. -/
@[simp]
theorem straightenPt_fst (θ : ℝ → ℝ) (y h : ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (straightenPt θ y h p).1.1 = p.1.1 := by
  simp [straightenPt, stripPt]

/-- Where the weight vanishes the point is not moved. -/
theorem straightenPt_of_eq_zero {θ : ℝ → ℝ} (y h : ℝ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hθ : θ p.1.1 = 0) : straightenPt θ y h p = p := by
  simp [straightenPt, stripPt, hθ]

/-- Where the weight is `1` the point is moved onto the line over `y`, at the height `h`. -/
theorem straightenPt_of_eq_one {θ : ℝ → ℝ} (y h : ℝ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hθ : θ p.1.1 = 1) : straightenPt θ y h p = stripPt p.1.1 y h := by
  simp [straightenPt, hθ]

/-- The end on the wall of a strand of the picture `(ψ, f)`: the end `(ψ (0, -1), f 1)` of the
upper strand (`b = true`) or the end `(ψ (0, 1), f 0)` of the lower strand, as points `(y, h)`
of the wall. -/
def pictureEnd (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (b : Bool) : ℝ × ℝ :=
  cond b ((ψ (halfPlanePt 0 (-1))).2, f 1) ((ψ (halfPlanePt 0 1)).2, f 0)

/-- The heights of the transversal of the end of the upper (`b = true`) or lower strand of a
picture with the change of heights `f`. -/
def pictureEndHeight (f : ℝ → ℝ) (b : Bool) (s : ℝ) : ℝ :=
  cond b (f (1 + s / 4)) (f (s / 4))

/-- The transversal of an end passes through the end. -/
theorem pictureEndHeight_zero (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (b : Bool) : pictureEndHeight f b 0 = (pictureEnd ψ f b).2 := by
  cases b <;> simp [pictureEndHeight, pictureEnd]

/-- The band of the upper (`b = true`) or lower standard strand of the picture `(ψ, f)`. -/
def pictureStrand (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (b : Bool) :
    ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  cond b (upperStrand ψ f) (lowerStrand ψ f)

/-- The squeezed band of a strand of the picture `(ψ, f)`, straightened by the cut `θ`: the
squeeze of the point of the transversal parameter `s` over the depth `d` of the strand, moved
at its level towards the point of the same parameter of the transversal of the end of the
strand. -/
def straightStrand (θ : ℝ → ℝ) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (b : Bool) (p : ℝ × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  straightenPt θ (pictureEnd ψ f b).1 (pictureEndHeight f b p.2)
    (collarPt (pictureStrand ψ f b p))

/-- The level of a point of a straightened squeezed strand is a level of the middle third. -/
theorem straightStrand_fst_mem (θ : ℝ → ℝ) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ)
    (f : ℝ → ℝ) (b : Bool) (p : ℝ × ℝ) :
    ((straightStrand θ ψ f b p).1.1 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have h := (pictureStrand ψ f b p).1.1.2
  have h01 : squeeze 1 ((pictureStrand ψ f b p).1.1 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    simp only [squeeze]
    constructor <;> linarith [h.1, h.2]
  have hx : ((collarPt (pictureStrand ψ f b p)).1.1 : ℝ) =
      squeeze 1 ((pictureStrand ψ f b p).1.1 : ℝ) := by
    simp [collarPt, projIcc_of_mem zero_le_one
      (⟨by linarith [h01.1], by linarith [h01.2]⟩ :
        squeeze 1 ((pictureStrand ψ f b p).1.1 : ℝ) ∈ Icc (0 : ℝ) 1)]
  rw [straightStrand, straightenPt_fst, hx]
  exact h01

/-- The squeezed turn `chartTurn ξ μ 1` of the chart of the picture `(ψ, f)`, straightened by the
cut `θ`, in the three coordinates of the thickened strip: the point of the cap parameter `q` and
the transversal parameter `t` is moved, at its level, towards the point which divides the
segment between the transversals of the ends of the two strands in the ratio of its
coordinate `capCoord q` between the two lines of the strands. -/
def straightTurn (θ : ℝ → ℝ) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (ξ μ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[collarChart ψ f (chartTurn ξ μ 1 p) 0,
    (1 - θ (collarChart ψ f (chartTurn ξ μ 1 p) 0)) * collarChart ψ f (chartTurn ξ μ 1 p) 1 +
      θ (collarChart ψ f (chartTurn ξ μ 1 p) 0) *
        ((1 - (1 + capCoord p.1) / 2) * (ψ (halfPlanePt 0 (-1))).2 +
          (1 + capCoord p.1) / 2 * (ψ (halfPlanePt 0 1)).2),
    (1 - θ (collarChart ψ f (chartTurn ξ μ 1 p) 0)) * collarChart ψ f (chartTurn ξ μ 1 p) 2 +
      θ (collarChart ψ f (chartTurn ξ μ 1 p) 0) *
        ((1 - (1 + capCoord p.1) / 2) * f (1 + p.2 / 4) + (1 + capCoord p.1) / 2 * f (p.2 / 4))]

/-- The distances `τ` from its end at which the collar of width `δ` at the time `1` of a strand
of a picture, run through at the speed `20`, is a point of its leg or of its junction
(`τ ≤ 1/4`) or the squeeze of a point of the strand up to the depth `x₀ = 231/100`. -/
def strandZone (δ : ℝ) : Set ℝ :=
  {τ | τ ∈ Icc (0 : ℝ) (3 / 4) ∧ (τ ≤ 1 / 4 ∨ 20 * collarParam δ 1 τ ≤ 231 / 100)}

/-- The rectangle `[y₀, y₁] × [h₀, h₁]` of the wall is a *rectangle of the picture*
`(ψ, f)`: it contains the two ends `(ψ (0, 1), f 0)` and `(ψ (0, -1), f 1)` of the strands of
the picture in its interior, and every point of it is a point of the wall in the interior
of the half-ball of the picture. -/
structure IsPictureRect (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (y₀ y₁ h₀ h₁ : ℝ) : Prop where
  /-- The rectangle begins before the two ends. -/
  lt_snd : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2
  /-- The rectangle stops after the two ends. -/
  snd_lt : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁
  /-- The rectangle begins below the lower end. -/
  lt_height : h₀ < f 0
  /-- The rectangle stops above the upper end. -/
  height_lt : f 1 < h₁
  /-- Every point of the rectangle is a point of the interior of the half-ball. -/
  mem_image : ∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
    e = ((ψ (halfPlanePt 0 b)).2, f h)

end Skein.Bigon
