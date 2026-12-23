/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Moves

/-!
# The normal form of the moves at a wall

The moves of a stated tangle at a wall (`Skein.StatedTangle.IsWallCupMove`,
`Skein.StatedTangle.IsWallHeightExchange`) are drawn in a chart in which the wall is the line
`x₀ = 0`.  After a wall isotopy the pictures can be taken in a normal form whose two halves, on
the two sides of the wall, are the standard pictures of the boundary relations of the stated
skein module (`Skein.endCap`, `Skein.endStrands`), read in the closed half-plane `x₀ ≥ 0` as it is
and in the closed half-plane `x₀ ≤ 0` after the half turn `x ↦ -x`.  This file defines the
pictures of the normal form and computes their halves.

## Main definitions

* `Skein.wallCap`: a cap beside the wall, the half turn of the standard cap.
* `Skein.wallCapFinger ε`: the cap pushed through the wall, with two straight legs which cross
  the wall at the points `(0, ε)`, at height `1`, and `(0, -ε)`, at height `0`.
* `Skein.turnBackArc ε`, `Skein.turnEndUpper ε`, `Skein.turnEndLower ε`: the part of the finger
  beyond the wall, an arc of the half-plane returning to the boundary, and its two ends.
* `Skein.endStrandsNeg`: two strands ending on the boundary, the mirror image of the standard
  strands: the higher end stands over the boundary point `(0, 1)`.
* `Skein.wallEndStrands ε`: two straight strands through the wall, at the heights `1` and `0`
  on the wall.
* `Skein.arcCoeff r μ ν`: the value of a trivial arc with the states `μ`, `ν`.
* `Skein.StatedTangle.IsWallCapMove o c ε T T'`: the cup move in normal form.
* `Skein.StatedTangle.IsWallEndExchange o c T T'`: the height exchange in normal form.
* `Skein.StatedTangle.IsTurnArcUnion o ε μ ν T T'`: `T'` is `T` with a returning arc of the
  normal form at the boundary.

## Main statements

* `Skein.mem_wallCap_neg_iff`, `Skein.notMem_wallCap`: the two halves of the cap.
* `Skein.mem_wallCapFinger_iff`, `Skein.mem_wallCapFinger_one_neg_iff`,
  `Skein.mem_wallCapFinger_neg_one_neg_iff`: the two halves of the finger.
* `Skein.mem_wallCapFinger_wall_iff`: the points of the finger over the wall.
* `Skein.mem_wallEndStrands_one_iff`, `Skein.mem_wallEndStrands_one_neg_iff`: the two halves of
  the strands through the wall.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The cap beside the wall `x₀ = 0`: the vertical ribbon `|h| ≤ 1/4` over the curve
`x₁² + 2 * smoothTransition (2 + x₀) = 1`, which consists of the half-lines `x₁ = ± 1` where
`x₀ ≤ -2`, joined by an arc that turns back at the point `(-3/2, 0)`.  It is the half turn of
the standard cap `Skein.endCap`, and does not meet the wall. -/
abbrev wallCap : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 * p.1 1 + 2 * Real.smoothTransition (2 + p.1 0) = 1 ∧ |p.2| ≤ 1 / 4}

/-- The cap pushed through the wall `x₀ = 0`: the vertical ribbon of half-width `1/4` over the
curve `x₁² + 2 * smoothTransition x₀ = 1`, which consists of the half-lines `x₁ = ± 1` where
`x₀ ≤ 0`, joined beyond the wall by an arc that turns back at the point `(1/2, 0)`.  Its middle
line is at height `smoothTransition (1 + x₀) * smoothTransition (1/2 + ε x₁)`: beyond the wall
it descends from height `1` over the wall point `(0, ε)` to height `0` over the wall point
`(0, -ε)`, and along the leg `x₁ = ε` it descends to height `0`, which it keeps where
`x₀ ≤ -1`.  Here `ε = ± 1`. -/
abbrev wallCapFinger (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 * p.1 1 + 2 * Real.smoothTransition (p.1 0) = 1 ∧
    |p.2 - Real.smoothTransition (1 + p.1 0) * Real.smoothTransition (1 / 2 + ε * p.1 1)| ≤
      1 / 4}

/-- The returning arc of the normal form, in the thickened half-plane: the vertical ribbon of
half-width `1/4` over the curve `x₁² + 2 * smoothTransition x₀ = 1`, which leaves the boundary
at the points `(0, ± 1)`, perpendicularly, and turns back at the point `(1/2, 0)`.  Its middle
line is at height `smoothTransition (1/2 + ε x₁)`: height `1` over `(0, ε)` and height `0` over
`(0, -ε)`.  For `ε = -1` its ends are in the positions of those of the standard trivial arc,
for `ε = 1` in the mirrored positions. -/
abbrev turnBackArc (ε : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (p.1.1 0) = 1 ∧
    |p.2 - Real.smoothTransition (1 / 2 + ε * p.1.1 1)| ≤ 1 / 4}

/-- The higher end of the returning arc of the normal form: the vertical segment of heights
`[3/4, 5/4]` over the boundary point `(0, ε)`.  For `ε = -1` it is `Skein.upperEnd`. -/
abbrev turnEndUpper (ε : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 = 0 ∧ p.1.1 1 = ε ∧ |p.2 - 1| ≤ 1 / 4}

/-- The lower end of the returning arc of the normal form: the vertical segment of heights
`[-1/4, 1/4]` over the boundary point `(0, -ε)`.  For `ε = -1` it is `Skein.lowerEnd`. -/
abbrev turnEndLower (ε : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 = 0 ∧ p.1.1 1 = -ε ∧ |p.2| ≤ 1 / 4}

/-- Two strands ending on the boundary of the thickened half-plane, the mirror image of the
standard strands `Skein.endStrands`: vertical ribbons of half-width `1/4` over the half-lines
`x₁ = 1` and `x₁ = -1`.  The middle line of the first is at height `1` over the boundary and
descends to height `0`, which it keeps where `x₀ ≥ 1`; the middle line of the second is at
height `0`.  The higher end stands over the boundary point `(0, 1)`: the two ends are in
negative order. -/
abbrev endStrandsNeg : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 = 1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
    {p | p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4}

/-- Two straight strands through the wall `x₀ = 0`: vertical ribbons of half-width `1/4` over
the lines `x₁ = ε` and `x₁ = -ε`.  The middle line of the first is at height
`smoothTransition (1 + x₀) * smoothTransition (1 - x₀)`, which is `1` on the wall and `0` where
`x₀² ≥ 1`; the middle line of the second is at height `0`.  Here `ε = ± 1`: the two pictures
differ by the heights on the wall only. -/
abbrev wallEndStrands (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 = ε ∧
      |p.2 - Real.smoothTransition (1 + p.1 0) * Real.smoothTransition (1 - p.1 0)| ≤ 1 / 4} ∪
    {p | p.1 1 = -ε ∧ |p.2| ≤ 1 / 4}

/-- The value of a trivial arc at the boundary whose ends are consecutive and in positive order,
with the state `μ` on the higher and the state `ν` on the lower end: `r⁻¹` for the states
`(+, -)`, `-r⁻⁵` for `(-, +)`, and `0` for equal states. -/
def arcCoeff {R : Type*} [CommRing R] (r : Rˣ) (μ ν : ℤˣ) : R :=
  if μ = ν then 0 else if μ = 1 then ((r⁻¹ : Rˣ) : R) else -(((r⁻¹) ^ 5 : Rˣ) : R)

section Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace StatedTangle

/-- **The cup move in normal form**, of sign `ε = ± 1`: in one wall chart `ψ × f` the tangle `T`
is the cap beside the wall and `T'` the cap pushed through the wall, of sign `ε`; the two
tangles coincide outside the box and have the same states, and no point of `T` over the
connected component of the wall through the chart has its height in `f '' [-1/4, 5/4]`, the range
of the heights of the two crossings of `T'` with the wall and of the heights between them: the
two crossings are consecutive in the order of the heights on that component. -/
def IsWallCapMove (o : Manifold.Orientation I S) (c : Set S) (ε : ℝ)
    (T T' : StatedSurfaceTangle I S) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ),
    IsOrientedWallDisc o c ψ ∧ IsHeightChange f ∧
    T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCap ∩ wallBall) ∧
    T'.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallCapFinger ε ∩ wallBall) ∧
    T.1.1 \ Prod.map ψ f '' wallBall = T'.1.1 \ Prod.map ψ f '' wallBall ∧
    T.1.2 = T'.1.2 ∧
    ∀ p ∈ T.1.1, p.1 ∈ connectedComponentIn c (ψ 0) → p.2 ∉ f '' Icc (-1 / 4) (5 / 4)

/-- **The height exchange in normal form**: in one wall chart `ψ × f` the tangle `T` is the pair
of straight strands through the wall with the strand over `x₁ = 1` the higher one on the wall,
and `T'` the same with the strand over `x₁ = -1` the higher one; the two tangles coincide
outside the box and have the same states, and no other point of `T` over the connected component
of the wall through the chart has its height in `f '' [-1/4, 5/4]`, the range of the heights of
the two crossings and of the heights between them: the two crossings are consecutive in the order
of the heights on that component. -/
def IsWallEndExchange (o : Manifold.Orientation I S) (c : Set S)
    (T T' : StatedSurfaceTangle I S) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ),
    IsOrientedWallDisc o c ψ ∧ IsHeightChange f ∧
    T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallEndStrands 1 ∩ wallBall) ∧
    T'.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallEndStrands (-1) ∩ wallBall) ∧
    T.1.1 \ Prod.map ψ f '' wallBall = T'.1.1 \ Prod.map ψ f '' wallBall ∧
    T.1.2 = T'.1.2 ∧
    ∀ p ∈ T.1.1 \ Prod.map ψ f '' wallBall, p.1 ∈ connectedComponentIn c (ψ 0) →
      p.2 ∉ f '' Icc (-1 / 4) (5 / 4)

variable {L : Type*}

/-- The stated tangle `T'` is the stated tangle `T` together with a returning arc of the normal
form at the boundary (`Skein.turnBackArc`), of sign `ε`, whose higher end is labelled `μ` and whose
lower end is labelled `ν`, the two ends being consecutive: the analogue of
`Skein.StatedTangle.IsTrivialArcUnion` for the picture `Skein.turnBackArc ε`.  For `ε = -1` the two
ends are in positive order, for `ε = 1` in negative order. -/
def IsTurnArcUnion (o : Manifold.Orientation I S) (ε : ℝ) (μ ν : L)
    (T T' : StatedTangle I (I.boundary S) L) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1 ∧
    NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' turnEndLower ε)
      (Prod.map ψ f '' turnEndUpper ε) ∧
    T'.1.1 = T.1.1 ∪ Prod.map ψ f '' turnBackArc ε ∧
    T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' turnEndUpper ε) (Prod.map ψ f '' turnEndLower ε)
      μ ν

end StatedTangle

end Moves

/-! ### The two halves of the cap -/

/-- The half `x₀ ≤ 0` of the cap beside the wall, after the half turn, is the standard cap. -/
theorem mem_wallCap_neg_iff (p : EuclideanHalfSpace 2 × ℝ) :
    ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCap ↔ p ∈ endCap := by
  simp only [mem_ofPred_eq, PiLp.neg_apply, neg_mul_neg, ← sub_eq_add_neg]

/-- The cap beside the wall has no point in the half `x₀ ≥ 0`. -/
theorem notMem_wallCap (p : EuclideanHalfSpace 2 × ℝ) :
    ((p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∉ wallCap := by
  rintro ⟨h, -⟩
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  rw [Real.smoothTransition.one_of_one_le (by linarith)] at h
  nlinarith [mul_self_nonneg (p.1.1 1)]

/-! ### The two halves of the finger -/

/-- The half `x₀ ≥ 0` of the finger through the wall is the returning arc. -/
theorem mem_wallCapFinger_iff (ε : ℝ) (p : EuclideanHalfSpace 2 × ℝ) :
    ((p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger ε ↔ p ∈ turnBackArc ε := by
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  simp only [mem_ofPred_eq]
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 + p.1.1 0 by linarith), one_mul]

/-- A point of the half-plane on the curve of the legs lies on one of the lines `x₁ = ± 1`. -/
private theorem legs_iff (p : EuclideanHalfSpace 2 × ℝ) :
    (-p.1.1) 1 * (-p.1.1) 1 + 2 * Real.smoothTransition ((-p.1.1) 0) = 1 ↔
      p.1.1 1 = -1 ∨ p.1.1 1 = 1 := by
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  simp only [PiLp.neg_apply, neg_mul_neg]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  constructor
  · intro h
    have h' : (p.1.1 1 + 1) * (p.1.1 1 - 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- The values of the step of the heights at the two legs. -/
private theorem st_three_halves : Real.smoothTransition (1 / 2 - -1) = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

private theorem st_neg_half : Real.smoothTransition (1 / 2 - 1) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

private theorem st_three_halves' : Real.smoothTransition (1 / 2 + 1) = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

private theorem st_neg_half' : Real.smoothTransition (1 / 2 + -1) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The half `x₀ ≤ 0` of the finger with `ε = 1`, after the half turn, is the pair of standard
strands. -/
theorem mem_wallCapFinger_one_neg_iff (p : EuclideanHalfSpace 2 × ℝ) :
    ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger 1 ↔ p ∈ endStrands := by
  simp only [mem_ofPred_eq, mem_union]
  rw [legs_iff]
  simp only [PiLp.neg_apply, one_mul, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h | h, h'⟩
    · rw [h, st_three_halves, mul_one] at h'
      exact Or.inl ⟨h, h'⟩
    · rw [h, st_neg_half, mul_zero, sub_zero] at h'
      exact Or.inr ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · refine ⟨Or.inl h, ?_⟩
      rw [h, st_three_halves, mul_one]
      exact h'
    · refine ⟨Or.inr h, ?_⟩
      rw [h, st_neg_half, mul_zero, sub_zero]
      exact h'

/-- The half `x₀ ≤ 0` of the finger with `ε = -1`, after the half turn, is the pair of mirrored
strands. -/
theorem mem_wallCapFinger_neg_one_neg_iff (p : EuclideanHalfSpace 2 × ℝ) :
    ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallCapFinger (-1) ↔
      p ∈ endStrandsNeg := by
  simp only [mem_ofPred_eq, mem_union]
  rw [legs_iff]
  simp only [PiLp.neg_apply, neg_mul_neg, one_mul, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h | h, h'⟩
    · rw [h, st_neg_half', mul_zero, sub_zero] at h'
      exact Or.inr ⟨h, h'⟩
    · rw [h, st_three_halves', mul_one] at h'
      exact Or.inl ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · refine ⟨Or.inr h, ?_⟩
      rw [h, st_three_halves', mul_one]
      exact h'
    · refine ⟨Or.inl h, ?_⟩
      rw [h, st_neg_half', mul_zero, sub_zero]
      exact h'

/-- The points of the finger over the wall: the two vertical segments over the points `(0, ε)`
and `(0, -ε)` of the wall, at the heights `1` and `0`. -/
theorem mem_wallCapFinger_wall_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    p ∈ wallCapFinger ε ∧ p.1 0 = 0 ↔
      (p.1 0 = 0 ∧ p.1 1 = ε ∧ |p.2 - 1| ≤ 1 / 4) ∨ (p.1 0 = 0 ∧ p.1 1 = -ε ∧ |p.2| ≤ 1 / 4) := by
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, h'⟩, h0⟩
    rw [h0, Real.smoothTransition.zero, mul_zero, add_zero] at h
    rw [h0, add_zero, Real.smoothTransition.one, one_mul] at h'
    have h1 : (p.1 1 + 1) * (p.1 1 - 1) = 0 := by ring_nf; linarith
    have h2 : p.1 1 = ε ∨ p.1 1 = -ε := by
      rcases mul_eq_zero.1 h1 with h2 | h2 <;> rcases hε with rfl | rfl
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h2 with h2 | h2
    · refine Or.inl ⟨h0, h2, ?_⟩
      rw [h2, Real.smoothTransition.one_of_one_le
        (by rcases hε with rfl | rfl <;> norm_num)] at h'
      exact h'
    · refine Or.inr ⟨h0, h2, ?_⟩
      rw [h2, Real.smoothTransition.zero_of_nonpos
        (by rcases hε with rfl | rfl <;> norm_num), sub_zero] at h'
      exact h'
  · rintro (⟨h0, h1, h'⟩ | ⟨h0, h1, h'⟩)
    · refine ⟨⟨?_, ?_⟩, h0⟩
      · rw [h0, h1, Real.smoothTransition.zero]
        rcases hε with rfl | rfl <;> norm_num
      · rw [h0, h1, add_zero, Real.smoothTransition.one, one_mul,
          Real.smoothTransition.one_of_one_le (by rcases hε with rfl | rfl <;> norm_num)]
        exact h'
    · refine ⟨⟨?_, ?_⟩, h0⟩
      · rw [h0, h1, Real.smoothTransition.zero]
        rcases hε with rfl | rfl <;> norm_num
      · rw [h0, h1, add_zero, Real.smoothTransition.one, one_mul,
          Real.smoothTransition.zero_of_nonpos (by rcases hε with rfl | rfl <;> norm_num),
          sub_zero]
        exact h'

/-! ### The two halves of the strands through the wall -/

/-- The half `x₀ ≤ 0` of the strands through the wall with the strand over `x₁ = 1` the higher
one, after the half turn, is the pair of standard strands. -/
theorem mem_wallEndStrands_one_neg_iff (p : EuclideanHalfSpace 2 × ℝ) :
    ((-p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndStrands 1 ↔ p ∈ endStrands := by
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  simp only [mem_ofPred_eq, PiLp.neg_apply, mem_union]
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - -p.1.1 0), mul_one,
    show 1 + -p.1.1 0 = 1 - p.1.1 0 by ring, neg_eq_iff_eq_neg, neg_inj]

/-- The half `x₀ ≥ 0` of the strands through the wall with the strand over `x₁ = 1` the higher
one is the pair of mirrored strands. -/
theorem mem_wallEndStrands_one_iff (p : EuclideanHalfSpace 2 × ℝ) :
    ((p.1.1, p.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallEndStrands 1 ↔ p ∈ endStrandsNeg := by
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  simp only [mem_ofPred_eq, mem_union]
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + p.1.1 0), one_mul]

end Skein
