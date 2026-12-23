/-
Grid links upstairs: a tile at every point of the integer grid.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.CoverBand

/-!
# Grid links and their skein triples

In the coordinates of a covering of a thickened torus by `ℝ³`, the links that occur in products
of slope curves are drawn on the integer grid of the plane of the first two coordinates: at
every grid point sits a small copy of one of the three standard pictures (a crossing, its
`0`-smoothing or its `∞`-smoothing), and the grid points are joined by straight flat strips along
the grid lines.  This file defines these sets for an arbitrary assignment of pictures to grid
points and proves that changing the picture along one orbit of the deck lattice gives a skein
triple downstairs.

## Main definitions and results

* `Skein.Tile`, `Skein.Tile.picture`: the three standard pictures.
* `Skein.gridSet l σ`: the grid link of the state `σ : ℤ × ℤ → Tile` at scale `l`.
* `Skein.mem_gridSet_iff`: in the closed unit square about a grid point the grid link is the
  rescaled picture at that point.
* `Skein.isSkeinTriple_of_gridSet`: three framed links which are the images of the grid links of
  three states that differ exactly along the orbit of one grid point, where they carry the three
  pictures, form a skein triple.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The three local pictures of a link diagram at a crossing: the crossing itself and its two
smoothings. -/
inductive Tile
  | cross
  | zero
  | infty

/-- The standard picture in `ℝ³` of a tile: the standard crossing, its `0`-smoothing or its
`∞`-smoothing. -/
def Tile.picture : Tile → Set (EuclideanSpace ℝ (Fin 3))
  | Tile.cross => crossingTangle
  | Tile.zero => zeroSmoothing
  | Tile.infty => inftySmoothing

/-- The cross formed by the two flat strips of half-width `1/4` around the first two coordinate
axes, in the plane where the third coordinate vanishes. -/
def axisStrips : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4)}

/-- Outside the standard ball each of the three standard pictures is the cross of the two axis
strips. -/
theorem Tile.mem_picture_iff_of_notMem_standardBall (τ : Tile) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ standardBall) : q ∈ τ.picture ↔ q ∈ axisStrips := by
  have hq' : 3 < |q 0| ∨ 3 < |q 1| ∨ 3 < |q 2| := by
    by_contra hcon
    push Not at hcon
    apply hq
    intro k
    fin_cases k
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  cases τ with
  | cross =>
    simp only [Tile.picture, crossingTangle, axisStrips, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hh : |q 2| ≤ 1 := by
          rw [h2, abs_of_nonneg (hill_nonneg _)]
          exact hill_le_one _
        have h0 : 3 < |q 0| := by
          rcases hq' with h | h | h
          · exact h
          · linarith
          · linarith
        exact ⟨by rw [h2, hill_of_one_le (by linarith)], Or.inl h1⟩
      · have hh : |q 2| ≤ 1 := by
          rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
          exact hill_le_one _
        have h0 : 3 < |q 1| := by
          rcases hq' with h | h | h
          · linarith
          · exact h
          · linarith
        exact ⟨by rw [h2, hill_of_one_le (by linarith), neg_zero], Or.inr h1⟩
    · rintro ⟨h2, h1 | h1⟩
      · have h0 : 3 < |q 0| := by
          rcases hq' with h | h | h
          · exact h
          · linarith
          · rw [h2, abs_zero] at h
            linarith
        exact Or.inl ⟨h1, by rw [h2, hill_of_one_le (by linarith)]⟩
      · have h0 : 3 < |q 1| := by
          rcases hq' with h | h | h
          · linarith
          · exact h
          · rw [h2, abs_zero] at h
            linarith
        exact Or.inr ⟨h1, by rw [h2, hill_of_one_le (by linarith), neg_zero]⟩
  | zero =>
    simp only [Tile.picture, zeroSmoothing, axisStrips, mem_ofPred_eq]
    refine and_congr_right fun h2 => ?_
    have hq'' : 3 < |q 0| ∨ 3 < |q 1| := by
      rcases hq' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h2, abs_zero] at h
        linarith
    constructor
    · intro h
      rcases le_or_gt (3 / 2) |q 0 + q 1| with hs | hs
      · rw [smoothAbs_eq_abs_of_le hs] at h
        rw [abs_le] at h
        rcases hq'' with h0 | h0
        · left
          rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
            rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
            rcases abs_cases (q 0) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
            rcases abs_cases (q 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
            rw [e1, e2] at h <;> rw [e3] at h0 <;> rw [e4] <;> linarith [h.1, h.2]
        · right
          rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
            rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
            rcases abs_cases (q 0) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
            rcases abs_cases (q 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
            rw [e1, e2] at h <;> rw [e4] at h0 <;> rw [e3] <;> linarith [h.1, h.2]
      · exfalso
        have h3 := smoothAbs_le (q 0 + q 1)
        rw [abs_le] at h
        have h4 : |q 1 - q 0| ≤ 3 := by linarith [h.2]
        rw [abs_lt] at hs
        rw [abs_le] at h4
        rcases hq'' with h0 | h0
        · rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h4.1, h4.2, hs.1, hs.2]
        · rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h4.1, h4.2, hs.1, hs.2]
    · intro h
      have hs : 3 / 2 ≤ |q 0 + q 1| := by
        rcases h with h1 | h1 <;> rcases hq'' with h0 | h0
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rw [le_abs]
          rcases h0 with h0 | h0
          · left; linarith [h1.1]
          · right; linarith [h1.2]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h1.1, h1.2]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h1.1, h1.2]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rw [le_abs]
          rcases h0 with h0 | h0
          · left; linarith [h1.1]
          · right; linarith [h1.2]
      rw [smoothAbs_eq_abs_of_le hs, abs_le]
      rcases h with h1 | h1
      · rw [abs_le] at h1
        rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] <;> constructor <;> linarith [h1.1, h1.2]
      · rw [abs_le] at h1
        rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] <;> constructor <;> linarith [h1.1, h1.2]
  | infty =>
    simp only [Tile.picture, inftySmoothing, axisStrips, mem_ofPred_eq]
    refine and_congr_right fun h2 => ?_
    have hq'' : 3 < |q 0| ∨ 3 < |q 1| := by
      rcases hq' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h2, abs_zero] at h
        linarith
    constructor
    · intro h
      rcases le_or_gt (3 / 2) |q 1 - q 0| with hs | hs
      · rw [smoothAbs_eq_abs_of_le hs] at h
        rw [abs_le] at h
        rcases hq'' with h0 | h0
        · left
          rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
            rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
            rcases abs_cases (q 0) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
            rcases abs_cases (q 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
            rw [e1, e2] at h <;> rw [e3] at h0 <;> rw [e4] <;> linarith [h.1, h.2]
        · right
          rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
            rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
            rcases abs_cases (q 0) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
            rcases abs_cases (q 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
            rw [e1, e2] at h <;> rw [e4] at h0 <;> rw [e3] <;> linarith [h.1, h.2]
      · exfalso
        have h3 := smoothAbs_le (q 1 - q 0)
        rw [abs_le] at h
        have h4 : |q 0 + q 1| ≤ 3 := by linarith [h.2]
        rw [abs_lt] at hs
        rw [abs_le] at h4
        rcases hq'' with h0 | h0
        · rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h4.1, h4.2, hs.1, hs.2]
        · rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h4.1, h4.2, hs.1, hs.2]
    · intro h
      have hs : 3 / 2 ≤ |q 1 - q 0| := by
        rcases h with h1 | h1 <;> rcases hq'' with h0 | h0
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rw [le_abs]
          rcases h0 with h0 | h0
          · right; linarith [h1.2]
          · left; linarith [h1.1]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h1.1, h1.2]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rcases h0 with h0 | h0 <;> linarith [h1.1, h1.2]
        · rw [abs_le] at h1
          rw [lt_abs] at h0
          rw [le_abs]
          rcases h0 with h0 | h0
          · left; linarith [h1.1]
          · right; linarith [h1.2]
      rw [smoothAbs_eq_abs_of_le hs, abs_le]
      rcases h with h1 | h1
      · rw [abs_le] at h1
        rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] <;> constructor <;> linarith [h1.1, h1.2]
      · rw [abs_le] at h1
        rcases abs_cases (q 1 - q 0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (q 0 + q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] <;> constructor <;> linarith [h1.1, h1.2]

/-- The grid link of the state `σ` at scale `l`, upstairs in `ℝ³`: in the closed unit square
about the grid point `(a, b)` of the plane of the first two coordinates it is the picture of the
tile `σ (a, b)`, scaled by `l` and centred at `(a, b, 0)`.  For `l < 1/6` the picture is the cross
of the two axis strips near the edges of the square, so that neighbouring squares fit together
and the grid points are joined by straight flat strips of half-width `l / 4` along the grid
lines. -/
def gridSet (l : ℝ) (σ : ℤ × ℤ → Tile) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0]) ∈
    (σ (round (p 0), round (p 1))).picture}

/-- Two integers within `1/2` of the same real number are at the same distance from it. -/
theorem abs_sub_intCast_eq_of_le_half {x : ℝ} {a a' : ℤ} (ha : |x - a| ≤ 1 / 2)
    (ha' : |x - a'| ≤ 1 / 2) : |x - a| = |x - a'| := by
  rcases eq_or_ne a a' with rfl | hne
  · rfl
  · have h1 : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
      have h : (1 : ℤ) ≤ |a - a'| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast h
    have h2 : |(a : ℝ) - a'| ≤ |x - a'| + |x - a| := by
      have h : (a : ℝ) - a' = (x - a') - (x - a) := by ring
      rw [h]
      exact abs_sub _ _
    linarith

/-- Two distinct integers within `1/2` of the same real number are both at distance `1/2` from
it. -/
theorem abs_sub_intCast_eq_half {x : ℝ} {a a' : ℤ} (ha : |x - a| ≤ 1 / 2)
    (ha' : |x - a'| ≤ 1 / 2) (hne : a ≠ a') : |x - a| = 1 / 2 := by
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
    have h : (1 : ℤ) ≤ |a - a'| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast h
  have h2 : |(a : ℝ) - a'| ≤ |x - a'| + |x - a| := by
    have h : (a : ℝ) - a' = (x - a') - (x - a) := by ring
    rw [h]
    exact abs_sub _ _
  linarith

/-- A point seen from a grid point at scale `l` lies in the standard ball exactly when its three
coordinates relative to the grid point are at most `3 l` in absolute value. -/
theorem smul_sub_mem_standardBall_iff {l : ℝ} (hl : 0 < l) (p : EuclideanSpace ℝ (Fin 3))
    (a b : ℝ) : l⁻¹ • (p - !₂[a, b, 0]) ∈ standardBall ↔
      |p 0 - a| ≤ 3 * l ∧ |p 1 - b| ≤ 3 * l ∧ |p 2| ≤ 3 * l := by
  have key : ∀ x : ℝ, |l⁻¹ * x| ≤ 3 ↔ |x| ≤ 3 * l := by
    intro x
    rw [abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl, mul_comm]
  have e0 : (l⁻¹ • (p - !₂[a, b, 0])) 0 = l⁻¹ * (p 0 - a) := by simp
  have e1 : (l⁻¹ • (p - !₂[a, b, 0])) 1 = l⁻¹ * (p 1 - b) := by simp
  have e2 : (l⁻¹ • (p - !₂[a, b, 0])) 2 = l⁻¹ * p 2 := by simp
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨(key _).1 h0, (key _).1 h1, (key _).1 h2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    · exact e0 ▸ (key _).2 h0
    · exact e1 ▸ (key _).2 h1
    · exact e2 ▸ (key _).2 h2

/-- A point seen from a grid point at scale `l` lies on the cross of the axis strips exactly when
it has height `0` and lies within `l / 4` of one of the two grid lines through the grid point. -/
theorem smul_sub_mem_axisStrips_iff {l : ℝ} (hl : 0 < l) (p : EuclideanSpace ℝ (Fin 3))
    (a b : ℝ) : l⁻¹ • (p - !₂[a, b, 0]) ∈ axisStrips ↔
      p 2 = 0 ∧ (|p 1 - b| ≤ l / 4 ∨ |p 0 - a| ≤ l / 4) := by
  have key : ∀ x : ℝ, |l⁻¹ * x| ≤ 1 / 4 ↔ |x| ≤ l / 4 := by
    intro x
    rw [abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
    constructor <;> intro h <;> linarith
  have key2 : l⁻¹ * p 2 = 0 ↔ p 2 = 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (inv_pos.2 hl).ne'
      · exact h
    · intro h
      rw [h, mul_zero]
  have e0 : (l⁻¹ • (p - !₂[a, b, 0])) 0 = l⁻¹ * (p 0 - a) := by simp
  have e1 : (l⁻¹ • (p - !₂[a, b, 0])) 1 = l⁻¹ * (p 1 - b) := by simp
  have e2 : (l⁻¹ • (p - !₂[a, b, 0])) 2 = l⁻¹ * p 2 := by simp
  simp only [axisStrips, mem_ofPred_eq]
  rw [e0, e1, e2, key2, key, key]

/-- In the closed unit square about the grid point `(a, b)`, the grid link of a state at a scale
`l < 1/6` is the picture of the tile at `(a, b)`, scaled by `l` and centred at `(a, b, 0)`.  On
the edges of the square the pictures of the neighbouring tiles agree, all being the cross of the
axis strips there. -/
theorem mem_gridSet_iff {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (σ : ℤ × ℤ → Tile)
    {p : EuclideanSpace ℝ (Fin 3)} {a b : ℤ} (ha : |p 0 - a| ≤ 1 / 2) (hb : |p 1 - b| ≤ 1 / 2) :
    p ∈ gridSet l σ ↔ l⁻¹ • (p - !₂[(a : ℝ), (b : ℝ), 0]) ∈ (σ (a, b)).picture := by
  have ha' : |p 0 - round (p 0)| ≤ 1 / 2 := abs_sub_round (p 0)
  have hb' : |p 1 - round (p 1)| ≤ 1 / 2 := abs_sub_round (p 1)
  by_cases hab : round (p 0) = a ∧ round (p 1) = b
  · simp only [gridSet, mem_ofPred_eq]
    rw [hab.1, hab.2]
  · have hout : ∀ a₁ b₁ a₂ b₂ : ℤ, |p 0 - a₁| ≤ 1 / 2 → |p 1 - b₁| ≤ 1 / 2 →
        |p 0 - a₂| ≤ 1 / 2 → |p 1 - b₂| ≤ 1 / 2 → ¬ (a₁ = a₂ ∧ b₁ = b₂) →
        l⁻¹ • (p - !₂[(a₁ : ℝ), (b₁ : ℝ), 0]) ∉ standardBall := by
      intro a₁ b₁ a₂ b₂ h1 h2 h3 h4 hne hmem
      rw [smul_sub_mem_standardBall_iff hl] at hmem
      by_cases hE : a₁ = a₂
      · have hb12 : b₁ ≠ b₂ := fun h => hne ⟨hE, h⟩
        have := abs_sub_intCast_eq_half h2 h4 hb12
        linarith [hmem.2.1]
      · have := abs_sub_intCast_eq_half h1 h3 hE
        linarith [hmem.1]
    have hne' : ¬ (a = round (p 0) ∧ b = round (p 1)) := fun h => hab ⟨h.1.symm, h.2.symm⟩
    simp only [gridSet, mem_ofPred_eq]
    rw [Tile.mem_picture_iff_of_notMem_standardBall _ (hout _ _ _ _ ha' hb' ha hb hab),
      Tile.mem_picture_iff_of_notMem_standardBall _ (hout _ _ _ _ ha hb ha' hb' hne'),
      smul_sub_mem_axisStrips_iff hl, smul_sub_mem_axisStrips_iff hl,
      abs_sub_intCast_eq_of_le_half ha' ha, abs_sub_intCast_eq_of_le_half hb' hb]

/-- Where the state carries a crossing, the grid link consists of the strip of half-width `l / 4`
along the first grid line at the height of the train of hills, and of the strip along the second
grid line at the opposite height. -/
theorem mem_gridSet_iff_of_cross {l : ℝ} (hl : 0 < l) {σ : ℤ × ℤ → Tile}
    {p : EuclideanSpace ℝ (Fin 3)} (h : σ (round (p 0), round (p 1)) = Tile.cross) :
    p ∈ gridSet l σ ↔ (|p 1 - round (p 1)| ≤ l / 4 ∧ p 2 = l * hillWave l (p 0)) ∨
      (|p 0 - round (p 0)| ≤ l / 4 ∧ p 2 = -(l * hillWave l (p 1))) := by
  have e0 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 0 =
      l⁻¹ * (p 0 - round (p 0)) := by simp
  have e1 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 1 =
      l⁻¹ * (p 1 - round (p 1)) := by simp
  have e2 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 2 = l⁻¹ * p 2 := by simp
  have key : ∀ x : ℝ, |l⁻¹ * x| ≤ 1 / 4 ↔ |x| ≤ l / 4 := by
    intro x
    rw [abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
    constructor <;> intro h <;> linarith
  have key2 : ∀ x y : ℝ, l⁻¹ * x = y ↔ x = l * y := by
    intro x y
    rw [inv_mul_eq_iff_eq_mul₀ hl.ne']
  simp only [gridSet, mem_ofPred_eq]
  rw [h]
  simp only [Tile.picture, crossingTangle, mem_union, mem_ofPred_eq]
  rw [e0, e1, e2, key, key, key2, key2, inv_mul_eq_div, inv_mul_eq_div, mul_neg]
  rfl

/-- Where the state carries a `0`-smoothing, the grid link is the strip of height `l` around the
two branches of the rounded corner in the diagonal coordinates of the grid point. -/
theorem mem_gridSet_iff_of_zero {l : ℝ} (hl : 0 < l) {σ : ℤ × ℤ → Tile}
    {p : EuclideanSpace ℝ (Fin 3)} (h : σ (round (p 0), round (p 1)) = Tile.zero) :
    p ∈ gridSet l σ ↔ p 2 = 0 ∧
      |(|(p 1 - round (p 1)) - (p 0 - round (p 0))|) -
        corner l ((p 0 - round (p 0)) + (p 1 - round (p 1)))| ≤ l / 2 := by
  have e0 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 0 =
      l⁻¹ * (p 0 - round (p 0)) := by simp
  have e1 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 1 =
      l⁻¹ * (p 1 - round (p 1)) := by simp
  have e2 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 2 = l⁻¹ * p 2 := by simp
  have key2 : l⁻¹ * p 2 = 0 ↔ p 2 = 0 := by
    rw [inv_mul_eq_iff_eq_mul₀ hl.ne', mul_zero]
  simp only [gridSet, mem_ofPred_eq]
  rw [h]
  simp only [Tile.picture, zeroSmoothing, mem_ofPred_eq]
  rw [e0, e1, e2, key2]
  refine and_congr_right fun _ => ?_
  have h1 : ∀ X Y : ℝ, |l⁻¹ * Y - l⁻¹ * X| - smoothAbs (l⁻¹ * X + l⁻¹ * Y) =
      l⁻¹ * (|Y - X| - corner l (X + Y)) := by
    intro X Y
    have ha : |l⁻¹ * Y - l⁻¹ * X| = l⁻¹ * |Y - X| := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hl)]
    have hb : smoothAbs (l⁻¹ * X + l⁻¹ * Y) = l⁻¹ * corner l (X + Y) := by
      unfold corner
      rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, ← mul_add, inv_mul_eq_div]
    rw [ha, hb, mul_sub]
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
  constructor <;> intro h <;> linarith

/-- Where the state carries an `∞`-smoothing, the grid link is the strip of height `l` around the
two branches of the rounded corner in the other diagonal coordinates of the grid point. -/
theorem mem_gridSet_iff_of_infty {l : ℝ} (hl : 0 < l) {σ : ℤ × ℤ → Tile}
    {p : EuclideanSpace ℝ (Fin 3)} (h : σ (round (p 0), round (p 1)) = Tile.infty) :
    p ∈ gridSet l σ ↔ p 2 = 0 ∧
      |(|(p 0 - round (p 0)) + (p 1 - round (p 1))|) -
        corner l ((p 1 - round (p 1)) - (p 0 - round (p 0)))| ≤ l / 2 := by
  have e0 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 0 =
      l⁻¹ * (p 0 - round (p 0)) := by simp
  have e1 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 1 =
      l⁻¹ * (p 1 - round (p 1)) := by simp
  have e2 : (l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0])) 2 = l⁻¹ * p 2 := by simp
  have key2 : l⁻¹ * p 2 = 0 ↔ p 2 = 0 := by
    rw [inv_mul_eq_iff_eq_mul₀ hl.ne', mul_zero]
  simp only [gridSet, mem_ofPred_eq]
  rw [h]
  simp only [Tile.picture, inftySmoothing, mem_ofPred_eq]
  rw [e0, e1, e2, key2]
  refine and_congr_right fun _ => ?_
  have h1 : ∀ X Y : ℝ, |l⁻¹ * X + l⁻¹ * Y| - smoothAbs (l⁻¹ * Y - l⁻¹ * X) =
      l⁻¹ * (|X + Y| - corner l (Y - X)) := by
    intro X Y
    have ha : |l⁻¹ * X + l⁻¹ * Y| = l⁻¹ * |X + Y| := by
      rw [← mul_add, abs_mul, abs_of_pos (inv_pos.2 hl)]
    have hb : smoothAbs (l⁻¹ * Y - l⁻¹ * X) = l⁻¹ * corner l (Y - X) := by
      unfold corner
      rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, ← mul_sub, inv_mul_eq_div]
    rw [ha, hb, mul_sub]
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
  constructor <;> intro h <;> linarith

/-- The grid link of a state is invariant under the integer translations which preserve the
state. -/
theorem add_mem_gridSet_iff (l : ℝ) {σ : ℤ × ℤ → Tile} {m n : ℤ}
    (hσ : ∀ a b, σ (a + m, b + n) = σ (a, b)) (p : EuclideanSpace ℝ (Fin 3)) :
    p + !₂[(m : ℝ), (n : ℝ), 0] ∈ gridSet l σ ↔ p ∈ gridSet l σ := by
  have h0 : (p + !₂[(m : ℝ), (n : ℝ), 0]) 0 = p 0 + m := by simp
  have h1 : (p + !₂[(m : ℝ), (n : ℝ), 0]) 1 = p 1 + n := by simp
  simp only [gridSet, mem_ofPred_eq]
  rw [h0, h1, round_add_intCast, round_add_intCast, hσ]
  have hv : p + !₂[(m : ℝ), (n : ℝ), 0] -
      !₂[((round (p 0) + m : ℤ) : ℝ), ((round (p 1) + n : ℤ) : ℝ), 0] =
      p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0] := by
    ext k
    fin_cases k <;> simp
  rw [hv]

/-- The part of the grid link of a state in the cube of scale `l` about a grid point is the
picture of the tile at that grid point. -/
theorem add_smul_mem_gridSet_iff {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (σ : ℤ × ℤ → Tile)
    (a b : ℤ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    !₂[(a : ℝ), (b : ℝ), 0] + l • q ∈ gridSet l σ ↔ q ∈ (σ (a, b)).picture := by
  have h0 : |(!₂[(a : ℝ), (b : ℝ), 0] + l • q) 0 - a| ≤ 1 / 2 := by
    have h : (!₂[(a : ℝ), (b : ℝ), 0] + l • q) 0 - a = l * q 0 := by simp
    rw [h, abs_mul, abs_of_pos hl]
    nlinarith [hq 0, abs_nonneg (q 0)]
  have h1 : |(!₂[(a : ℝ), (b : ℝ), 0] + l • q) 1 - b| ≤ 1 / 2 := by
    have h : (!₂[(a : ℝ), (b : ℝ), 0] + l • q) 1 - b = l * q 1 := by simp
    rw [h, abs_mul, abs_of_pos hl]
    nlinarith [hq 1, abs_nonneg (q 1)]
  rw [mem_gridSet_iff hl hl' σ h0 h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl.ne',
    one_smul]

/-- The grid link of a state meets the cube of scale `l` about a grid point in the picture of the
tile at that grid point. -/
theorem gridSet_inter_image_standardBall {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6)
    (σ : ℤ × ℤ → Tile) (a b : ℤ) :
    gridSet l σ ∩ (fun q => !₂[(a : ℝ), (b : ℝ), 0] + l • q) '' standardBall =
      (fun q => !₂[(a : ℝ), (b : ℝ), 0] + l • q) '' ((σ (a, b)).picture ∩ standardBall) := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    exact ⟨q, ⟨(add_smul_mem_gridSet_iff hl hl' σ a b hq).1 hp, hq⟩, rfl⟩
  · rintro ⟨q, ⟨hq1, hq⟩, rfl⟩
    exact ⟨(add_smul_mem_gridSet_iff hl hl' σ a b hq).2 hq1, q, hq, rfl⟩

/-- If the state `σ` is invariant under the translations of the subgroup `Γ` of the integer grid
of the plane, its grid link is saturated under `Γ`. -/
theorem saturation_gridSet {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}
    (hΓ : ∀ γ ∈ Γ, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0]) (l : ℝ) {σ : ℤ × ℤ → Tile}
    (hσ : ∀ m n : ℤ, !₂[(m : ℝ), (n : ℝ), 0] ∈ Γ → ∀ a b, σ (a + m, b + n) = σ (a, b)) :
    saturation Γ (gridSet l σ) = gridSet l σ := by
  refine Subset.antisymm ?_ (subset_saturation Γ _)
  rintro p ⟨γ, hγ, hp⟩
  obtain ⟨m, n, rfl⟩ := hΓ γ hγ
  exact (add_mem_gridSet_iff l (hσ m n hγ) p).1 hp

/-- Two states which agree away from the `Γ`-orbit of the grid point `(a₀, b₀)` have the same
grid link outside the `Γ`-translates of the cube of scale `l` about that grid point. -/
theorem gridSet_diff_saturation_eq {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} {l : ℝ}
    (hl : 0 < l) {σ σ' : ℤ × ℤ → Tile} (a₀ b₀ : ℤ)
    (h : ∀ a b : ℤ, !₂[((a - a₀ : ℤ) : ℝ), ((b - b₀ : ℤ) : ℝ), 0] ∉ Γ → σ (a, b) = σ' (a, b)) :
    gridSet l σ \ saturation Γ ((fun q => !₂[(a₀ : ℝ), (b₀ : ℝ), 0] + l • q) '' standardBall) =
      gridSet l σ' \
        saturation Γ ((fun q => !₂[(a₀ : ℝ), (b₀ : ℝ), 0] + l • q) '' standardBall) := by
  have key : ∀ p : EuclideanSpace ℝ (Fin 3),
      p ∉ saturation Γ ((fun q => !₂[(a₀ : ℝ), (b₀ : ℝ), 0] + l • q) '' standardBall) →
      (p ∈ gridSet l σ ↔ p ∈ gridSet l σ') := by
    intro p hp
    simp only [gridSet, mem_ofPred_eq]
    by_cases hΓ : !₂[((round (p 0) - a₀ : ℤ) : ℝ), ((round (p 1) - b₀ : ℤ) : ℝ), 0] ∈ Γ
    · have hout : l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0]) ∉ standardBall := by
        intro hmem
        apply hp
        refine ⟨-!₂[((round (p 0) - a₀ : ℤ) : ℝ), ((round (p 1) - b₀ : ℤ) : ℝ), 0],
          Γ.neg_mem hΓ, l⁻¹ • (p - !₂[(round (p 0) : ℝ), (round (p 1) : ℝ), 0]), hmem, ?_⟩
        simp only
        rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
        ext k
        fin_cases k <;> simp <;> ring
      rw [Tile.mem_picture_iff_of_notMem_standardBall _ hout,
        Tile.mem_picture_iff_of_notMem_standardBall _ hout]
    · rw [h _ _ hΓ]
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(key p h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(key p h2).2 h1, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Skein triples of grid links.  Let `π` be an orientation-preserving covering of a 3-manifold
by `ℝ³` whose deck lattice `Γ` lies in the integer grid of the plane of the first two
coordinates, and let three `Γ`-invariant states carry a crossing, its `0`-smoothing and its
`∞`-smoothing at the grid point `(a₀, b₀)` and agree away from the `Γ`-orbit of that grid point.
If the grid link of the first state is swept out, modulo `Γ`, by a family of bands of which the
two strips of the crossing at `(a₀, b₀)` are lengthwise pieces up to translation by elements of
`Γ`, then the images of the three grid links form a skein triple. -/
theorem IsLatticeCover.isSkeinTriple_of_gridSet {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6)
    (hΓ : ∀ γ ∈ Γ, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0])
    {σp σ0 σi : ℤ × ℤ → Tile}
    (hper0 : ∀ m n : ℤ, !₂[(m : ℝ), (n : ℝ), 0] ∈ Γ → ∀ a b, σ0 (a + m, b + n) = σ0 (a, b))
    (hperi : ∀ m n : ℤ, !₂[(m : ℝ), (n : ℝ), 0] ∈ Γ → ∀ a b, σi (a + m, b + n) = σi (a, b))
    (a₀ b₀ : ℤ) (hp : σp (a₀, b₀) = Tile.cross) (h0 : σ0 (a₀, b₀) = Tile.zero)
    (hi : σi (a₀, b₀) = Tile.infty)
    (hoff0 : ∀ a b : ℤ, !₂[((a - a₀ : ℤ) : ℝ), ((b - b₀ : ℤ) : ℝ), 0] ∉ Γ →
      σp (a, b) = σ0 (a, b))
    (hoffi : ∀ a b : ℤ, !₂[((a - a₀ : ℤ) : ℝ), ((b - b₀ : ℤ) : ℝ), 0] ∉ Γ →
      σp (a, b) = σi (a, b))
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod Γ b)
    (hsat : saturation Γ (bandSet b) = gridSet l σp)
    (hover : ∃ (i : Fin n) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
      ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (t₀ + v * t, e * s) - (!₂[(a₀ : ℝ), (b₀ : ℝ), 0] + l • overStrip (t, s)) ∈ Γ)
    (hunder : ∃ (i : Fin n) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
      ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (t₀ + v * t, e * s) - (!₂[(a₀ : ℝ), (b₀ : ℝ), 0] + l • underStrip (t, s)) ∈ Γ)
    {Lp L0 Li : FramedLink I M} (hLp : (Lp : Set M) = π '' bandSet b)
    (hL0 : (L0 : Set M) = π '' gridSet l σ0) (hLi : (Li : Set M) = π '' gridSet l σi) :
    IsSkeinTriple o Lp L0 Li := by
  have hΓ' : ∀ γ ∈ Γ, γ ≠ 0 → ∃ k, 6 * l < |γ k| := by
    intro γ hγ hne
    obtain ⟨m, n, rfl⟩ := hΓ γ hγ
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by
        rintro rfl
        apply hne
        rw [hm]
        ext k
        fin_cases k <;> simp
      refine ⟨1, ?_⟩
      have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h' : (!₂[(m : ℝ), (n : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 1 = n := by simp
      rw [h']
      linarith
    · refine ⟨0, ?_⟩
      have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have h' : (!₂[(m : ℝ), (n : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 0 = m := by simp
      rw [h']
      linarith
  refine hπ.isSkeinTriple ho !₂[(a₀ : ℝ), (b₀ : ℝ), 0] hl hΓ' hb hover hunder hLp hL0 hLi ?_ ?_ ?_
    ?_ ?_
  · rw [hsat, gridSet_inter_image_standardBall hl hl', hp]
    rfl
  · rw [saturation_gridSet hΓ l hper0, gridSet_inter_image_standardBall hl hl', h0]
    rfl
  · rw [saturation_gridSet hΓ l hperi, gridSet_inter_image_standardBall hl hl', hi]
    rfl
  · rw [hsat, saturation_gridSet hΓ l hper0]
    exact gridSet_diff_saturation_eq hl a₀ b₀ hoff0
  · rw [hsat, saturation_gridSet hΓ l hperi]
    exact gridSet_diff_saturation_eq hl a₀ b₀ hoffi

end Skein
