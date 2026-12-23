/-
Vertical ribbons along the square grid of `ℝ³`, and the crossing tangle of a thickened surface
covered with deck lattice `ℤ² × 0` together with its two smoothings; the upright curl of the
thickened plane and the framing relation for tangles.
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.Kink.Twist
import Canon.Lemmas.Skein.RibbonGridLink
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.Algebra
import Canon.Skein.Relative

/-!
# Ribbons on the square grid

Let `π` be a covering of a thickened surface `S × ℝ` by `ℝ³` with deck group the lattice
`ℤ² × 0`, for instance the covering of the thickened torus.  The vertical ribbons over the two
coordinate axes, at the same mean height, the first rising and the second dipping over the
integer points, project to a boundary tangle without ends whose two components cross once.  The
vertical ribbons over the two staircases through the integer points project to its two
smoothings.  This file writes these ribbons in the coordinates of `ℝ³` and proves that, in a
cube about the base point, the three tangles are the standard crossing of two vertical ribbons
and its two smoothings, and that they coincide outside the cube.

The standard pictures of vertical ribbons are written out as sets of points, so that the results
can be used beneath the file that names them.

## Main definitions and results

* `Skein.RibbonGrid.isBandFamilyMod_cross`, `Skein.RibbonGrid.isBandFamilyMod_stair`: the
  ribbons are bands modulo the lattice.
* `Skein.RibbonGrid.saturation_cross`, `Skein.RibbonGrid.saturation_stair`: their lattice
  translates.
* `Skein.RibbonGrid.plus`, `Skein.RibbonGrid.zero`, `Skein.RibbonGrid.infty`: the crossing tangle
  and its two smoothings, as stated boundary tangles without ends.
* `Skein.RibbonGrid.exists_chart`: the three tangles differ by the standard crossing of vertical
  ribbons and its two smoothings inside an oriented coordinate ball.
* `Skein.RibbonGrid.mem_plus_iff`, `Skein.RibbonGrid.mem_zero_iff`,
  `Skein.RibbonGrid.mem_infty_iff`: the points of the three tangles in the coordinates of the
  covering.
* `Skein.RibbonGrid.torusCover`: the covering of the thickened torus, with
  `Skein.RibbonGrid.isLatticeCover_torusCover` and `Skein.RibbonGrid.preserves_torusCover`.
* `Skein.RibbonGrid.coe_plus_torusCover`, `Skein.RibbonGrid.coe_zero_torusCover`,
  `Skein.RibbonGrid.coe_infty_torusCover`: the points of the three tangles of the thickened
  torus, over the fundamental square.

## The upright curl

The second part of the file treats one crossing of a single ribbon with itself.  In the source of
the exponential polar covering `Skein.Kink.cover`, composed with the splitting of `ℝ³` into the
plane and the line, the vertical ribbon over the graph of the zigzag is a curl of the thickened
plane with one crossing; its two smoothings are the vertical ribbons over two concentric closed
curves and over one closed curve.  Each of these upright bands has the core of the corresponding
flat band of the kink of `ℝ³`, so it is isotopic to it, and the flat kink is isotopic to the
ribbon along a round circle whose direction makes one full turn.

* `Skein.RibbonCurl.planeCover`, `Skein.RibbonCurl.isLatticeCover_planeCover`: the covering.
* `Skein.RibbonCurl.ofLink`, `Skein.RibbonCurl.class_ofLink_eq`: framed links of a thickened
  surface as stated boundary tangles without ends, up to isotopy.
* `Skein.RibbonCurl.curlBand`, `Skein.RibbonCurl.zeroRibbons`, `Skein.RibbonCurl.inftyRibbon`:
  the upright bands of the curl and of its two smoothings.
* `Skein.RibbonCurl.side_of_comp`: a flat band and an upright band with the same core leave it
  to independent sides.
* `Skein.RibbonCurl.curl_triple`: the upright curl and its smoothings differ by the standard
  crossing of vertical ribbons and its two smoothings inside an oriented coordinate ball.
* `Skein.RibbonCurl.exists_twist_relation`: the framing relation `f K = -A³ f O` between the
  ribbon `K` making one full turn and the flat annulus `O`, for every function `f` on isotopy
  classes of tangles satisfying the skein relation and the trivial loop relation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace RibbonGrid

/-! ### Vertical ribbons along the grid -/

/-- Vertical ribbons over the two coordinate axes at the same mean height never meet modulo the
lattice `ℤ² × 0`, when the hills of the first and the dips of the second are higher than the
half-width of the ribbons. -/
theorem not_overBand_sub_underBand_mem {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) {r m z : ℝ}
    (hr : |r| < z * l) {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    overBand l 0 r m z (s, t) - underBand l 0 r m z (s', t') ∉ gridLattice := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩
  have ha' : s = a := by simpa [overBand, underBand] using ha
  have hb' : -s' = b := by simpa [overBand, underBand] using hb
  have h2' : m + t * r + z * (l * hillWave l s) - (m + t' * r - z * (l * hillWave l s')) = 0 := by
    simpa [overBand, underBand] using h2
  have hs : hillWave l s = 1 := by
    rw [hillWave_eq hl hl' a (by rw [ha']; simp), ha', sub_self, zero_div, hill_zero]
  have hs' : hillWave l s' = 1 := by
    have e : s' = ((-b : ℤ) : ℝ) := by push_cast; linarith
    rw [hillWave_eq hl hl' (-b) (by rw [e]; simp), e, sub_self, zero_div, hill_zero]
  rw [hs, hs'] at h2'
  have h3 : |(t - t') * r| ≤ 2 * |r| := by
    rw [abs_mul]
    have h4 : |t - t'| ≤ 2 := by
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg r)
  have h5 := abs_le.1 h3
  have h6 : (t - t') * r = -(2 * (z * l)) := by linarith
  linarith [h5.1]

/-- The two vertical ribbons of half-width `l / 4` over the coordinate axes, the first rising by
`l` and the second dipping by `l` at the integer points, form a family of bands modulo the
lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_cross {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    IsBandFamilyMod gridLattice ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1] := by
  have hl4 : l / 4 ≠ 0 := by positivity
  have hw : |(0 : ℝ)| < 1 / 2 := by norm_num
  have hr : |l / 4| < 1 * l := by
    rw [abs_of_pos (by positivity)]
    linarith
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    · exact contDiff_overBand hl hl' _ _ _ _
    · exact contDiff_underBand hl hl' _ _ _ _
  · fin_cases i
    · refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩ <;> simp [overBand, hillWave_add_one]
    · refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ?_⟩ <;> simp [underBand, hillWave_add_one]
  · fin_cases i
    · exact injective_fderiv_overBand hl hl' (Or.inr hl4) _ _ _
    · exact injective_fderiv_underBand hl hl' (Or.inr hl4) _ _ _
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, eq_of_overBand_sub_mem hw (Or.inr hl4) ht ht' h⟩
    · exact absurd h (not_overBand_sub_underBand_mem hl hl'.le hr ht ht')
    · refine absurd ?_
        (not_overBand_sub_underBand_mem hl hl'.le hr ht' ht (m := 0) (s := s') (s' := s))
      have := gridLattice.neg_mem h
      rwa [neg_sub] at this
    · exact ⟨rfl, eq_of_underBand_sub_mem hw (Or.inr hl4) ht ht' h⟩

/-- The vertical ribbon of half-width `l / 4` over the smoothed staircase of slope `(ε, 1)` is a
band modulo the lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_stair {ε l : ℝ} (hε : ε = 1 ∨ ε = -1) (hl : 0 < l) (hl' : l ≤ 1 / 4) :
    IsBandFamilyMod gridLattice ![stairBand ε l 1 0 (l / 4) 0] :=
  isBandFamilyMod_stairBand hε hl hl' (by simp) (by simp; positivity) (Or.inr (by positivity))

/-! ### The lattice translates of the ribbons -/

/-- The lattice translates of the two vertical ribbons over the axes: the points over a line
`q 1 ∈ ℤ` whose height is within `l / 4` of the train of hills in the first coordinate, and the
points over a line `q 0 ∈ ℤ` whose height is within `l / 4` of the train of dips in the second
coordinate. -/
theorem saturation_cross {l : ℝ} (hl : 0 < l) :
    saturation gridLattice (bandSet ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1]) =
      {q : EuclideanSpace ℝ (Fin 3) |
        (q 1 = round (q 1) ∧ |q 2 - l * hillWave l (q 0)| ≤ l / 4) ∨
          (q 0 = round (q 0) ∧ |q 2 + l * hillWave l (q 1)| ≤ l / 4)} := by
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  ext q
  rw [mem_saturation_gridLattice]
  simp only [bandSet_pair, mem_union, mem_ofPred_eq, overBand, underBand, vec3_eq_iff]
  constructor
  · rintro ⟨a, b, ⟨s, t, ht, h0, h1, h2⟩ | ⟨s, t, ht, h0, h1, h2⟩⟩
    · left
      have h0' : s = q 0 + a := by simpa using h0
      have h1' : q 1 = ((-b : ℤ) : ℝ) := by
        have : t * 0 = q 1 + b := by simpa using h1
        push_cast
        linarith
      have h2' : 0 + t * (l / 4) + 1 * (l * hillWave l s) = q 2 := by simpa using h2
      refine ⟨by rw [h1', round_intCast], ?_⟩
      rw [← h2', h0', hillWave_add_int]
      have : 0 + t * (l / 4) + 1 * (l * hillWave l (q 0)) - l * hillWave l (q 0) = t * (l / 4) := by
        ring
      rw [this, abs_mul, abs_of_pos hl4]
      exact mul_le_of_le_one_left hl4.le ht
    · right
      have h0' : q 0 = ((-a : ℤ) : ℝ) := by
        have : t * 0 = q 0 + a := by simpa using h0
        push_cast
        linarith
      have h1' : s = q 1 + b := by simpa using h1
      have h2' : 0 + t * (l / 4) - 1 * (l * hillWave l s) = q 2 := by simpa using h2
      refine ⟨by rw [h0', round_intCast], ?_⟩
      rw [← h2', h1', hillWave_add_int]
      have : 0 + t * (l / 4) - 1 * (l * hillWave l (q 1)) + l * hillWave l (q 1) = t * (l / 4) := by
        ring
      rw [this, abs_mul, abs_of_pos hl4]
      exact mul_le_of_le_one_left hl4.le ht
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hl4 h2
      refine ⟨0, -round (q 1), Or.inl ⟨q 0, t, ht, ?_, ?_, ?_⟩⟩
      · simp
      · simp only [mul_zero]
        push_cast
        linarith
      · rw [htr]
        simp
    · obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hl4 h2
      refine ⟨-round (q 0), 0, Or.inr ⟨q 1, t, ht, ?_, ?_, ?_⟩⟩
      · simp only [mul_zero]
        push_cast
        linarith
      · simp
      · rw [htr]
        simp

/-- The vertical ribbon over the smoothed staircase sweeps out the points of height at most
`l / 4` in absolute value over the graph of the smoothed triangle wave, in the diagonal
coordinates `q 1 + ε q 0` and `q 1 - ε q 0`. -/
theorem bandSet_stair {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l) :
    bandSet ![stairBand ε l 1 0 (l / 4) 0] =
      {q | |q 2| ≤ l / 4 ∧ q 1 - ε * q 0 = triWave l (q 1 + ε * q 0)} := by
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  have hεε : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  rw [bandSet_single]
  ext q
  simp only [mem_ofPred_eq, stairBand, vec3_eq_iff]
  constructor
  · rintro ⟨s, t, ht, h0, h1, h2⟩
    have h4 : ε * q 0 = (2 * s - (1 * triWave l (2 * s) + t * 0)) / 2 := by
      rw [← h0, ← mul_assoc, hεε, one_mul]
    have h5 : q 1 + ε * q 0 = 2 * s := by
      rw [h4, ← h1]
      ring
    refine ⟨?_, ?_⟩
    · rw [← h2, zero_add, abs_mul, abs_of_pos hl4]
      exact mul_le_of_le_one_left hl4.le ht
    · rw [h5, h4, ← h1]
      ring
  · rintro ⟨h2, h3⟩
    obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hl4 h2
    have h7 : 2 * ((q 1 + ε * q 0) / 2) = q 1 + ε * q 0 := by ring
    refine ⟨(q 1 + ε * q 0) / 2, t, ht, ?_, ?_, by linarith⟩
    · rw [h7, ← h3]
      have : ε * ((q 1 + ε * q 0 - (1 * (q 1 - ε * q 0) + t * 0)) / 2) = ε * ε * q 0 := by ring
      rw [this, hεε, one_mul]
    · rw [h7, ← h3]
      ring

/-- The arithmetic behind the lattice translates of the ribbon over the staircase.  For diagonal
coordinates `P`, `Q` of a point of the unit square centred at the origin, some translate by
integers `n₁`, `n₂` of the same parity lies on the graph of the smoothed triangle wave exactly
when the point lies on one of the two rounded corners at the origin. -/
theorem stair_saturation_core {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) {P Q : ℝ}
    (hPQ : |P| + |Q| ≤ 1) :
    (∃ n₁ n₂ b : ℤ, n₁ + n₂ = 2 * b ∧ Q + n₂ = triWave l (P + n₁)) ↔ |Q| = corner l P := by
  have hl4 : l ≤ 1 / 4 := by linarith
  have hl23 : l ≤ 2 / 3 := by linarith
  have hT := triWave_mem hl hl4 P
  have hQ1 : |Q| ≤ 1 := by linarith [abs_nonneg P]
  have hQ := abs_le.1 hQ1
  constructor
  · rintro ⟨n₁, n₂, b, hb, h⟩
    have hQT : |Q| = triWave l P := by
      rcases Int.even_or_odd' n₁ with ⟨k, hk | hk⟩
      · have h1 : triWave l (P + n₁) = triWave l P := by
          rw [hk]
          push_cast
          exact triWave_add_two_mul_int l P k
        rw [h1] at h
        have hn : n₂ = 0 := by
          have h3 : n₂ = 2 * (b - k) := by omega
          have h4 : b - k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h5 | h5
            · have h6 : ((b - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k : ℤ) : ℝ) := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2]
            · have h6 : (1 : ℝ) ≤ ((b - k : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k : ℤ) : ℝ) := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2]
          rw [h3, h4]
          simp
        rw [hn] at h
        push_cast at h
        have hQ0 : 0 ≤ Q := by linarith [hT.1]
        rw [abs_of_nonneg hQ0]
        linarith
      · have h1 : triWave l (P + n₁) = 1 - triWave l P := by
          rw [hk]
          push_cast
          rw [show P + (2 * (k : ℝ) + 1) = P + 1 + 2 * (k : ℝ) by ring, triWave_add_two_mul_int,
            triWave_add_one hl hl4]
        rw [h1] at h
        have hn : n₂ = 1 := by
          have h3 : n₂ = 2 * (b - k - 1) + 1 := by omega
          have h4 : b - k - 1 = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h5 | h5
            · have h6 : ((b - k - 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k - 1 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2]
            · have h6 : (1 : ℝ) ≤ ((b - k - 1 : ℤ) : ℝ) := by
                exact_mod_cast Int.add_one_le_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k - 1 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2]
          rw [h3, h4]
          simp
        rw [hn] at h
        push_cast at h
        have hQ0 : Q ≤ 0 := by linarith [hT.1]
        rw [abs_of_nonpos hQ0]
        linarith
    have hnear : |P| ≤ 1 - 3 / 2 * l → triWave l P = corner l P := by
      intro hP
      have h1 := triWave_near_even hl hl23 0 (U := P) (by simpa using hP)
      simpa using h1
    by_cases hP : |P| ≤ 1 - 3 / 2 * l
    · rwa [hnear hP] at hQT
    · exfalso
      rw [not_le] at hP
      have hTbig : 1 - 5 / 2 * l ≤ triWave l P := by
        rcases le_or_gt 0 P with h0 | h0
        · rw [abs_of_nonneg h0] at hP
          have hP1 : P ≤ 1 := by
            have := abs_nonneg Q
            have := le_abs_self P
            linarith
          have h1 : |P - (2 * ((0 : ℤ) : ℝ) + 1)| ≤ 1 - 3 / 2 * l := by
            rw [abs_le]
            constructor <;> push_cast <;> linarith
          have h4 := triWave_near_odd hl hl23 0 h1
          have e : P - (2 * ((0 : ℤ) : ℝ) + 1) = P - 1 := by
            push_cast
            ring
          rw [e] at h4
          have h2 := corner_le hl (P - 1)
          have h3 : |P - 1| ≤ 3 / 2 * l := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        · rw [abs_of_neg h0] at hP
          have hP1 : -1 ≤ P := by
            have := abs_nonneg Q
            have := neg_abs_le P
            linarith
          have h1 : |P - (2 * ((-1 : ℤ) : ℝ) + 1)| ≤ 1 - 3 / 2 * l := by
            rw [abs_le]
            constructor <;> push_cast <;> linarith
          have h4 := triWave_near_odd hl hl23 (-1) h1
          have e : P - (2 * ((-1 : ℤ) : ℝ) + 1) = P + 1 := by
            push_cast
            ring
          rw [e] at h4
          have h2 := corner_le hl (P + 1)
          have h3 : |P + 1| ≤ 3 / 2 * l := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
      linarith
  · intro h
    have hP : |P| ≤ 1 - 3 / 2 * l := by
      by_contra hP
      rw [not_le] at hP
      have := abs_le_corner hl P
      linarith
    have hTc : triWave l P = corner l P := by
      have h1 := triWave_near_even hl hl23 0 (U := P) (by simpa using hP)
      simpa using h1
    rcases le_or_gt 0 Q with h0 | h0
    · refine ⟨0, 0, 0, by ring, ?_⟩
      rw [abs_of_nonneg h0] at h
      simpa [hTc] using h
    · refine ⟨1, 1, 1, by ring, ?_⟩
      rw [abs_of_neg h0] at h
      push_cast
      rw [triWave_add_one hl hl4, hTc]
      linarith

/-- The lattice translates of the vertical ribbon over the staircase of slope `(ε, 1)`: in terms
of the offsets `X = q 0 - round (q 0)` and `Y = q 1 - round (q 1)` from the nearest integer
point, the points of height at most `l / 4` in absolute value with
`|Y - ε X| = corner l (Y + ε X)`, a pair of rounded corners at every integer point. -/
theorem saturation_stair {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    saturation gridLattice (bandSet ![stairBand ε l 1 0 (l / 4) 0]) =
      {q : EuclideanSpace ℝ (Fin 3) | |q 2| ≤ l / 4 ∧
        |(q 1 - round (q 1)) - ε * (q 0 - round (q 0))| =
          corner l ((q 1 - round (q 1)) + ε * (q 0 - round (q 0)))} := by
  ext q
  rw [mem_saturation_gridLattice, bandSet_stair hε hl]
  simp only [mem_ofPred_eq]
  have hX := abs_le.1 (abs_sub_round (q 0))
  have hY := abs_le.1 (abs_sub_round (q 1))
  have e0 : ∀ x y z : ℝ, (![x, y, z] : Fin 3 → ℝ) 0 = x := fun x y z => rfl
  have e1 : ∀ x y z : ℝ, (![x, y, z] : Fin 3 → ℝ) 1 = y := fun x y z => rfl
  have e2 : ∀ x y z : ℝ, (![x, y, z] : Fin 3 → ℝ) 2 = z := fun x y z => rfl
  simp only [e0, e1, e2]
  have hPQ : |(q 1 - round (q 1)) + ε * (q 0 - round (q 0))| +
      |(q 1 - round (q 1)) - ε * (q 0 - round (q 0))| ≤ 1 := by
    rcases hε with h | h <;> rw [h] <;>
    rcases abs_cases ((q 1 - round (q 1)) + _ * (q 0 - round (q 0))) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases abs_cases ((q 1 - round (q 1)) - _ * (q 0 - round (q 0))) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2] <;> linarith [hX.1, hX.2, hY.1, hY.2]
  rw [← stair_saturation_core hl hl' hPQ]
  constructor
  · rintro ⟨a, b, h2, h⟩
    refine ⟨h2, ?_⟩
    rcases hε with hε | hε
    · refine ⟨(b + round (q 1)) + (a + round (q 0)), (b + round (q 1)) - (a + round (q 0)),
        b + round (q 1), by ring, ?_⟩
      rw [hε] at h ⊢
      push_cast
      convert h using 2 <;> ring_nf
    · refine ⟨(b + round (q 1)) - (a + round (q 0)), (b + round (q 1)) + (a + round (q 0)),
        b + round (q 1), by ring, ?_⟩
      rw [hε] at h ⊢
      push_cast
      convert h using 2 <;> ring_nf
  · rintro ⟨h2, n₁, n₂, b, hb, h⟩
    have hb' : (n₂ : ℝ) = 2 * b - n₁ := by
      have : ((n₁ + n₂ : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by rw [hb]
      push_cast at this
      linarith
    rcases hε with hε | hε
    · refine ⟨n₁ - b - round (q 0), b - round (q 1), h2, ?_⟩
      rw [hε] at h ⊢
      push_cast
      rw [hb'] at h
      convert h using 2 <;> ring_nf
    · refine ⟨b - n₁ - round (q 0), b - round (q 1), h2, ?_⟩
      rw [hε] at h ⊢
      push_cast
      rw [hb'] at h
      convert h using 2 <;> ring_nf

/-! ### The ribbons in the cube of scale `l` about the origin -/

/-- An intersection with an image, computed pointwise. -/
theorem inter_image_eq {α β : Type*} {f : α → β} {A : Set β} {B C : Set α}
    (h : ∀ p ∈ B, f p ∈ A ↔ p ∈ C) : A ∩ f '' B = f '' (C ∩ B) := by
  ext y
  constructor
  · rintro ⟨hA, p, hp, rfl⟩
    exact ⟨p, ⟨(h p hp).1 hA, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hC, hp⟩, rfl⟩
    exact ⟨(h p hp).2 hC, p, hp, rfl⟩

/-- The cube of scale `l` about the origin: the image of the standard ball under `p ↦ l • p`
consists of the points all of whose coordinates are at most `3 l` in absolute value. -/
theorem mem_image_smul_standardBall {l : ℝ} (hl : 0 < l) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ (fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' standardBall ↔ ∀ k, |q k| ≤ 3 * l := by
  constructor
  · rintro ⟨p, hp, rfl⟩ k
    have : (l • p) k = l * p k := by simp
    rw [this, abs_mul, abs_of_pos hl]
    nlinarith [hp k]
  · intro h
    refine ⟨l⁻¹ • q, fun k => ?_, ?_⟩
    · have : (l⁻¹ • q) k = l⁻¹ * q k := by simp
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl, mul_comm]
      exact h k
    · simp only
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

/-- The lattice translates of the cube of scale `l < 1/6` about the origin: the points within
`3 l` of an integer point in the first two coordinates and of height at most `3 l` in absolute
value. -/
theorem saturation_cube {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) :
    saturation gridLattice ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' standardBall) =
      {q : EuclideanSpace ℝ (Fin 3) | |q 0 - (round (q 0) : ℝ)| ≤ 3 * l ∧
        |q 1 - (round (q 1) : ℝ)| ≤ 3 * l ∧ |q 2| ≤ 3 * l} := by
  ext q
  rw [mem_saturation_gridLattice]
  simp only [mem_image_smul_standardBall hl, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, h⟩
    have h0 : |q 0 + a| ≤ 3 * l := h 0
    have h1 : |q 1 + b| ≤ 3 * l := h 1
    have h2 : |q 2| ≤ 3 * l := h 2
    have ra : round (q 0) = -a := by
      refine round_eq_of_abs_sub_lt ?_
      push_cast
      rw [sub_neg_eq_add]
      linarith
    have rb : round (q 1) = -b := by
      refine round_eq_of_abs_sub_lt ?_
      push_cast
      rw [sub_neg_eq_add]
      linarith
    refine ⟨?_, ?_, h2⟩
    · rw [ra]
      push_cast
      rwa [sub_neg_eq_add]
    · rw [rb]
      push_cast
      rwa [sub_neg_eq_add]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨-round (q 0), -round (q 1), fun k => ?_⟩
    fin_cases k
    · show |q 0 + ((-round (q 0) : ℤ) : ℝ)| ≤ 3 * l
      push_cast
      rwa [← sub_eq_add_neg]
    · show |q 1 + ((-round (q 1) : ℤ) : ℝ)| ≤ 3 * l
      push_cast
      rwa [← sub_eq_add_neg]
    · exact h2

/-- In the cube of scale `l` about the origin, seen through `p ↦ l • p`, the lattice translates
of the two vertical ribbons over the axes are the standard crossing of two vertical ribbons. -/
theorem smul_mem_saturation_cross_iff {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    l • p ∈ saturation gridLattice
        (bandSet ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1]) ↔
      p ∈ ({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [saturation_cross hl]
  simp only [mem_ofPred_eq, mem_union]
  have e : ∀ k, (l • p) k = l * p k := fun k => by simp
  have hsmall : ∀ k, |l * p k - ((0 : ℤ) : ℝ)| < 1 / 2 := by
    intro k
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hl]
    nlinarith [hp k, abs_nonneg (p k)]
  have hr : ∀ k, round (l * p k) = 0 := fun k => round_eq_of_abs_sub_lt (hsmall k)
  have hw : ∀ k, hillWave l (l * p k) = Real.smoothTransition (1 - p k * p k) := by
    intro k
    rw [hillWave_eq hl (by linarith) 0 (hsmall k).le]
    have : (l * p k - ((0 : ℤ) : ℝ)) / l = p k := by
      rw [Int.cast_zero, sub_zero]
      field_simp
    rw [this]
    rfl
  have hz : ∀ k, l * p k = ((0 : ℤ) : ℝ) ↔ p k = 0 := by
    intro k
    rw [Int.cast_zero]
    constructor
    · intro h
      exact (mul_eq_zero.1 h).resolve_left hl.ne'
    · intro h
      rw [h, mul_zero]
  have hsc : ∀ x : ℝ, |l * p 2 - l * x| ≤ l / 4 ↔ |p 2 - x| ≤ 1 / 4 := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_pos hl]
    constructor <;> intro h <;> nlinarith
  have hsc' : ∀ x : ℝ, |l * p 2 + l * x| ≤ l / 4 ↔ |p 2 + x| ≤ 1 / 4 := by
    intro x
    rw [← mul_add, abs_mul, abs_of_pos hl]
    constructor <;> intro h <;> nlinarith
  rw [e 0, e 1, e 2, hr 0, hr 1, hw 0, hw 1, hz 0, hz 1, hsc, hsc']

/-- In the cube of scale `l` about the origin, seen through `p ↦ l • p`, the lattice translates
of the vertical ribbon over the staircase of slope `(ε, 1)` are the vertical ribbons over the two
rounded corners `|p 1 - ε p 0| = smoothAbs (p 1 + ε p 0)`. -/
theorem smul_mem_saturation_stair_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    l • p ∈ saturation gridLattice (bandSet ![stairBand ε l 1 0 (l / 4) 0]) ↔
      |p 2| ≤ 1 / 4 ∧ |p 1 - ε * p 0| = smoothAbs (p 1 + ε * p 0) := by
  rw [saturation_stair hε hl hl'.le]
  simp only [mem_ofPred_eq]
  have e : ∀ k, (l • p) k = l * p k := fun k => by simp
  have hsmall : ∀ k, |l * p k - ((0 : ℤ) : ℝ)| < 1 / 2 := by
    intro k
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hl]
    nlinarith [hp k, abs_nonneg (p k)]
  have hr : ∀ k, round (l * p k) = 0 := fun k => round_eq_of_abs_sub_lt (hsmall k)
  rw [e 0, e 1, e 2, hr 0, hr 1, Int.cast_zero, sub_zero, sub_zero]
  have h1 : |l * p 2| ≤ l / 4 ↔ |p 2| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hl]
    constructor <;> intro h <;> nlinarith
  have h2 : |l * p 1 - ε * (l * p 0)| = l * |p 1 - ε * p 0| := by
    rw [show l * p 1 - ε * (l * p 0) = l * (p 1 - ε * p 0) by ring, abs_mul, abs_of_pos hl]
  have h3 : corner l (l * p 1 + ε * (l * p 0)) = l * smoothAbs (p 1 + ε * p 0) := by
    unfold corner
    congr 2
    field_simp
  rw [h1, h2, h3]
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨h4, mul_left_cancel₀ hl.ne' h5⟩
  · rintro ⟨h4, h5⟩
    exact ⟨h4, by rw [h5]⟩

/-- Outside the lattice translates of the cube of scale `l` about the origin, the lattice
translates of the two vertical ribbons over the axes and of the vertical ribbon over the
staircase of slope `(ε, 1)` coincide: both are the vertical ribbons of half-width `l / 4` over
the grid lines. -/
theorem mem_saturation_cross_iff_stair {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ saturation gridLattice
      ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' standardBall)) :
    q ∈ saturation gridLattice
        (bandSet ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1]) ↔
      q ∈ saturation gridLattice (bandSet ![stairBand ε l 1 0 (l / 4) 0]) := by
  rw [saturation_cube hl hl'] at hq
  rw [saturation_cross hl, saturation_stair hε hl hl'.le]
  simp only [mem_ofPred_eq] at hq ⊢
  have hw : ∀ x : ℝ, hillWave l x = hill ((x - round x) / l) := fun x => rfl
  rw [hw, hw]
  set X := q 0 - round (q 0) with hX
  set Y := q 1 - round (q 1) with hY
  have hX0 : q 0 = round (q 0) ↔ X = 0 := by rw [hX, sub_eq_zero]
  have hY0 : q 1 = round (q 1) ↔ Y = 0 := by rw [hY, sub_eq_zero]
  rw [hX0, hY0]
  have hεabs : ∀ x : ℝ, |ε * x| = |x| := by
    intro x
    rcases hε with h | h <;> rw [h] <;> simp
  have hhill : ∀ x : ℝ, 3 * l < |x| → hill (x / l) = 0 := by
    intro x hx
    refine hill_of_one_le ?_
    rw [abs_div, abs_of_pos hl, le_div_iff₀ hl]
    linarith
  have hcorner : ∀ x : ℝ, 3 * l < |x| → corner l x = |x| := fun x hx =>
    corner_eq_abs hl (by linarith)
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hh0 := hill_nonneg (X / l)
      have hh1 := hill_le_one (X / l)
      have h2' := abs_le.1 h2
      have hq2 : |q 2| ≤ 3 * l := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hXbig : 3 * l < |X| := by
        by_contra hcon
        exact hq ⟨not_lt.1 hcon, by rw [h1, abs_zero]; positivity, hq2⟩
      rw [hhill X hXbig, mul_zero, sub_zero] at h2
      refine ⟨h2, ?_⟩
      rw [h1, zero_sub, zero_add, abs_neg, hεabs, hcorner _ (by rwa [hεabs]), hεabs]
    · have hh0 := hill_nonneg (Y / l)
      have hh1 := hill_le_one (Y / l)
      have h2' := abs_le.1 h2
      have hq2 : |q 2| ≤ 3 * l := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hYbig : 3 * l < |Y| := by
        by_contra hcon
        exact hq ⟨by rw [h1, abs_zero]; positivity, not_lt.1 hcon, hq2⟩
      rw [hhill Y hYbig, mul_zero, add_zero] at h2
      refine ⟨h2, ?_⟩
      rw [h1, mul_zero, sub_zero, add_zero, hcorner _ hYbig]
  · rintro ⟨h2, h3⟩
    have hq2 : |q 2| ≤ 3 * l := by linarith
    have hbig : 3 * l < |X| ∨ 3 * l < |Y| := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hq ⟨hcon.1, hcon.2, hq2⟩
    have hU : 3 / 2 * l ≤ |Y + ε * X| := by
      by_contra hcon
      rw [not_le] at hcon
      have h4 := corner_le hl (Y + ε * X)
      have h5 : |Y - ε * X| < 5 / 2 * l := by linarith
      have hY2 : |Y| < 2 * l := by
        have : Y = ((Y + ε * X) + (Y - ε * X)) / 2 := by ring
        rw [this, abs_div, abs_two]
        have := abs_add_le (Y + ε * X) (Y - ε * X)
        linarith
      have hX2 : |X| < 2 * l := by
        rw [← hεabs X]
        have : ε * X = ((Y + ε * X) - (Y - ε * X)) / 2 := by ring
        rw [this, abs_div, abs_two]
        have := abs_sub (Y + ε * X) (Y - ε * X)
        linarith
      rcases hbig with h | h <;> linarith
    rw [corner_eq_abs hl hU] at h3
    have hXY : X = 0 ∨ Y = 0 := by
      have h6 : (Y - ε * X) ^ 2 = (Y + ε * X) ^ 2 := by
        rw [← sq_abs, h3, sq_abs]
      have h7 : ε * X * Y = 0 := by nlinarith
      have hε0 : ε ≠ 0 := by
        rcases hε with h | h <;> rw [h] <;> norm_num
      rcases mul_eq_zero.1 h7 with h8 | h8
      · exact Or.inl ((mul_eq_zero.1 h8).resolve_left hε0)
      · exact Or.inr h8
    rcases hXY with h0 | h0
    · right
      have hYbig : 3 * l < |Y| := by
        rcases hbig with h | h
        · rw [h0, abs_zero] at h
          linarith
        · exact h
      refine ⟨h0, ?_⟩
      rwa [hhill Y hYbig, mul_zero, add_zero]
    · left
      have hXbig : 3 * l < |X| := by
        rcases hbig with h | h
        · exact h
        · rw [h0, abs_zero] at h
          linarith
      refine ⟨h0, ?_⟩
      rwa [hhill X hXbig, mul_zero, sub_zero]

/-- Near the origin the vertical ribbon over the first axis is the upper ribbon of the standard
crossing of ribbons at scale `l`, run through lengthwise. -/
theorem overBand_eq_smul {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    overBand l 0 (l / 4) 0 1 (0 + l * t, 1 * s) =
      l • (!₂[t, 0, hill t + s / 4] : EuclideanSpace ℝ (Fin 3)) := by
  have h1 : hillWave l (0 + l * t) = hill t := by
    have h2 : |0 + l * t - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
    rw [hillWave_eq hl (by linarith) 0 h2]
    congr 1
    push_cast
    field_simp
    ring
  simp only [overBand, h1]
  rw [vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp
    ring

/-- Near the origin the vertical ribbon over the second axis is the lower ribbon of the standard
crossing of ribbons at scale `l`, run through lengthwise. -/
theorem underBand_eq_smul {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    underBand l 0 (l / 4) 0 1 (0 + l * t, 1 * s) =
      l • (!₂[0, t, -hill t + s / 4] : EuclideanSpace ℝ (Fin 3)) := by
  have h1 : hillWave l (0 + l * t) = hill t := by
    have h2 : |0 + l * t - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
    rw [hillWave_eq hl (by linarith) 0 h2]
    congr 1
    push_cast
    field_simp
    ring
  simp only [underBand, h1]
  rw [vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp
    ring

/-! ### The ribbons in a manifold covered by `ℝ³` with deck lattice `ℤ² × 0` -/

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- In the cube of scale `l` about the base point, the image of the two vertical ribbons over the
axes is the standard crossing of two vertical ribbons. -/
theorem image_cross_inter (hπ : IsLatticeCover J π gridLattice) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) :
    π '' bandSet ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1] ∩
        (fun p => π (l • p)) '' standardBall =
      (fun p => π (l • p)) ''
        (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
            standardBall) := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (l • p)) '' S = π '' ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' S) :=
    fun S => (image_image π (fun p => l • p) S).symm
  rw [himg, himg, hπ.image_inter_image,
    inter_image_eq fun p hp => smul_mem_saturation_cross_iff hl hl' hp]

/-- In the cube of scale `l` about the base point, the image of the vertical ribbon over the
staircase of slope `(1, 1)` is the standard `0`-smoothing of the crossing of ribbons. -/
theorem image_stair_one_inter (hπ : IsLatticeCover J π gridLattice) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) :
    π '' bandSet ![stairBand 1 l 1 0 (l / 4) 0] ∩ (fun p => π (l • p)) '' standardBall =
      (fun p => π (l • p)) ''
        ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall) := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (l • p)) '' S = π '' ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' S) :=
    fun S => (image_image π (fun p => l • p) S).symm
  rw [himg, himg, hπ.image_inter_image]
  refine congrArg (fun S => π '' S) (inter_image_eq fun p hp => ?_)
  show l • p ∈ _ ↔ _
  rw [smul_mem_saturation_stair_iff (Or.inl rfl) hl hl' hp, one_mul, add_comm (p 1) (p 0)]
  rfl

/-- In the cube of scale `l` about the base point, the image of the vertical ribbon over the
staircase of slope `(-1, 1)` is the standard `∞`-smoothing of the crossing of ribbons. -/
theorem image_stair_neg_one_inter (hπ : IsLatticeCover J π gridLattice) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) :
    π '' bandSet ![stairBand (-1) l 1 0 (l / 4) 0] ∩ (fun p => π (l • p)) '' standardBall =
      (fun p => π (l • p)) ''
        ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall) := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (l • p)) '' S = π '' ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' S) :=
    fun S => (image_image π (fun p => l • p) S).symm
  rw [himg, himg, hπ.image_inter_image]
  refine congrArg (fun S => π '' S) (inter_image_eq fun p hp => ?_)
  show l • p ∈ _ ↔ _
  rw [smul_mem_saturation_stair_iff (Or.inr rfl) hl hl' hp,
    show p 1 - -1 * p 0 = p 0 + p 1 by ring, show p 1 + -1 * p 0 = p 1 - p 0 by ring]
  rfl

/-- Outside the cube of scale `l` about the base point, the image of the two vertical ribbons
over the axes and the image of the vertical ribbon over the staircase of slope `(ε, 1)`
coincide. -/
theorem image_cross_diff (hπ : IsLatticeCover J π gridLattice) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) :
    π '' bandSet ![overBand l 0 (l / 4) 0 1, underBand l 0 (l / 4) 0 1] \
        (fun p => π (l • p)) '' standardBall =
      π '' bandSet ![stairBand ε l 1 0 (l / 4) 0] \ (fun p => π (l • p)) '' standardBall := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (l • p)) '' S = π '' ((fun p : EuclideanSpace ℝ (Fin 3) => l • p) '' S) :=
    fun S => (image_image π (fun p => l • p) S).symm
  rw [himg]
  refine hπ.image_diff_image_eq ?_
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_saturation_cross_iff_stair hε hl hl' h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_saturation_cross_iff_stair hε hl hl' h2).2 h1, h2⟩

end Cover

/-! ### The three tangles of the crossing -/

/-- The two vertical ribbons of half-width `1/32` over the coordinate axes of `ℝ³`, both at mean
height `0`: over each integer point the ribbon over the first axis rises by `1/8` and the ribbon
over the second axis dips by `1/8`, so the first passes over the second. -/
def crossBands : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![overBand (1 / 8) 0 (1 / 8 / 4) 0 1, underBand (1 / 8) 0 (1 / 8 / 4) 0 1]

/-- The vertical ribbon of half-width `1/32` at height `0` over the staircase of slope `(ε, 1)`
through the integer points, with corners rounded at scale `1/8`. -/
def stairBands (ε : ℝ) : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![stairBand ε (1 / 8) 1 0 (1 / 8 / 4) 0]

/-- The two ribbons over the axes form a family of bands modulo the lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_crossBands : IsBandFamilyMod gridLattice crossBands :=
  isBandFamilyMod_cross (by norm_num) (by norm_num)

/-- The ribbon over a staircase is a band modulo the lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_stairBands {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBandFamilyMod gridLattice (stairBands ε) :=
  isBandFamilyMod_stair hε (by norm_num) (by norm_num)

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The chart of scale `1/8` about the base point of a manifold covered by `ℝ³`: the point `p`
goes to the image of `p / 8`. -/
def chart (π : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3)) : M :=
  π ((1 / 8 : ℝ) • p)

/-- The chart of scale `1/8` parametrises an oriented coordinate ball when the covering preserves
orientation and its deck lattice is `ℤ² × 0`. -/
theorem isOrientedBall_chart [IsManifold J ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover J π gridLattice) {o : Manifold.Orientation J M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) : IsOrientedBall o (chart π) := by
  have h := hπ.isOrientedBall ho 0 (l := 1 / 8) (by norm_num)
    (fun γ hγ h0 => exists_lt_abs_of_mem_gridLattice (by norm_num) hγ h0)
  have h' : IsOrientedBall o fun p => π ((1 / 8 : ℝ) • p) := by simpa only [zero_add] using h
  exact h'

omit [TopologicalSpace M] in
/-- The upper ribbon of the standard crossing of ribbons, seen in the chart of scale `1/8`, is a
lengthwise piece of the image of the ribbon over the first axis. -/
theorem isCrossStrip_over (π : EuclideanSpace ℝ (Fin 3) → M) :
    IsCrossStrip (fun i p => π (crossBands i p)) (chart π)
      (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) :=
  ⟨0, 0, 1 / 8, 1, by norm_num, by simp, fun t ht s _ =>
    congrArg π (overBand_eq_smul (by norm_num) (by norm_num) ht s)⟩

omit [TopologicalSpace M] in
/-- The lower ribbon of the standard crossing of ribbons, seen in the chart of scale `1/8`, is a
lengthwise piece of the image of the ribbon over the second axis. -/
theorem isCrossStrip_under (π : EuclideanSpace ℝ (Fin 3) → M) :
    IsCrossStrip (fun i p => π (crossBands i p)) (chart π)
      (fun p : ℝ × ℝ => (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) :=
  ⟨1, 0, 1 / 8, 1, by norm_num, by simp, fun t ht s _ =>
    congrArg π (underBand_eq_smul (by norm_num) (by norm_num) ht s)⟩

end Cover

section Tangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {π : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The crossing tangle of a thickened surface `S × ℝ` covered by `ℝ³` with deck lattice
`ℤ² × 0`: the image of the two vertical ribbons over the coordinate axes, the first passing over
the second above the base point.  It has two closed components and no ends. -/
def plus (hπ : IsLatticeCover (I.prod 𝓘(ℝ, ℝ)) π gridLattice) (X : Set S) (L : Type*) :
    StatedTangle I X L :=
  linkTangle X L (hπ.isBandFamily isBandFamilyMod_crossBands)

/-- The `0`-smoothing of the crossing tangle: the image of the vertical ribbon over the staircase
of slope `(1, 1)`.  It has one closed component and no ends. -/
def zero (hπ : IsLatticeCover (I.prod 𝓘(ℝ, ℝ)) π gridLattice) (X : Set S) (L : Type*) :
    StatedTangle I X L :=
  linkTangle X L (hπ.isBandFamily (isBandFamilyMod_stairBands (Or.inl rfl)))

/-- The `∞`-smoothing of the crossing tangle: the image of the vertical ribbon over the staircase
of slope `(-1, 1)`.  It has one closed component and no ends. -/
def infty (hπ : IsLatticeCover (I.prod 𝓘(ℝ, ℝ)) π gridLattice) (X : Set S) (L : Type*) :
    StatedTangle I X L :=
  linkTangle X L (hπ.isBandFamily (isBandFamilyMod_stairBands (Or.inr rfl)))

variable (hπ : IsLatticeCover (I.prod 𝓘(ℝ, ℝ)) π gridLattice) (X : Set S) (L : Type*)

/-- The points of the crossing tangle. -/
theorem coe_plus : (plus hπ X L).1.1 = π '' bandSet crossBands :=
  bandSet_comp π crossBands

/-- The points of the `0`-smoothing. -/
theorem coe_zero : (zero hπ X L).1.1 = π '' bandSet (stairBands 1) :=
  bandSet_comp π (stairBands 1)

/-- The points of the `∞`-smoothing. -/
theorem coe_infty : (infty hπ X L).1.1 = π '' bandSet (stairBands (-1)) :=
  bandSet_comp π (stairBands (-1))

/-- The points of the crossing tangle, in the coordinates of the covering: the points over the
lines `q 1 ∈ ℤ` within `1/32` of the train of hills of height `1/8` in the first coordinate, and
the points over the lines `q 0 ∈ ℤ` within `1/32` of the train of dips in the second. -/
theorem mem_plus_iff (q : EuclideanSpace ℝ (Fin 3)) :
    π q ∈ (plus hπ X L).1.1 ↔
      (q 1 = round (q 1) ∧ |q 2 - hill (8 * (q 0 - round (q 0))) / 8| ≤ 1 / 32) ∨
        (q 0 = round (q 0) ∧ |q 2 + hill (8 * (q 1 - round (q 1))) / 8| ≤ 1 / 32) := by
  rw [coe_plus, hπ.mem_image_iff]
  have h := saturation_cross (l := 1 / 8) (by norm_num)
  have e : ∀ x : ℝ, 1 / 8 * hillWave (1 / 8) x = hill (8 * (x - round x)) / 8 := fun x => by
    unfold hillWave
    rw [show (x - round x) / (1 / 8 : ℝ) = 8 * (x - round x) by ring]
    ring
  rw [show crossBands = ![overBand (1 / 8) 0 (1 / 8 / 4) 0 1, underBand (1 / 8) 0 (1 / 8 / 4) 0 1]
    from rfl, h]
  simp only [mem_ofPred_eq, e]
  norm_num

/-- The points of the `0`-smoothing, in the coordinates of the covering. -/
theorem mem_zero_iff (q : EuclideanSpace ℝ (Fin 3)) :
    π q ∈ (zero hπ X L).1.1 ↔
      |q 2| ≤ 1 / 32 ∧ |(q 1 - round (q 1)) - (q 0 - round (q 0))| =
        smoothAbs (8 * ((q 0 - round (q 0)) + (q 1 - round (q 1)))) / 8 := by
  rw [coe_zero, hπ.mem_image_iff]
  have h := saturation_stair (ε := 1) (Or.inl rfl) (l := 1 / 8) (by norm_num) (by norm_num)
  have e : ∀ U : ℝ, corner (1 / 8) U = smoothAbs (8 * U) / 8 := fun U => by
    unfold corner
    rw [show U / (1 / 8 : ℝ) = 8 * U by ring]
    ring
  rw [show stairBands 1 = ![stairBand 1 (1 / 8) 1 0 (1 / 8 / 4) 0] from rfl, h]
  simp only [mem_ofPred_eq, e, one_mul]
  rw [add_comm (q 1 - round (q 1))]
  norm_num

/-- The points of the `∞`-smoothing, in the coordinates of the covering. -/
theorem mem_infty_iff (q : EuclideanSpace ℝ (Fin 3)) :
    π q ∈ (infty hπ X L).1.1 ↔
      |q 2| ≤ 1 / 32 ∧ |(q 0 - round (q 0)) + (q 1 - round (q 1))| =
        smoothAbs (8 * ((q 1 - round (q 1)) - (q 0 - round (q 0)))) / 8 := by
  rw [coe_infty, hπ.mem_image_iff]
  have h := saturation_stair (ε := -1) (Or.inr rfl) (l := 1 / 8) (by norm_num) (by norm_num)
  have e : ∀ U : ℝ, corner (1 / 8) U = smoothAbs (8 * U) / 8 := fun U => by
    unfold corner
    rw [show U / (1 / 8 : ℝ) = 8 * U by ring]
    ring
  rw [show stairBands (-1) = ![stairBand (-1) (1 / 8) 1 0 (1 / 8 / 4) 0] from rfl, h]
  simp only [mem_ofPred_eq, e, neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm (q 1 - round (q 1))]
  norm_num

/-- In the chart of scale `1/8` the crossing tangle is the standard crossing of two vertical
ribbons. -/
theorem plus_inter :
    (plus hπ X L).1.1 ∩ chart π '' standardBall =
      chart π '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
          standardBall) := by
  rw [coe_plus]
  exact image_cross_inter hπ (by norm_num) (by norm_num)

/-- In the chart of scale `1/8` the `0`-smoothing is the standard `0`-smoothing of the crossing
of ribbons. -/
theorem zero_inter :
    (zero hπ X L).1.1 ∩ chart π '' standardBall =
      chart π '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall) := by
  rw [coe_zero]
  exact image_stair_one_inter hπ (by norm_num) (by norm_num)

/-- In the chart of scale `1/8` the `∞`-smoothing is the standard `∞`-smoothing of the crossing
of ribbons. -/
theorem infty_inter :
    (infty hπ X L).1.1 ∩ chart π '' standardBall =
      chart π '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall) := by
  rw [coe_infty]
  exact image_stair_neg_one_inter hπ (by norm_num) (by norm_num)

/-- Outside the chart of scale `1/8` the crossing tangle and its `0`-smoothing coincide. -/
theorem plus_diff_zero :
    (plus hπ X L).1.1 \ chart π '' standardBall = (zero hπ X L).1.1 \ chart π '' standardBall := by
  rw [coe_plus, coe_zero]
  exact image_cross_diff hπ (Or.inl rfl) (by norm_num) (by norm_num)

/-- Outside the chart of scale `1/8` the crossing tangle and its `∞`-smoothing coincide. -/
theorem plus_diff_infty :
    (plus hπ X L).1.1 \ chart π '' standardBall =
      (infty hπ X L).1.1 \ chart π '' standardBall := by
  rw [coe_plus, coe_infty]
  exact image_cross_diff hπ (Or.inr rfl) (by norm_num) (by norm_num)

/-- **The skein triple of vertical ribbons on the square grid**, with the standard pictures
written out.  In a thickened oriented surface covered by `ℝ³` with deck lattice `ℤ² × 0`,
orientation preserved, the crossing tangle and its two smoothings coincide outside an oriented
coordinate ball; inside it they are the standard crossing of two vertical ribbons, of which the
two ribbons are lengthwise pieces of the two bands of the crossing tangle, and its two
smoothings; and the three tangles have no ends. -/
theorem exists_chart [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
    (ho : (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) π) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
        IsTangleParam I X c a ∧ (plus hπ X L).1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
      (plus hπ X L).1.1 ∩ φ '' standardBall =
        φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
            standardBall) ∧
      (zero hπ X L).1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall) ∧
      (infty hπ X L).1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall) ∧
      (plus hπ X L).1.1 \ φ '' standardBall = (zero hπ X L).1.1 \ φ '' standardBall ∧
      (plus hπ X L).1.1 \ φ '' standardBall = (infty hπ X L).1.1 \ φ '' standardBall ∧
      (plus hπ X L).1.2 = (zero hπ X L).1.2 ∧ (plus hπ X L).1.2 = (infty hπ X L).1.2 :=
  ⟨chart π, isOrientedBall_chart hπ ho,
    ⟨2, 0, fun i p => π (crossBands i p), fun j => j.elim0,
      isTangleParam_of_isBandFamily (hπ.isBandFamily isBandFamilyMod_crossBands) _,
      show bandSet (fun i p => π (crossBands i p)) = _ from
        (bandSystemSet_fin_zero_right _ _).symm,
      Or.inl (isCrossStrip_over π),
      Or.inl (isCrossStrip_under π)⟩,
    plus_inter hπ X L, zero_inter hπ X L, infty_inter hπ X L, plus_diff_zero hπ X L,
    plus_diff_infty hπ X L, rfl, rfl⟩

end Tangles

/-! ### The thickened torus -/

/-- The standard covering of the thickened torus takes the same value at a point and at the
point of the fundamental square `[-1/2, 1/2)² × ℝ` in its lattice coset. -/
theorem torusCover_sub_round (q : EuclideanSpace ℝ (Fin 3)) :
    torusCover q = torusCover !₂[q 0 - round (q 0), q 1 - round (q 1), q 2] := by
  refine (isLatticeCover_torusCover.2.2.2 _ _).2 ⟨⟨round (q 0), ?_⟩, ⟨round (q 1), ?_⟩, ?_⟩ <;> simp

/-- The fractional part in `[-1/2, 1/2)`. -/
theorem sub_round_mem_Ico (x : ℝ) : x - round x ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [round_eq]
  constructor <;> linarith

/-- A real number in `[-1/2, 1/2)` is rounded to `0`. -/
theorem round_eq_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (-1 / 2 : ℝ) (1 / 2)) : round x = 0 := by
  rw [round_eq, Int.floor_eq_zero_iff]
  constructor <;> linarith [hx.1, hx.2]

section TorusTangles

variable (X : Set (Circle × Circle)) (L : Type*)

/-- **The crossing tangle of the thickened torus.**  Its points are the points of the ribbon over
the first circle, of half-width `1/32`, whose middle line rises to the height `1/8` over the base
point, and of the ribbon over the second circle, whose middle line dips to the height `-1/8`
there. -/
theorem coe_plus_torusCover :
    (plus isLatticeCover_torusCover X L).1.1 =
      {p | ∃ x ∈ Ico (-1 / 2 : ℝ) (1 / 2), ∃ z : ℝ,
        (p = torusCover !₂[x, 0, z] ∧ |z - hill (8 * x) / 8| ≤ 1 / 32) ∨
          (p = torusCover !₂[0, x, z] ∧ |z + hill (8 * x) / 8| ≤ 1 / 32)} := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, -, rfl⟩ : p ∈ torusCover '' bandSet crossBands := by
      rwa [← coe_plus isLatticeCover_torusCover X L]
    rcases (mem_plus_iff isLatticeCover_torusCover X L q).1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨q 0 - round (q 0), sub_round_mem_Ico _, q 2, Or.inl ⟨?_, h2⟩⟩
      rw [torusCover_sub_round q, ← h1, sub_self]
    · refine ⟨q 1 - round (q 1), sub_round_mem_Ico _, q 2, Or.inr ⟨?_, h2⟩⟩
      rw [torusCover_sub_round q, ← h1, sub_self]
  · rintro ⟨x, hx, z, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · refine (mem_plus_iff isLatticeCover_torusCover X L _).2 (Or.inl ⟨by simp, ?_⟩)
      simpa [round_eq_zero_of_mem_Ico hx] using h
    · refine (mem_plus_iff isLatticeCover_torusCover X L _).2 (Or.inr ⟨by simp, ?_⟩)
      simpa [round_eq_zero_of_mem_Ico hx] using h

/-- **The `0`-smoothing of the crossing tangle of the thickened torus.**  Its points are the
points of the ribbon of half-width `1/32` at height `0` over the closed curve which, in the
fundamental square, follows the two axes and turns at the base point from the negative first
axis to the positive second axis and from the negative second axis to the positive first
axis. -/
theorem coe_zero_torusCover :
    (zero isLatticeCover_torusCover X L).1.1 =
      {p | ∃ x ∈ Ico (-1 / 2 : ℝ) (1 / 2), ∃ y ∈ Ico (-1 / 2 : ℝ) (1 / 2), ∃ z : ℝ,
        p = torusCover !₂[x, y, z] ∧ |z| ≤ 1 / 32 ∧ |y - x| = smoothAbs (8 * (x + y)) / 8} := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, -, rfl⟩ : p ∈ torusCover '' bandSet (stairBands 1) := by
      rwa [← coe_zero isLatticeCover_torusCover X L]
    obtain ⟨h1, h2⟩ := (mem_zero_iff isLatticeCover_torusCover X L q).1 hp
    exact ⟨q 0 - round (q 0), sub_round_mem_Ico _, q 1 - round (q 1), sub_round_mem_Ico _, q 2,
      torusCover_sub_round q, h1, h2⟩
  · rintro ⟨x, hx, y, hy, z, rfl, h1, h2⟩
    refine (mem_zero_iff isLatticeCover_torusCover X L _).2 ?_
    simpa [round_eq_zero_of_mem_Ico hx, round_eq_zero_of_mem_Ico hy] using
      (⟨h1, h2⟩ : |z| ≤ 1 / 32 ∧ |y - x| = smoothAbs (8 * (x + y)) / 8)

/-- **The `∞`-smoothing of the crossing tangle of the thickened torus.**  Its points are the
points of the ribbon of half-width `1/32` at height `0` over the closed curve which, in the
fundamental square, follows the two axes and turns at the base point from the positive first
axis to the positive second axis and from the negative first axis to the negative second
axis. -/
theorem coe_infty_torusCover :
    (infty isLatticeCover_torusCover X L).1.1 =
      {p | ∃ x ∈ Ico (-1 / 2 : ℝ) (1 / 2), ∃ y ∈ Ico (-1 / 2 : ℝ) (1 / 2), ∃ z : ℝ,
        p = torusCover !₂[x, y, z] ∧ |z| ≤ 1 / 32 ∧ |x + y| = smoothAbs (8 * (y - x)) / 8} := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, -, rfl⟩ : p ∈ torusCover '' bandSet (stairBands (-1)) := by
      rwa [← coe_infty isLatticeCover_torusCover X L]
    obtain ⟨h1, h2⟩ := (mem_infty_iff isLatticeCover_torusCover X L q).1 hp
    exact ⟨q 0 - round (q 0), sub_round_mem_Ico _, q 1 - round (q 1), sub_round_mem_Ico _, q 2,
      torusCover_sub_round q, h1, h2⟩
  · rintro ⟨x, hx, y, hy, z, rfl, h1, h2⟩
    refine (mem_infty_iff isLatticeCover_torusCover X L _).2 ?_
    simpa [round_eq_zero_of_mem_Ico hx, round_eq_zero_of_mem_Ico hy] using
      (⟨h1, h2⟩ : |z| ≤ 1 / 32 ∧ |x + y| = smoothAbs (8 * (y - x)) / 8)

end TorusTangles

end RibbonGrid

/-! ## The upright curl of the thickened plane -/

namespace RibbonCurl

/-- The splitting of `ℝ³` into the plane of the first two coordinates and the line of the
third. -/
def split (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[p 0, p 1], p 2)

/-- The splitting is smooth. -/
theorem contMDiff_split :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ split :=
  isOrientedBall_splitEuclidean.1

/-- The splitting carries the standard orientation of `ℝ³` to the orientation of the thickened
plane. -/
theorem preserves_split :
    (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation (Manifold.Orientation.euclidean 2)) split :=
  preserves_splitEuclidean

/-- The splitting is injective. -/
theorem injective_split : Function.Injective split := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [split] at h1 h2
  have h10 := congrFun (congrArg WithLp.ofLp h1) 0
  have h11 := congrFun (congrArg WithLp.ofLp h1) 1
  ext i
  fin_cases i
  · simpa using h10
  · simpa using h11
  · exact h2

/-- The exponential polar covering of the thickened plane minus the axis over the origin. -/
def planeCover (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  split (Kink.cover p)

/-- The exponential polar covering of the thickened plane preserves orientation. -/
theorem preserves_planeCover :
    (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation (Manifold.Orientation.euclidean 2)) planeCover := fun x =>
  Manifold.Orientation.PreservesAt.comp (f := Kink.cover) (g := split) (x := x)
    (preserves_split (Kink.cover x)) (Kink.preserves_cover x)
    (contMDiff_split.mdifferentiableAt (by simp))
    (Kink.contDiff_cover.contMDiff.mdifferentiableAt (by simp))

/-- The exponential polar covering of the thickened plane is a smooth immersion whose fibres are
the cosets of the lattice. -/
theorem isLatticeCover_planeCover :
    IsLatticeCover ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeCover Kink.lattice := by
  refine ⟨contMDiff_split.comp Kink.contDiff_cover.contMDiff, fun x => ?_,
    fun x => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
  · exact injective_mfderiv_of_preserves preserves_planeCover x
  · rw [← Kink.cover_eq_iff]
    exact injective_split.eq_iff

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (X : Set S) (L : Type*)

/-- The points of the tangle of a framed link. -/
theorem ofLink_bands (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    (ofLink X L K).1.1 = (K : Set (S × ℝ)) :=
  rfl

/-- The tangle of a framed link has no ends. -/
theorem ofLink_ends (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    (ofLink X L K).1.2 = fun _ => ∅ :=
  rfl

end Link

open Kink

/-! ### The upright band of the curl -/

/-- The upright band of the curl in the source of the exponential polar covering: the vertical
ribbon of half-width `1/4` over the graph `x - y = zig (x + y)` of the zigzag, at the height
`sgn v * hill (zig v)` over the point with `x + y = v`, so that it rises where the zigzag crosses
the axis upwards and dips where it crosses it downwards.  The point `curlBand (τ, s)` has
`x + y = 384 τ`. -/
def curlBand : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  graphBand 192 192 (1 / 2) (-1 / 2) (fun τ => zig (384 * τ))
    (fun τ => sgn (384 * τ) * hill (zig (384 * τ))) 0 (1 / 4)

/-- The first coordinate of a point of the upright band of the curl. -/
theorem curlBand_apply_zero (q : ℝ × ℝ) :
    curlBand q 0 = (384 * q.1 + zig (384 * q.1)) / 2 := by
  simp [curlBand, graphBand]
  ring

/-- The second coordinate of a point of the upright band of the curl. -/
theorem curlBand_apply_one (q : ℝ × ℝ) :
    curlBand q 1 = (384 * q.1 - zig (384 * q.1)) / 2 := by
  simp [curlBand, graphBand]
  ring

/-- The height of a point of the upright band of the curl. -/
theorem curlBand_apply_two (q : ℝ × ℝ) :
    curlBand q 2 = sgn (384 * q.1) * hill (zig (384 * q.1)) + q.2 / 4 := by
  simp [curlBand, graphBand]
  ring

/-- The zigzag in the variable of the band is smooth. -/
theorem contDiff_zig_scaled : ContDiff ℝ ∞ fun τ : ℝ => zig (384 * τ) :=
  contDiff_zig.comp (contDiff_const.mul contDiff_id)

/-- The height of the core of the upright band of the curl is smooth. -/
theorem contDiff_curlHeight :
    ContDiff ℝ ∞ fun τ : ℝ => sgn (384 * τ) * hill (zig (384 * τ)) :=
  (contDiff_sgn.comp (contDiff_const.mul contDiff_id)).mul (contDiff_hill.comp contDiff_zig_scaled)

/-- The upright band of the curl is smooth. -/
theorem contDiff_curlBand : ContDiff ℝ ∞ curlBand :=
  contDiff_graphBand contDiff_zig_scaled contDiff_curlHeight 0 (1 / 4)

/-- The zigzag in the variable of the band has period `1`. -/
theorem zig_scaled_add_one (τ : ℝ) : zig (384 * (τ + 1)) = zig (384 * τ) := by
  have h := zig_add_int (384 * τ) 2
  have e : 384 * τ + 192 * ((2 : ℤ) : ℝ) = 384 * (τ + 1) := by push_cast; ring
  rw [e] at h
  rw [h]
  norm_num

/-- The slope of the zigzag in the variable of the band has period `1`. -/
theorem sgn_scaled_add_one (τ : ℝ) : sgn (384 * (τ + 1)) = sgn (384 * τ) := by
  have h := sgn_add_int (384 * τ) 2
  have e : 384 * τ + 192 * ((2 : ℤ) : ℝ) = 384 * (τ + 1) := by push_cast; ring
  rw [e] at h
  rw [h]
  norm_num

/-- Running once through the upright band of the curl translates by `(192, 192, 0)`. -/
theorem curlBand_add_one (τ s : ℝ) :
    curlBand (τ + 1, s) - curlBand (τ, s) = !₂[192, 192, 0] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, curlBand_apply_zero]
    rw [zig_scaled_add_one]
    simp
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, curlBand_apply_one]
    rw [zig_scaled_add_one]
    simp
    ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, curlBand_apply_two]
    rw [zig_scaled_add_one, sgn_scaled_add_one]
    simp

/-- The upright band of the curl has the core of the band of the kink. -/
theorem curlBand_core (τ : ℝ) : curlBand (τ, 0) = kinkBand (τ, 0) := by
  have hg : glide (τ, 0) = 384 * τ := by simp [glide]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, curlBand_apply_zero, kinkBand_apply_zero, hg]
    ring
  · simp only [Fin.mk_one, curlBand_apply_one, kinkBand_apply_one, hg]
    ring
  · simp only [Fin.reduceFinMk, curlBand_apply_two, kinkBand_apply_two, hg]
    simp

/-- Two points of the upright band of the curl differ by an element of the lattice only if they
have the same coordinate across the band and their coordinates along the band differ by an
integer. -/
theorem curlBand_sub_mem_lattice {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : curlBand (τ, s) - curlBand (τ', s') ∈ lattice) : s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff _).1 h
  simp only [PiLp.sub_apply, curlBand_apply_zero, curlBand_apply_one, curlBand_apply_two]
    at h0 h1 h2
  set l := 384 * τ with hl
  set l' := 384 * τ' with hl'
  have hV : l = l' + 192 * m := by linarith
  have hU : zig l = zig l' := by linarith
  have hz : zig l = (-1) ^ m * zig l' := by rw [hV, zig_add_int]
  have hsg : sgn l = (-1) ^ m * sgn l' := by rw [hV, sgn_add_int]
  rcases Int.even_or_odd m with hm | hm
  · rw [hm.neg_one_zpow, one_mul] at hsg
    rw [hsg, hU] at h2
    refine ⟨by linarith, ?_⟩
    obtain ⟨j, rfl⟩ := hm
    refine ⟨-j, ?_⟩
    push_cast at hV ⊢
    linarith
  · exfalso
    rw [hm.neg_one_zpow] at hz hsg
    have hz0 : zig l' = 0 := by linarith
    obtain ⟨k, -, -, hk⟩ := exists_int_of_abs_zig_lt (v := l') (by rw [hz0]; norm_num)
    rw [hsg, hU, hz0, hk, hill_zero] at h2
    have hs1 := abs_le.1 hs
    have hs2 := abs_le.1 hs'
    rcases Int.even_or_odd k with hk' | hk'
    · rw [hk'.neg_one_zpow] at h2
      linarith
    · rw [hk'.neg_one_zpow] at h2
      linarith

/-- The upright band of the curl is a band modulo the lattice. -/
theorem isBandFamilyMod_curlBand : IsBandFamilyMod lattice fun _ : Fin 1 => curlBand :=
  ⟨fun _ => contDiff_curlBand,
    fun _ τ s => by rw [curlBand_add_one]; exact two_period_mem_lattice,
    fun _ τ s _ => injective_fderiv_graphBand (by norm_num) contDiff_zig_scaled
      contDiff_curlHeight (Or.inr (by norm_num)) (τ, s),
    fun i j _ _ _ _ hs hs' h => ⟨Subsingleton.elim i j, curlBand_sub_mem_lattice hs hs' h⟩⟩

/-- Near its beginning the upright band of the curl is the upper ribbon of the standard crossing
of ribbons. -/
theorem curlBand_over {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    curlBand (0 + 1 / 384 * t, 1 * s) = !₂[t, 0, hill t + s / 4] := by
  have e : (384 : ℝ) * (0 + 1 / 384 * t) = t := by ring
  have hz : zig t = t := zig_of_abs_le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hsg : sgn t = 1 := sgn_of_abs_le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, curlBand_apply_zero, e, hz]
    simp
  · simp only [Fin.mk_one, curlBand_apply_one, e, hz]
    simp
  · simp only [Fin.reduceFinMk, curlBand_apply_two, e, hz, hsg]
    simp

/-- Near its middle the upright band of the curl is a translate of the lower ribbon of the
standard crossing of ribbons. -/
theorem curlBand_under {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    curlBand (1 / 2 + 1 / 384 * t, 1 * s) - !₂[0, t, -hill t + s / 4] ∈ lattice := by
  have e : (384 : ℝ) * (1 / 2 + 1 / 384 * t) = t + 192 * ((1 : ℤ) : ℝ) := by push_cast; ring
  have hz : zig t = t := zig_of_abs_le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hsg : sgn t = 1 := sgn_of_abs_le (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  rw [mem_lattice_iff]
  refine ⟨1, ?_, ?_, ?_⟩
  · simp only [PiLp.sub_apply, curlBand_apply_zero, e, zig_add_int, hz]
    simp
    ring
  · simp only [PiLp.sub_apply, curlBand_apply_one, e, zig_add_int, hz]
    simp
    ring
  · simp only [PiLp.sub_apply, curlBand_apply_two, e, zig_add_int, sgn_add_int, hz, hsg]
    simp [hill_neg]

/-! ### The upright bands of the two smoothings -/

/-- The two upright bands of the `0`-smoothing of the curl in the source of the exponential polar
covering: the vertical ribbons of half-width `1/4` at height `0` over the two graphs
`x - y = ± ridge (x + y)`. -/
def zeroRibbons (i : Fin 2) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  graphBand 96 96 (1 / 2) (-1 / 2) (fun τ => zeroSign i * ridge (192 * τ)) (fun _ => 0) 0 (1 / 4)

/-- The coordinate `x - y` of a point of an upright band of the `0`-smoothing. -/
theorem zeroRibbons_apply_sub (i : Fin 2) (τ s : ℝ) :
    zeroRibbons i (τ, s) 0 - zeroRibbons i (τ, s) 1 = zeroSign i * ridge (192 * τ) := by
  simp [zeroRibbons, graphBand]
  ring

/-- The coordinate `x + y` of a point of an upright band of the `0`-smoothing. -/
theorem zeroRibbons_apply_add (i : Fin 2) (τ s : ℝ) :
    zeroRibbons i (τ, s) 0 + zeroRibbons i (τ, s) 1 = 192 * τ := by
  simp [zeroRibbons, graphBand]
  ring

/-- The height of a point of an upright band of the `0`-smoothing. -/
theorem zeroRibbons_apply_two (i : Fin 2) (τ s : ℝ) : zeroRibbons i (τ, s) 2 = s / 4 := by
  simp [zeroRibbons, graphBand]
  ring

/-- The graphs under the upright bands of the `0`-smoothing are smooth. -/
theorem contDiff_zeroGraph (i : Fin 2) :
    ContDiff ℝ ∞ fun τ : ℝ => zeroSign i * ridge (192 * τ) :=
  contDiff_const.mul (contDiff_ridge.comp (contDiff_const.mul contDiff_id))

/-- The graphs under the upright bands of the `0`-smoothing have period `1`. -/
theorem zeroGraph_periodic (i : Fin 2) :
    Function.Periodic (fun τ : ℝ => zeroSign i * ridge (192 * τ)) 1 := by
  intro τ
  simp only
  have e : 192 * (τ + 1) = 192 * τ + 192 * ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [e, ridge_add_int]

/-- The signs of the two bands of the `0`-smoothing have absolute value `1`. -/
theorem abs_zeroSign (i : Fin 2) : |zeroSign i| = 1 := by
  fin_cases i <;> simp [zeroSign]

/-- The two upright bands of the `0`-smoothing form a family of bands modulo the lattice. -/
theorem isBandFamilyMod_zeroRibbons : IsBandFamilyMod lattice zeroRibbons := by
  apply isBandFamilyMod_of_forall_single
  · intro i
    refine isBandFamilyMod_graphBand (W := 96) (by norm_num) (fun γ hγ => ?_) ?_
      (lattice_slab _) (contDiff_zeroGraph i) contDiff_const (zeroGraph_periodic i)
      (fun _ => rfl) (Or.inr (by norm_num)) ?_
    · obtain ⟨k, -, -, h2⟩ := (mem_lattice_iff γ).1 hγ
      exact h2
    · exact AddSubgroup.mem_zmultiples period
    · intro t t'
      have h1 := one_le_ridge (192 * t)
      have h2 := ridge_le (192 * t)
      have h1' := one_le_ridge (192 * t')
      have h2' := ridge_le (192 * t')
      have e : zeroSign i * ridge (192 * t) - zeroSign i * ridge (192 * t') =
          zeroSign i * (ridge (192 * t) - ridge (192 * t')) := by ring
      rw [e, abs_mul, abs_zeroSign, one_mul, abs_zero, mul_zero, add_zero, abs_le]
      constructor <;> linarith
  · intro i j hij s t s' t' _ _ hmem
    obtain ⟨k, hk0, hk1, -⟩ := (mem_lattice_iff _).1 hmem
    simp only [PiLp.sub_apply] at hk0 hk1
    have hU : zeroRibbons i (s, t) 0 - zeroRibbons i (s, t) 1 =
        zeroRibbons j (s', t') 0 - zeroRibbons j (s', t') 1 := by linarith
    rw [zeroRibbons_apply_sub, zeroRibbons_apply_sub] at hU
    have hr := one_le_ridge (192 * s)
    have hr' := one_le_ridge (192 * s')
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [zeroSign] at hU
      linarith
    · simp [zeroSign] at hU
      linarith
    · exact absurd rfl hij

/-- The upright band of the `∞`-smoothing of the curl in the source of the exponential polar
covering: the vertical ribbon of half-width `1/4` at height `0` over the core of the ring. -/
def inftyRibbon (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ringBand 0 (q.1, 0) + (q.2 / 4) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))

/-- The first coordinate of a point of the upright band of the `∞`-smoothing. -/
theorem inftyRibbon_apply_zero (q : ℝ × ℝ) : inftyRibbon q 0 = ringBand 0 (q.1, 0) 0 := by
  simp [inftyRibbon]

/-- The second coordinate of a point of the upright band of the `∞`-smoothing. -/
theorem inftyRibbon_apply_one (q : ℝ × ℝ) : inftyRibbon q 1 = ringBand 0 (q.1, 0) 1 := by
  simp [inftyRibbon]

/-- The height of a point of the upright band of the `∞`-smoothing. -/
theorem inftyRibbon_apply_two (q : ℝ × ℝ) : inftyRibbon q 2 = q.2 / 4 := by
  simp [inftyRibbon, ringBand_apply_two]

/-- The upright band of the `∞`-smoothing is smooth. -/
theorem contDiff_inftyRibbon : ContDiff ℝ ∞ inftyRibbon :=
  ((contDiff_ringBand_apply 0).comp (contDiff_fst.prodMk contDiff_const)).add
    ((contDiff_snd.div_const 4).smul contDiff_const)

/-- The core of the ring is a closed curve. -/
theorem ringBand_add_one (u τ s : ℝ) : ringBand u (τ + 1, s) = ringBand u (τ, s) := by
  have h1 := ringRadAt_add_int u τ s 1
  simp only [Int.cast_one] at h1
  unfold ringBand
  simp only
  rw [h1, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The derivative of the upright band of the `∞`-smoothing. -/
theorem hasFDerivAt_inftyRibbon (q : ℝ × ℝ) :
    HasFDerivAt inftyRibbon
      ((fderiv ℝ (ringBand 0) (q.1, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) +
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) q)
  have h2 : HasFDerivAt (ringBand 0) (fderiv ℝ (ringBand 0) (q.1, 0)) (q.1, 0) :=
    ((contDiff_ringBand_apply 0).differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4)
      ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_smul (1 / 4 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp
    ring
  exact (h2.comp q h1).add (h3.smul_const _)

/-- The differential of the upright band of the `∞`-smoothing is injective. -/
theorem injective_fderiv_inftyRibbon (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ inftyRibbon q) := by
  rw [(hasFDerivAt_inftyRibbon q).fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hv
  have hb0 : DifferentiableAt ℝ (ringBand 0) (q.1, 0) :=
    (contDiff_ringBand_apply 0).differentiable (by simp) _
  have hz : ∀ v, fderiv ℝ (ringBand 0) (q.1, 0) v 2 = 0 := by
    intro v
    have h := ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp (q.1, 0) hb0.hasFDerivAt
    have h' : HasFDerivAt (fun p : ℝ × ℝ => ringBand 0 p 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (q.1, 0) := by
      simp only [ringBand_apply_two]
      exact hasFDerivAt_const _ _
    have e := h.unique h'
    exact congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l v) e
  have hv' : a • fderiv ℝ (ringBand 0) (q.1, 0) (1, 0) +
      (b / 4) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have e : ((a, (0 : ℝ)) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by simp
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      zero_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at hv
    rw [e, map_smul] at hv
    rw [← hv]
    congr 2
    ring
  have hb : b = 0 := by
    have h2 := congrFun (congrArg WithLp.ofLp hv') 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    have := hz (1, 0)
    simp at h2
    rw [this] at h2
    simpa using h2
  have ha : a = 0 := by
    rw [hb, zero_div, zero_smul, add_zero] at hv'
    rcases smul_eq_zero.1 hv' with h | h
    · exact h
    · exfalso
      have hinj := injective_fderiv_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩ q.1
        (s := 0) (by simp)
      have := hinj (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by rw [h, map_zero])
      simp at this
  rw [ha, hb]
  rfl

/-- Two points of the upright band of the `∞`-smoothing differ by an element of the lattice only
if they have the same coordinate across the band and their coordinates along the band differ by
an integer. -/
theorem inftyRibbon_sub_mem_lattice {τ s τ' s' : ℝ}
    (h : inftyRibbon (τ, s) - inftyRibbon (τ', s') ∈ lattice) : s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff _).1 h
  simp only [PiLp.sub_apply, inftyRibbon_apply_zero, inftyRibbon_apply_one,
    inftyRibbon_apply_two] at h0 h1 h2
  refine ⟨by linarith, ?_⟩
  have h' : ringBand 0 (τ, 0) - ringBand 0 (τ', 0) ∈ lattice := by
    rw [mem_lattice_iff]
    exact ⟨m, by simpa using h0, by simpa using h1, by simp [ringBand_apply_two]⟩
  exact (ringBand_sub_mem_lattice (u := 0) ⟨le_rfl, zero_le_one⟩ (by simp) (by simp) h').2

/-- The upright band of the `∞`-smoothing is a band modulo the lattice. -/
theorem isBandFamilyMod_inftyRibbon : IsBandFamilyMod lattice fun _ : Fin 1 => inftyRibbon :=
  ⟨fun _ => contDiff_inftyRibbon,
    fun _ τ s => by
      have e : inftyRibbon (τ + 1, s) = inftyRibbon (τ, s) := by
        unfold inftyRibbon
        rw [ringBand_add_one]
      show inftyRibbon (τ + 1, s) - inftyRibbon (τ, s) ∈ lattice
      rw [e, sub_self]
      exact lattice.zero_mem,
    fun _ τ s _ => injective_fderiv_inftyRibbon (τ, s),
    fun i j _ _ _ _ _ _ h => by
      obtain ⟨h1, h2⟩ := inftyRibbon_sub_mem_lattice h
      exact ⟨Subsingleton.elim i j, h1, h2⟩⟩

/-! ### The sets swept out, and their translates -/

/-- The translate of a point by the `m`-th multiple of the generator of the lattice. -/
def shift (m : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[96 * (m : ℝ), 96 * (m : ℝ), 0]

/-- The multiples of the generator lie in the lattice. -/
theorem shift_mem (m : ℤ) : shift m ∈ lattice :=
  (mem_lattice_iff _).2 ⟨m, by simp [shift], by simp [shift], by simp [shift]⟩

/-- The first coordinate of a translate. -/
theorem add_shift_zero (p : EuclideanSpace ℝ (Fin 3)) (m : ℤ) : (p + shift m) 0 = p 0 + 96 * m := by
  simp [shift]

/-- The second coordinate of a translate. -/
theorem add_shift_one (p : EuclideanSpace ℝ (Fin 3)) (m : ℤ) : (p + shift m) 1 = p 1 + 96 * m := by
  simp [shift]

/-- The height of a translate. -/
theorem add_shift_two (p : EuclideanSpace ℝ (Fin 3)) (m : ℤ) : (p + shift m) 2 = p 2 := by
  simp [shift]

/-- Every element of the lattice is a multiple of the generator. -/
theorem exists_shift_of_mem {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ lattice) :
    ∃ m : ℤ, γ = shift m := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff γ).1 hγ
  refine ⟨m, ?_⟩
  ext i
  fin_cases i
  · simpa [shift] using h0
  · simpa [shift] using h1
  · simpa [shift] using h2

/-- A point lies on a translate of the upright band of the curl exactly when, for a sign `ε`, it
lies over the graph `x - y = ε zig (x + y)` within `1/4` of the height `ε sgn v hill (zig v)`. -/
theorem mem_saturation_curlBand_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => curlBand) ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ p 0 - p 1 = ε * zig (p 0 + p 1) ∧
        |p 2 - ε * (sgn (p 0 + p 1) * hill (zig (p 0 + p 1)))| ≤ 1 / 4 := by
  constructor
  · rintro ⟨γ, hγ, _, τ, s, hs, hq⟩
    obtain ⟨m, rfl⟩ := exists_shift_of_mem hγ
    have c0 := congrFun (congrArg WithLp.ofLp hq) 0
    have c1 := congrFun (congrArg WithLp.ofLp hq) 1
    have c2 := congrFun (congrArg WithLp.ofLp hq) 2
    change curlBand (τ, s) 0 = (p + shift m) 0 at c0
    change curlBand (τ, s) 1 = (p + shift m) 1 at c1
    change curlBand (τ, s) 2 = (p + shift m) 2 at c2
    rw [curlBand_apply_zero, add_shift_zero] at c0
    rw [curlBand_apply_one, add_shift_one] at c1
    rw [curlBand_apply_two, add_shift_two] at c2
    simp only at c0 c1 c2
    have hv : 384 * τ = p 0 + p 1 + 192 * m := by linarith
    rw [hv, zig_add_int] at c0 c1 c2
    rw [sgn_add_int] at c2
    have hs' : |s / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    rcases Int.even_or_odd m with hm | hm
    · rw [hm.neg_one_zpow] at c0 c1 c2
      simp only [one_mul] at c0 c1 c2
      refine ⟨1, Or.inl rfl, by linarith, ?_⟩
      have e : p 2 - 1 * (sgn (p 0 + p 1) * hill (zig (p 0 + p 1))) = s / 4 := by
        rw [one_mul]
        linarith
      rw [e]
      exact hs'
    · rw [hm.neg_one_zpow] at c0 c1 c2
      simp only [neg_one_mul, hill_neg] at c0 c1 c2
      refine ⟨-1, Or.inr rfl, by linarith, ?_⟩
      have e : p 2 - -1 * (sgn (p 0 + p 1) * hill (zig (p 0 + p 1))) = s / 4 := by
        rw [neg_one_mul]
        linarith
      rw [e]
      exact hs'
  · rintro ⟨ε, hε, hu, hz⟩
    rcases hε with rfl | rfl
    · rw [one_mul] at hu hz
      refine ⟨0, lattice.zero_mem, 0, (p 0 + p 1) / 384,
        4 * (p 2 - sgn (p 0 + p 1) * hill (zig (p 0 + p 1))), ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · have e : (384 : ℝ) * ((p 0 + p 1) / 384) = p 0 + p 1 := by ring
        rw [add_zero]
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, curlBand_apply_zero, e]
          linarith
        · simp only [Fin.mk_one, curlBand_apply_one, e]
          linarith
        · simp only [Fin.reduceFinMk, curlBand_apply_two, e]
          ring
    · rw [neg_one_mul] at hu
      have hz' : |p 2 + sgn (p 0 + p 1) * hill (zig (p 0 + p 1))| ≤ 1 / 4 := by
        have e : p 2 - -1 * (sgn (p 0 + p 1) * hill (zig (p 0 + p 1))) =
            p 2 + sgn (p 0 + p 1) * hill (zig (p 0 + p 1)) := by ring
        rw [e] at hz
        exact hz
      refine ⟨shift 1, shift_mem 1, 0, (p 0 + p 1 + 192) / 384,
        4 * (p 2 + sgn (p 0 + p 1) * hill (zig (p 0 + p 1))), ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · have e : (384 : ℝ) * ((p 0 + p 1 + 192) / 384) = p 0 + p 1 + 192 * ((1 : ℤ) : ℝ) := by
          push_cast
          ring
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, curlBand_apply_zero, e, zig_add_int, add_shift_zero]
          push_cast
          rw [zpow_one]
          linarith
        · simp only [Fin.mk_one, curlBand_apply_one, e, zig_add_int, add_shift_one]
          push_cast
          rw [zpow_one]
          linarith
        · simp only [Fin.reduceFinMk, curlBand_apply_two, e, zig_add_int, sgn_add_int,
            add_shift_two]
          rw [zpow_one, neg_one_mul, neg_one_mul, hill_neg]
          ring

/-- A point lies on a translate of an upright band of the `0`-smoothing exactly when it lies over
one of the graphs `x - y = ± ridge (x + y)` at a height of absolute value at most `1/4`. -/
theorem mem_saturation_zeroRibbons_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ saturation lattice (bandSet zeroRibbons) ↔
      |p 2| ≤ 1 / 4 ∧ |p 0 - p 1| = ridge (p 0 + p 1) := by
  constructor
  · rintro ⟨γ, hγ, i, τ, s, hs, hq⟩
    obtain ⟨m, rfl⟩ := exists_shift_of_mem hγ
    have c0 := congrFun (congrArg WithLp.ofLp hq) 0
    have c1 := congrFun (congrArg WithLp.ofLp hq) 1
    have c2 := congrFun (congrArg WithLp.ofLp hq) 2
    change zeroRibbons i (τ, s) 0 = (p + shift m) 0 at c0
    change zeroRibbons i (τ, s) 1 = (p + shift m) 1 at c1
    change zeroRibbons i (τ, s) 2 = (p + shift m) 2 at c2
    rw [add_shift_zero] at c0
    rw [add_shift_one] at c1
    rw [zeroRibbons_apply_two, add_shift_two] at c2
    have hsub := zeroRibbons_apply_sub i τ s
    have hadd := zeroRibbons_apply_add i τ s
    have hv : 192 * τ = p 0 + p 1 + 192 * m := by linarith
    rw [hv, ridge_add_int] at hsub
    have hr := one_le_ridge (p 0 + p 1)
    refine ⟨?_, ?_⟩
    · rw [← c2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · have e : p 0 - p 1 = zeroSign i * ridge (p 0 + p 1) := by linarith
      rw [e, abs_mul, abs_zeroSign, one_mul, abs_of_pos (by linarith)]
  · rintro ⟨hz, hu⟩
    have hr := one_le_ridge (p 0 + p 1)
    have key : ∀ i : Fin 2, p 0 - p 1 = zeroSign i * ridge (p 0 + p 1) →
        p ∈ saturation lattice (bandSet zeroRibbons) := by
      intro i hi
      refine ⟨0, lattice.zero_mem, i, (p 0 + p 1) / 192, 4 * p 2, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · have hsub := zeroRibbons_apply_sub i ((p 0 + p 1) / 192) (4 * p 2)
        have hadd := zeroRibbons_apply_add i ((p 0 + p 1) / 192) (4 * p 2)
        have e : (192 : ℝ) * ((p 0 + p 1) / 192) = p 0 + p 1 := by ring
        rw [e] at hsub hadd
        rw [add_zero]
        ext j
        fin_cases j
        · simp only [Fin.zero_eta]
          linarith
        · simp only [Fin.mk_one]
          linarith
        · simp only [Fin.reduceFinMk, zeroRibbons_apply_two]
          ring
    rcases abs_eq (by linarith : (0 : ℝ) ≤ ridge (p 0 + p 1)) |>.1 hu with h | h
    · exact key 0 (by simpa [zeroSign] using h)
    · exact key 1 (by simpa [zeroSign] using h)

/-- The set swept out by the upright band of the `∞`-smoothing: the points over the core of the
ring at a height of absolute value at most `1/4`. -/
theorem mem_bandSet_inftyRibbon_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ bandSet (fun _ : Fin 1 => inftyRibbon) ↔
      |p 2| ≤ 1 / 4 ∧ smoothAbs (p 0 - p 1) = zig (p 0 + p 1) ∧ |p 0 + p 1 - 96| ≤ 96 := by
  constructor
  · rintro ⟨-, τ, s, hs, rfl⟩
    have hmem : ringBand 0 (τ, 0) ∈ bandSet (fun _ : Fin 1 => ringBand 0) :=
      ⟨0, τ, 0, by simp, rfl⟩
    rw [bandSet_ringBand_zero] at hmem
    obtain ⟨-, -, hV⟩ := hmem
    have hg := gaugeRay_ringRad (τ, 0)
    unfold gaugeRay at hg
    simp only at hg
    rw [clamp_of_abs_le (by simp)] at hg
    have hsub := ringBand_sub 0 (τ, 0)
    have hadd := ringBand_add 0 (τ, 0)
    rw [ringRadAt_zero] at hsub hadd
    simp only at hsub hadd
    refine ⟨?_, ?_, ?_⟩
    · rw [inftyRibbon_apply_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp only
      linarith
    · rw [inftyRibbon_apply_zero, inftyRibbon_apply_one, hsub, hadd]
      linarith
    · rw [inftyRibbon_apply_zero, inftyRibbon_apply_one]
      exact hV
  · rintro ⟨hz, hg, hV⟩
    have hmem : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ringSet := by
      refine ⟨by simp, ?_, by simpa using hV⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      show |smoothAbs (p 0 - p 1) - zig (p 0 + p 1)| ≤ 1 / 2
      rw [hg, sub_self, abs_zero]
      norm_num
    rw [← bandSet_ringBand_zero] at hmem
    obtain ⟨_, τ, s, hs, hq⟩ := hmem
    have hq : ringBand 0 (τ, s) = !₂[p 0, p 1, 0] := hq
    have hgr := gaugeRay_ringRad (τ, s)
    unfold gaugeRay at hgr
    simp only at hgr
    rw [clamp_of_abs_le (by linarith)] at hgr
    have hsub := ringBand_sub 0 (τ, s)
    have hadd := ringBand_add 0 (τ, s)
    rw [ringRadAt_zero, hq] at hsub hadd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub hadd
    have hsub' : p 0 - p 1 = ringRad (τ, s) * dirA τ := hsub
    have hadd' : p 0 + p 1 = 96 + ringRad (τ, s) * dirD τ := hadd
    rw [← hsub', ← hadd'] at hgr
    have hs0 : s = 0 := by linarith
    rw [hs0] at hq
    refine ⟨0, τ, 4 * p 2, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · show inftyRibbon (τ, 4 * p 2) = p
      unfold inftyRibbon
      simp only
      rw [hq]
      ext j
      fin_cases j
      · simp
      · simp
      · simp

/-- A point lies on a translate of the upright band of the `∞`-smoothing exactly when it lies
over the curve `smoothAbs (x - y) = |zig (x + y)|` at a height of absolute value at most
`1/4`. -/
theorem mem_saturation_inftyRibbon_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => inftyRibbon) ↔
      |p 2| ≤ 1 / 4 ∧ smoothAbs (p 0 - p 1) = |zig (p 0 + p 1)| := by
  constructor
  · rintro ⟨γ, hγ, hmem⟩
    obtain ⟨m, rfl⟩ := exists_shift_of_mem hγ
    rw [mem_bandSet_inftyRibbon_iff, add_shift_zero, add_shift_one, add_shift_two] at hmem
    obtain ⟨hz, hg, -⟩ := hmem
    refine ⟨hz, ?_⟩
    have e1 : p 0 + 96 * (m : ℝ) - (p 1 + 96 * m) = p 0 - p 1 := by ring
    have e2 : p 0 + 96 * (m : ℝ) + (p 1 + 96 * m) = p 0 + p 1 + 192 * m := by ring
    rw [e1, e2] at hg
    rw [← abs_zig_add_int (p 0 + p 1) m, ← hg, abs_of_pos (smoothAbs_pos _)]
  · rintro ⟨hz, hg⟩
    set m : ℤ := -⌊(p 0 + p 1) / 192⌋ with hm
    have h1 := Int.floor_le ((p 0 + p 1) / 192)
    have h2 := Int.lt_floor_add_one ((p 0 + p 1) / 192)
    rw [le_div_iff₀ (by norm_num)] at h1
    rw [div_lt_iff₀ (by norm_num)] at h2
    have hw : |p 0 + p 1 + 192 * (m : ℝ) - 96| ≤ 96 := by
      rw [hm, abs_le]
      push_cast
      constructor <;> linarith
    refine ⟨shift m, shift_mem m, ?_⟩
    rw [mem_bandSet_inftyRibbon_iff, add_shift_zero, add_shift_one, add_shift_two]
    have e1 : p 0 + 96 * (m : ℝ) - (p 1 + 96 * m) = p 0 - p 1 := by ring
    have e2 : p 0 + 96 * (m : ℝ) + (p 1 + 96 * m) = p 0 + p 1 + 192 * m := by ring
    rw [e1, e2]
    refine ⟨hz, ?_, hw⟩
    rw [hg, ← abs_zig_add_int (p 0 + p 1) m, abs_of_nonneg (zig_nonneg hw)]

/-! ### The three pictures in the cube, and their agreement outside it -/

/-- A point where the zigzag and the coordinate `x - y` are small, at a height of absolute value
at most `3`, lies in a translate of the standard cube. -/
theorem mem_saturation_standardBall {p : EuclideanSpace ℝ (Fin 3)}
    (h : |zig (p 0 + p 1)| + |p 0 - p 1| ≤ 6) (hz : |p 2| ≤ 3) :
    p ∈ saturation lattice standardBall := by
  have hlt : |zig (p 0 + p 1)| < 64 := by linarith [abs_nonneg (p 0 - p 1)]
  obtain ⟨k, hk, -, -⟩ := exists_int_of_abs_zig_lt hlt
  have habs := abs_zig_of_abs_sub_le hk
  rw [habs] at h
  have h1 := abs_le.1 (le_refl |p 0 + p 1 - 192 * (k : ℝ)|)
  have h2 := abs_le.1 (le_refl |p 0 - p 1|)
  refine ⟨shift (-k), shift_mem _, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [add_shift_zero, abs_le]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp only [Fin.mk_one]
    rw [add_shift_one, abs_le]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp only [Fin.reduceFinMk]
    rw [add_shift_two]
    exact hz

/-- Over the standard cube the zigzag is the identity. -/
theorem zig_of_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    zig (p 0 + p 1) = p 0 + p 1 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  exact zig_of_abs_le (by rw [abs_le]; constructor <;> linarith)

/-- Over the standard cube the slope of the zigzag is `1`. -/
theorem sgn_of_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    sgn (p 0 + p 1) = 1 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  exact sgn_of_abs_le (by rw [abs_le]; constructor <;> linarith)

/-- In the standard cube the translates of the upright band of the curl are the standard crossing
of two vertical ribbons. -/
theorem mem_saturation_curlBand_iff_of_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => curlBand) ↔
      p ∈ ({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_saturation_curlBand_iff, zig_of_mem_standardBall hp, sgn_of_mem_standardBall hp]
  constructor
  · rintro ⟨ε, hε, hu, hh⟩
    rcases hε with rfl | rfl
    · left
      have h1 : p 1 = 0 := by linarith
      refine ⟨h1, ?_⟩
      rw [h1, add_zero, one_mul, one_mul] at hh
      exact hh
    · right
      have h0 : p 0 = 0 := by linarith
      refine ⟨h0, ?_⟩
      rw [h0, zero_add, one_mul] at hh
      have e : p 2 - -1 * hill (p 1) = p 2 + Real.smoothTransition (1 - p 1 * p 1) := by
        unfold hill
        ring
      rw [← e]
      exact hh
  · rintro (⟨h1, hh⟩ | ⟨h0, hh⟩)
    · refine ⟨1, Or.inl rfl, by rw [h1]; ring, ?_⟩
      rw [h1, add_zero, one_mul, one_mul]
      exact hh
    · refine ⟨-1, Or.inr rfl, by rw [h0]; ring, ?_⟩
      rw [h0, zero_add, one_mul]
      have e : p 2 - -1 * hill (p 1) = p 2 + Real.smoothTransition (1 - p 1 * p 1) := by
        unfold hill
        ring
      rw [e]
      exact hh

/-- In the standard cube the translates of the upright bands of the `0`-smoothing are the
standard `0`-smoothing of the crossing of ribbons. -/
theorem mem_saturation_zeroRibbons_iff_of_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) :
    p ∈ saturation lattice (bandSet zeroRibbons) ↔
      p ∈ ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_saturation_zeroRibbons_iff]
  unfold ridge
  rw [zig_of_mem_standardBall hp, abs_sub_comm]
  rfl

/-- In the standard cube the translates of the upright band of the `∞`-smoothing are the
standard `∞`-smoothing of the crossing of ribbons. -/
theorem mem_saturation_inftyRibbon_iff_of_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => inftyRibbon) ↔
      p ∈ ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_saturation_inftyRibbon_iff, zig_of_mem_standardBall hp]
  have e : smoothAbs (p 1 - p 0) = smoothAbs (p 0 - p 1) := by
    rw [← smoothAbs_neg, neg_sub]
  show _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
  rw [e]
  exact and_congr_right fun _ => eq_comm

/-- A point of a translate of the upright band of the curl outside the translates of the cube
lies where the zigzag is large, at a height of absolute value at most `1/4`. -/
theorem far_of_mem_saturation_curlBand {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall)
    (h : p ∈ saturation lattice (bandSet fun _ : Fin 1 => curlBand)) :
    3 < |zig (p 0 + p 1)| ∧ |p 0 - p 1| = |zig (p 0 + p 1)| ∧ |p 2| ≤ 1 / 4 := by
  obtain ⟨ε, hε, hu, hh⟩ := (mem_saturation_curlBand_iff p).1 h
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hu' : |p 0 - p 1| = |zig (p 0 + p 1)| := by rw [hu, abs_mul, hε1, one_mul]
  have hb : |ε * (sgn (p 0 + p 1) * hill (zig (p 0 + p 1)))| ≤ 1 := by
    rw [abs_mul, abs_mul, hε1, one_mul, abs_of_nonneg (hill_nonneg _)]
    calc |sgn (p 0 + p 1)| * hill (zig (p 0 + p 1)) ≤ 1 * 1 :=
          mul_le_mul (abs_sgn_le_one _) (hill_le_one _) (hill_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hz3 : |p 2| ≤ 3 := by
    have h1 := abs_le.1 hh
    have h2 := abs_le.1 hb
    rw [abs_le]
    constructor <;> linarith
  have hbig : 3 < |zig (p 0 + p 1)| := by
    by_contra hcon
    push Not at hcon
    exact hp (mem_saturation_standardBall (by rw [hu']; linarith) hz3)
  refine ⟨hbig, hu', ?_⟩
  rw [hill_of_one_le (by linarith), mul_zero, mul_zero, sub_zero] at hh
  exact hh

/-- Outside the translates of the cube the translates of the upright band of the curl and of the
upright bands of the `0`-smoothing coincide. -/
theorem mem_saturation_curlBand_iff_zeroRibbons {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => curlBand) ↔
      p ∈ saturation lattice (bandSet zeroRibbons) := by
  constructor
  · intro h
    obtain ⟨hbig, hu, hz⟩ := far_of_mem_saturation_curlBand hp h
    rw [mem_saturation_zeroRibbons_iff]
    refine ⟨hz, ?_⟩
    unfold ridge
    rw [smoothAbs_eq_abs_of_le (by linarith), hu]
  · intro h
    obtain ⟨hz, hu⟩ := (mem_saturation_zeroRibbons_iff p).1 h
    unfold ridge at hu
    have hle := smoothAbs_le (zig (p 0 + p 1))
    have hbig : 5 / 2 < |zig (p 0 + p 1)| := by
      by_contra hcon
      push Not at hcon
      exact hp (mem_saturation_standardBall (by rw [hu]; linarith) (by linarith))
    rw [smoothAbs_eq_abs_of_le (by linarith)] at hu
    rw [mem_saturation_curlBand_iff]
    rcases abs_eq_abs.1 hu with h' | h'
    · refine ⟨1, Or.inl rfl, by rw [h']; ring, ?_⟩
      rw [hill_of_one_le (by linarith), mul_zero, mul_zero, sub_zero]
      exact hz
    · refine ⟨-1, Or.inr rfl, by rw [h']; ring, ?_⟩
      rw [hill_of_one_le (by linarith), mul_zero, mul_zero, sub_zero]
      exact hz

/-- Outside the translates of the cube the translates of the upright band of the curl and of the
upright band of the `∞`-smoothing coincide. -/
theorem mem_saturation_curlBand_iff_inftyRibbon {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) :
    p ∈ saturation lattice (bandSet fun _ : Fin 1 => curlBand) ↔
      p ∈ saturation lattice (bandSet fun _ : Fin 1 => inftyRibbon) := by
  constructor
  · intro h
    obtain ⟨hbig, hu, hz⟩ := far_of_mem_saturation_curlBand hp h
    rw [mem_saturation_inftyRibbon_iff]
    refine ⟨hz, ?_⟩
    rw [smoothAbs_eq_abs_of_le (by rw [hu]; linarith), hu]
  · intro h
    obtain ⟨hz, hg⟩ := (mem_saturation_inftyRibbon_iff p).1 h
    have hle := smoothAbs_le (p 0 - p 1)
    have hge := abs_le_smoothAbs (p 0 - p 1)
    have hbig : 5 / 2 < |p 0 - p 1| := by
      by_contra hcon
      push Not at hcon
      exact hp (mem_saturation_standardBall (by rw [← hg]; linarith) (by linarith))
    rw [smoothAbs_eq_abs_of_le (by linarith)] at hg
    rw [mem_saturation_curlBand_iff]
    rcases abs_eq_abs.1 hg with h' | h'
    · refine ⟨1, Or.inl rfl, by rw [h']; ring, ?_⟩
      rw [hill_of_one_le (by rw [← hg]; linarith), mul_zero, mul_zero, sub_zero]
      exact hz
    · refine ⟨-1, Or.inr rfl, by rw [h']; ring, ?_⟩
      rw [hill_of_one_le (by rw [← hg]; linarith), mul_zero, mul_zero, sub_zero]
      exact hz

/-! ### Flat bands and upright bands with the same core -/

section Side

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Two bands `b` and `b'` with the same core leave it to independent sides when some map `P`
straightens `b` (the composite `P ∘ b` has injective differential on the core) and is constant
across `b'`: then no convex combination of the two transverse derivatives is a multiple of the
velocity of the core. -/
theorem side_of_comp {b b' : ℝ × ℝ → V} {P : V → W} {G : ℝ × ℝ → W} {s : ℝ}
    (hb : DifferentiableAt ℝ b (s, 0)) (hb' : DifferentiableAt ℝ b' (s, 0))
    (hP : DifferentiableAt ℝ P (b (s, 0))) (hcore : b' (s, 0) = b (s, 0))
    (hG : ∀ q, P (b q) = G q) (hGinj : Function.Injective (fderiv ℝ G (s, 0)))
    (hconst : ∀ t, P (b' (s, t)) = P (b' (s, 0)))
    (hinj' : Function.Injective (fderiv ℝ b' (s, 0))) (u x y : ℝ)
    (h : x • fderiv ℝ b (s, 0) (1, 0) + y • ((1 - u) • fderiv ℝ b (s, 0) (0, 1) +
        u • fderiv ℝ b' (s, 0) (0, 1)) = 0) : y = 0 := by
  set A := fderiv ℝ P (b (s, 0)) with hA
  have hcomp : fderiv ℝ G (s, 0) = A.comp (fderiv ℝ b (s, 0)) := by
    have e : G = P ∘ b := funext fun q => (hG q).symm
    rw [e, fderiv_comp (s, 0) hP hb]
  have hA3 : A (fderiv ℝ b' (s, 0) (0, 1)) = 0 := by
    have hP' : DifferentiableAt ℝ P (b' (s, 0)) := by rw [hcore]; exact hP
    have h1 : HasDerivAt (fun t : ℝ => b' (s, t)) (fderiv ℝ b' (s, 0) (0, 1)) 0 := by
      have hγ : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
      exact hb'.hasFDerivAt.comp_hasDerivAt 0 hγ
    have h2 : HasDerivAt (fun t : ℝ => P (b' (s, t)))
        (fderiv ℝ P (b' (s, 0)) (fderiv ℝ b' (s, 0) (0, 1))) 0 :=
      hP'.hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun t : ℝ => P (b' (s, t))) 0 0 := by
      simp only [hconst]
      exact hasDerivAt_const _ _
    have h4 := h2.unique h3
    rw [hcore] at h4
    exact h4
  have hAh := congrArg A h
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hA3, smul_zero, add_zero,
    map_zero] at hAh
  have hG0 : fderiv ℝ G (s, 0) (x, y * (1 - u)) = 0 := by
    rw [hcomp]
    have e : ((x, y * (1 - u)) : ℝ × ℝ) =
        x • ((1 : ℝ), (0 : ℝ)) + (y * (1 - u)) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← hAh, smul_smul]
  have hz := hGinj (a₂ := 0) (by rw [hG0, map_zero])
  rw [Prod.mk_eq_zero] at hz
  obtain ⟨hx, hy⟩ := hz
  rw [hx, zero_smul, zero_add, smul_add, smul_smul, smul_smul, hy, zero_smul, zero_add] at h
  have hD3 : fderiv ℝ b' (s, 0) (0, 1) ≠ 0 := by
    intro h0
    have h5 := hinj' (a₁ := ((0 : ℝ), (1 : ℝ))) (a₂ := 0) (by rw [h0, map_zero])
    simp at h5
  have hyu : y * u = 0 := (smul_eq_zero.1 h).resolve_right hD3
  linarith

end Side

/-! ### The framed links of the thickened plane -/

/-- The flat kink in the thickened plane: the image of the band of the kink. -/
def flatCurl : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link isBandFamilyMod_kinkBand

/-- The upright curl in the thickened plane: the image of the upright band of the curl. -/
def curlLink : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link isBandFamilyMod_curlBand

/-- The upright `0`-smoothing of the curl in the thickened plane. -/
def zeroLink : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link isBandFamilyMod_zeroRibbons

/-- The upright `∞`-smoothing of the curl in the thickened plane. -/
def inftyLink : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link isBandFamilyMod_inftyRibbon

/-- The image of a set under the covering of `ℝ³` minus the axis, split, is its image under the
covering of the thickened plane. -/
theorem image_split_cover (S : Set (EuclideanSpace ℝ (Fin 3))) :
    split '' (cover '' S) = planeCover '' S :=
  image_image split cover S

/-- The image of a framed link of `ℝ³` under the splitting. -/
theorem coe_map_split
    (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ((K.map split : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) :
      Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = split '' (K : Set (EuclideanSpace ℝ (Fin 3))) :=
  FramedLink.coe_map contMDiff_split injective_split preserves_split K

/-- The kink of `ℝ³`, split, is the flat kink of the thickened plane. -/
theorem map_split_kink : kink.map split = flatCurl := by
  apply FramedLink.ext
  rw [coe_map_split, coe_kink, ← bandSet_kinkBand, image_split_cover]
  rfl

/-- The flat kink and the upright curl are isotopic: the band is turned upright about its
core. -/
theorem isotopic_flatCurl : flatCurl.IsotopicB curlLink := by
  refine isLatticeCover_planeCover.isotopic_of_core_eq isBandFamilyMod_kinkBand
    isBandFamilyMod_curlBand (fun _ s t => ?_) (fun _ s => curlBand_core s)
    (fun _ s u _ x y h => ?_) rfl rfl
  · rw [curlBand_add_one, kinkBand_add_one_eq]
  · have hb : DifferentiableAt ℝ kinkBand (s, 0) := contDiff_kinkBand.differentiable (by simp) _
    have hb' : DifferentiableAt ℝ curlBand (s, 0) := contDiff_curlBand.differentiable (by simp) _
    have hd2 : Differentiable ℝ fun q : ℝ × ℝ => -q.2 / 2 := by fun_prop
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (glide q, -q.2 / 2)) (s, 0) :=
      ((contDiff_glide.differentiable (by simp)).prodMk hd2) _
    have hA : HasDerivAt (fun t : ℝ => (glide (t, 0), -(0 : ℝ) / 2))
        (384 + deriv Real.squareWave (4 * s) * 0, 0) s :=
      (hasDerivAt_glide_fst s 0).prodMk (hasDerivAt_const s _)
    have hB : HasDerivAt (fun t : ℝ => (glide (s, t), -t / 2))
        (Real.squareWave (4 * s) / 4, -1 / 2) 0 := by
      refine (hasDerivAt_glide_snd s 0).prodMk ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).div_const 2
    refine side_of_comp (P := straighten) (G := fun q : ℝ × ℝ => (glide q, -q.2 / 2)) hb hb'
      (differentiable_straighten _) (curlBand_core s) straighten_kinkBand
      (injective_fderiv_of_partials hd hA hB (by simp)) (fun t => ?_)
      (isBandFamilyMod_curlBand.2.2.1 0 s 0 (by simp)) u x y h
    unfold straighten
    simp only [curlBand_apply_zero, curlBand_apply_one]

/-- Running once through a graph band with periodic graph and height translates by the
direction of its axis. -/
theorem graphBand_add_one {d₀ d₁ n₀ n₁ : ℝ} {g h : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hh : Function.Periodic h 1) (α β τ s : ℝ) :
    graphBand d₀ d₁ n₀ n₁ g h α β (τ + 1, s) - graphBand d₀ d₁ n₀ n₁ g h α β (τ, s) =
      !₂[d₀, d₁, 0] := by
  have e1 := hg τ
  have e2 := hh τ
  ext i
  fin_cases i
  · simp [graphBand, e1]
    ring
  · simp [graphBand, e1]
    ring
  · simp [graphBand, e2]

/-- The flat `0`-smoothing of the kink in the thickened plane. -/
def flatZero : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link
    (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩)

/-- The flat `∞`-smoothing of the kink in the thickened plane. -/
def flatInfty : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  isLatticeCover_planeCover.link (isBandFamilyMod_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩)

/-- The `0`-smoothing of the kink of `ℝ³`, split, is the flat `0`-smoothing of the thickened
plane. -/
theorem map_split_kinkZero : kinkZero.map split = flatZero := by
  apply FramedLink.ext
  rw [coe_map_split]
  exact image_split_cover _

/-- The `∞`-smoothing of the kink of `ℝ³`, split, is the flat `∞`-smoothing of the thickened
plane. -/
theorem map_split_kinkInfty : kinkInfty.map split = flatInfty := by
  apply FramedLink.ext
  rw [coe_map_split]
  exact image_split_cover _

/-- The flat `0`-smoothing and the upright `0`-smoothing are isotopic. -/
theorem isotopic_flatZero : flatZero.IsotopicB zeroLink := by
  refine isLatticeCover_planeCover.isotopic_of_core_eq
    (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩)
    isBandFamilyMod_zeroRibbons (fun i s t => ?_) (fun i s => ?_)
    (fun i s u _ x y h => ?_) rfl rfl
  · have hp : Function.Periodic (fun τ : ℝ => (1 - (0 : ℝ)) * (zeroSign i * ridge (192 * τ)) +
        0 * zeroCentre i) 1 := by
      intro τ
      have := zeroGraph_periodic i τ
      simp only at this ⊢
      rw [this]
    unfold zeroRibbons zeroBands
    rw [graphBand_add_one (zeroGraph_periodic i) (fun _ => rfl),
      graphBand_add_one hp (fun _ => rfl)]
  · ext j
    fin_cases j <;> simp [zeroRibbons, zeroBands, graphBand]
  · set P : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun p =>
      (p 0 + p 1, p 0 - p 1 - zeroSign i * ridge (p 0 + p 1)) with hPdef
    have h0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 0 : ℝ) :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    have h1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℝ) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    have hr : Differentiable ℝ ridge := contDiff_ridge.differentiable (by simp)
    have hP : Differentiable ℝ P :=
      (h0.add h1).prodMk ((h0.sub h1).sub ((hr.comp (h0.add h1)).const_mul _))
    have hb : DifferentiableAt ℝ (zeroBands zeroCentre zeroWidth 0 i) (s, 0) :=
      ((isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0)
        ⟨le_rfl, zero_le_one⟩).1 i).differentiable (by simp) _
    have hb' : DifferentiableAt ℝ (zeroRibbons i) (s, 0) :=
      (isBandFamilyMod_zeroRibbons.1 i).differentiable (by simp) _
    have hG : ∀ q : ℝ × ℝ, P (zeroBands zeroCentre zeroWidth 0 i q) = (192 * q.1, q.2 / 2) := by
      rintro ⟨τ, σ⟩
      have hsub := zeroBands_apply_sub zeroCentre zeroWidth 0 i τ σ
      have hadd := zeroBands_apply_add zeroCentre zeroWidth 0 i τ σ
      simp only [hPdef]
      rw [hadd, hsub]
      refine Prod.ext rfl ?_
      simp only
      ring
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (192 * q.1, q.2 / 2)) (s, 0) := by
      fun_prop
    have hA : HasDerivAt (fun t : ℝ => (192 * t, (0 : ℝ) / 2)) ((192 : ℝ), (0 : ℝ)) s := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
      simpa using (hasDerivAt_id s).const_mul (192 : ℝ)
    have hB : HasDerivAt (fun t : ℝ => (192 * s, t / 2)) ((0 : ℝ), (1 / 2 : ℝ)) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) _) ?_
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    have hcore : zeroRibbons i (s, 0) = zeroBands zeroCentre zeroWidth 0 i (s, 0) := by
      ext j
      fin_cases j <;> simp [zeroRibbons, zeroBands, graphBand]
    refine side_of_comp (P := P) (G := fun q : ℝ × ℝ => (192 * q.1, q.2 / 2)) hb hb' (hP _)
      hcore hG (injective_fderiv_of_partials hd hA hB (by norm_num)) (fun t => ?_)
      (isBandFamilyMod_zeroRibbons.2.2.1 i s 0 (by simp)) u x y h
    simp only [hPdef, zeroRibbons_apply_add, zeroRibbons_apply_sub]

/-- The projection of `ℝ³` to the plane of the first two coordinates, as a map of `ℝ³`. -/
def flatten : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))

/-- The value of the projection to the plane of the first two coordinates. -/
theorem flatten_apply (p : EuclideanSpace ℝ (Fin 3)) : flatten p = !₂[p 0, p 1, 0] := by
  ext j
  fin_cases j <;> simp [flatten]

/-- The flat `∞`-smoothing and the upright `∞`-smoothing are isotopic. -/
theorem isotopic_flatInfty : flatInfty.IsotopicB inftyLink := by
  refine isLatticeCover_planeCover.isotopic_of_core_eq
    (isBandFamilyMod_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩)
    isBandFamilyMod_inftyRibbon (fun _ s t => ?_) (fun _ s => ?_)
    (fun _ s u _ x y h => ?_) rfl rfl
  · have e : inftyRibbon (s + 1, t) = inftyRibbon (s, t) := by
      unfold inftyRibbon
      rw [ringBand_add_one]
    rw [e, ringBand_add_one]
    simp
  · simp [inftyRibbon]
  · have hb : DifferentiableAt ℝ (ringBand 0) (s, 0) :=
      (contDiff_ringBand_apply 0).differentiable (by simp) _
    have hb' : DifferentiableAt ℝ inftyRibbon (s, 0) :=
      contDiff_inftyRibbon.differentiable (by simp) _
    have hG : ∀ q : ℝ × ℝ, flatten (ringBand 0 q) = ringBand 0 q := by
      intro q
      rw [flatten_apply]
      ext j
      fin_cases j <;> simp [ringBand_apply_two]
    refine side_of_comp (P := flatten) (G := ringBand 0) hb hb' flatten.differentiableAt
      (by simp [inftyRibbon]) hG
      (injective_fderiv_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩ s (by simp)) (fun t => ?_)
      (injective_fderiv_inftyRibbon (s, 0)) u x y h
    rw [flatten_apply, flatten_apply]
    simp [inftyRibbon_apply_zero, inftyRibbon_apply_one]

/-- **The ribbon making one turn is the upright curl.**  For every small enough `w > 0` the
ribbon of half-width `w` along the circle of radius `2` with the field making one full turn about
it is a framed knot of `ℝ³`, and its image in the thickened plane is isotopic to the upright
curl. -/
theorem exists_pos_forall_isotopic_curlLink :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (K : Set (EuclideanSpace ℝ (Fin 3))) = twistRibbon w ∧
        (K.map split : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (EuclideanSpace ℝ (Fin 2) × ℝ)).IsotopicB curlLink := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_isotopic_kink
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨⟨K, hK⟩, hiso⟩ := H w hw hwε
  refine ⟨K, hK, ?_⟩
  have h1 := FramedLink.IsotopicB.map contMDiff_split injective_split preserves_split (hiso K hK)
  rw [map_split_kink] at h1
  exact Relation.EqvGen.trans _ _ _ h1 isotopic_flatCurl

/-- The upright `0`-smoothing is isotopic to the two flat annuli around the axis. -/
theorem isotopic_zeroLink :
    zeroLink.IsotopicB (twoAnnuli.map split :
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  have h1 := FramedLink.IsotopicB.map contMDiff_split injective_split preserves_split
    isotopic_kinkZero
  rw [map_split_kinkZero] at h1
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ isotopic_flatZero) h1

/-- The upright `∞`-smoothing is isotopic to a flat round annulus. -/
theorem isotopic_inftyLink :
    inftyLink.IsotopicB (roundRing.map split :
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  have h1 := FramedLink.IsotopicB.map contMDiff_split injective_split preserves_split
    isotopic_kinkInfty
  rw [map_split_kinkInfty] at h1
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ isotopic_flatInfty) h1

/-! ### The skein triple of the upright curl and the framing relation -/

/-- The exponential polar covering of the thickened plane is an oriented coordinate ball. -/
theorem isOrientedBall_planeCover :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) planeCover := by
  have h := isLatticeCover_planeCover.isOrientedBall preserves_planeCover 0 (l := 1) one_pos
    (lattice_coord_lt (by norm_num))
  have e : (fun p : EuclideanSpace ℝ (Fin 3) => planeCover (0 + (1 : ℝ) • p)) = planeCover := by
    funext p
    rw [one_smul, zero_add]
  rwa [e] at h

/-- The flat annulus between the circles of radii `1` and `2`, as a framed knot of `ℝ³`. -/
def annulusLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨standardAnnulus, 1, _, isBandFamily_tiltedBand 0, bandSet_tiltedBand_zero.symm⟩

/-- The carrier of the framed knot `annulusLink` is the standard flat annulus. -/
theorem coe_annulusLink :
    (annulusLink : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus :=
  rfl

/-- The image in the thickened plane of a framed link of `ℝ³`. -/
def splitLink (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  K.map split

/-- The carrier of the image of a framed link in the thickened plane. -/
theorem coe_splitLink
    (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    (splitLink K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      split '' (K : Set (EuclideanSpace ℝ (Fin 3))) :=
  coe_map_split K

section Tangles

variable (X : Set (EuclideanSpace ℝ (Fin 2))) (L : Type*)

/-- The empty tangle of the thickened plane. -/
def emptyTangle : StatedTangle (𝓡 2) X L :=
  ofLink X L (∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))

/-- **The skein triple of the upright curl**, with the standard pictures written out: in the
chart given by the exponential polar covering, the upright curl is the standard crossing of two
vertical ribbons, of which the two ribbons are lengthwise pieces of its band, and the two upright
smoothings are the standard smoothings; outside the chart the three tangles coincide, and they
have no ends. -/
theorem curl_triple :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
        (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
        IsTangleParam (𝓡 2) X c a ∧ (ofLink X L curlLink).1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
      (ofLink X L curlLink).1.1 ∩ φ '' standardBall =
        φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
            standardBall) ∧
      (ofLink X L zeroLink).1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall) ∧
      (ofLink X L inftyLink).1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall) ∧
      (ofLink X L curlLink).1.1 \ φ '' standardBall =
        (ofLink X L zeroLink).1.1 \ φ '' standardBall ∧
      (ofLink X L curlLink).1.1 \ φ '' standardBall =
        (ofLink X L inftyLink).1.1 \ φ '' standardBall ∧
      (ofLink X L curlLink).1.2 = (ofLink X L zeroLink).1.2 ∧
      (ofLink X L curlLink).1.2 = (ofLink X L inftyLink).1.2 := by
  have hπ := isLatticeCover_planeCover
  refine ⟨planeCover, isOrientedBall_planeCover,
    ⟨1, 0, fun _ p => planeCover (curlBand p), fun j => j.elim0,
      isTangleParam_of_isBandFamily (hπ.isBandFamily isBandFamilyMod_curlBand) _, ?_,
      Or.inl ⟨0, 0, 1 / 384, 1, by norm_num, by simp, fun t ht s _ =>
        congrArg planeCover (curlBand_over ht s)⟩,
      Or.inl ⟨0, 1 / 2, 1 / 384, 1, by norm_num, by simp, fun t ht s _ =>
        (hπ.2.2.2 _ _).2 (curlBand_under ht s)⟩⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [bandSystemSet_fin_zero_right]
    exact (bandSet_comp planeCover _).symm
  · show planeCover '' bandSet (fun _ : Fin 1 => curlBand) ∩ planeCover '' standardBall = _
    rw [hπ.image_inter_image]
    exact congrArg (fun S => planeCover '' S)
      (Set.ext fun p => and_congr_left fun hp => mem_saturation_curlBand_iff_of_mem hp)
  · show planeCover '' bandSet zeroRibbons ∩ planeCover '' standardBall = _
    rw [hπ.image_inter_image]
    exact congrArg (fun S => planeCover '' S)
      (Set.ext fun p => and_congr_left fun hp => mem_saturation_zeroRibbons_iff_of_mem hp)
  · show planeCover '' bandSet (fun _ : Fin 1 => inftyRibbon) ∩ planeCover '' standardBall = _
    rw [hπ.image_inter_image]
    exact congrArg (fun S => planeCover '' S)
      (Set.ext fun p => and_congr_left fun hp => mem_saturation_inftyRibbon_iff_of_mem hp)
  · exact hπ.image_diff_image_eq
      (Set.ext fun p => and_congr_left fun hp => mem_saturation_curlBand_iff_zeroRibbons hp)
  · exact hπ.image_diff_image_eq
      (Set.ext fun p => and_congr_left fun hp => mem_saturation_curlBand_iff_inftyRibbon hp)

/-- The flat annulus between the circles of radii `1` and `2` is a trivial loop of the thickened
plane. -/
theorem loop_annulus :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      Disjoint (φ '' standardBall) (emptyTangle X L).1.1 ∧
      (ofLink X L (splitLink annulusLink)).1.1 =
        (emptyTangle X L).1.1 ∪ φ '' standardAnnulus ∧
      (ofLink X L (splitLink annulusLink)).1.2 = (emptyTangle X L).1.2 := by
  refine ⟨split, isOrientedBall_splitEuclidean, ?_, ?_, rfl⟩
  · show Disjoint _ (∅ : Set _)
    exact disjoint_empty _
  · show (splitLink annulusLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = ∅ ∪ _
    rw [coe_splitLink, coe_annulusLink, empty_union]

/-- The flat annulus between the circles of radii `5` and `10` is a trivial loop of the thickened
plane. -/
theorem loop_bigAnnulus :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      Disjoint (φ '' standardBall) (emptyTangle X L).1.1 ∧
      (ofLink X L (splitLink bigAnnulus)).1.1 =
        (emptyTangle X L).1.1 ∪ φ '' standardAnnulus ∧
      (ofLink X L (splitLink bigAnnulus)).1.2 = (emptyTangle X L).1.2 := by
  refine ⟨fun p => split (0 + (5 : ℝ) • p),
    isOrientedBall_splitEuclidean.comp_affine_of_injective injective_split 0 (by norm_num),
    ?_, ?_, rfl⟩
  · show Disjoint _ (∅ : Set _)
    exact disjoint_empty _
  · show (splitLink bigAnnulus : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = ∅ ∪ _
    rw [coe_splitLink, coe_bigAnnulus, empty_union,
      ← image_image split (fun p : EuclideanSpace ℝ (Fin 3) => 0 + (5 : ℝ) • p),
      image_smul_standardAnnulus (by norm_num)]
    norm_num

/-- The two flat annuli around the axis are the larger one together with a trivial loop. -/
theorem loop_twoAnnuli :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      Disjoint (φ '' standardBall) (ofLink X L (splitLink bigAnnulus)).1.1 ∧
      (ofLink X L (splitLink twoAnnuli)).1.1 =
        (ofLink X L (splitLink bigAnnulus)).1.1 ∪ φ '' standardAnnulus ∧
      (ofLink X L (splitLink twoAnnuli)).1.2 = (ofLink X L (splitLink bigAnnulus)).1.2 := by
  refine ⟨split, isOrientedBall_splitEuclidean, ?_, ?_, rfl⟩
  · show Disjoint _ (splitLink bigAnnulus : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
    rw [coe_splitLink, coe_bigAnnulus, disjoint_image_iff injective_split, Set.disjoint_left]
    rintro p hp ⟨-, h, -⟩
    have h0 := abs_le.1 (hp 0)
    have h1 := abs_le.1 (hp 1)
    nlinarith
  · show (splitLink twoAnnuli : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (splitLink bigAnnulus : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∪ _
    rw [coe_splitLink, coe_splitLink, coe_bigAnnulus, coe_twoAnnuli, image_union,
      standardAnnulus_eq_flatAnnulus]

/-- The flat round annulus about the centre of the ring is a trivial loop of the thickened
plane. -/
theorem loop_roundRing :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      Disjoint (φ '' standardBall) (emptyTangle X L).1.1 ∧
      (ofLink X L (splitLink roundRing)).1.1 =
        (emptyTangle X L).1.1 ∪ φ '' standardAnnulus ∧
      (ofLink X L (splitLink roundRing)).1.2 = (emptyTangle X L).1.2 := by
  refine ⟨fun p => planeCover (ringCentre + (4 : ℝ) • p),
    isLatticeCover_planeCover.isOrientedBall preserves_planeCover ringCentre (by norm_num)
      (lattice_coord_lt (by norm_num)), ?_, ?_, rfl⟩
  · show Disjoint _ (∅ : Set _)
    exact disjoint_empty _
  · show (splitLink roundRing : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = ∅ ∪ _
    rw [coe_splitLink, coe_roundRing, empty_union, image_split_cover,
      ← image_image planeCover (fun p : EuclideanSpace ℝ (Fin 3) => ringCentre + (4 : ℝ) • p)]

end Tangles

/-- **The framing relation for tangles, in terms of the two relations.**  For every small enough
`w > 0` the ribbon of half-width `w` along the circle of radius `2` whose direction makes one full
right-handed turn about the circle, and the flat annulus between the circles of radii `1` and
`2`, are tangles `K` and `O` without ends of the thickened plane such that every function `f` on
isotopy classes of tangles which satisfies the skein relation `T₊ = A T₀ + A⁻¹ T∞` for skein
triples of vertical ribbons and the relation `T ⊔ O = -(A² + A⁻²) T` for trivial loops, both
written out in terms of oriented coordinate balls, takes the values `f K = -A³ f O`.  The twisted
ribbon is isotopic to an upright curl with one crossing, whose two smoothings are two concentric
circles and one circle. -/
theorem exists_twist_relation.{u, v} (X : Set (EuclideanSpace ℝ (Fin 2))) (L : Type*) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K O : StatedTangle (𝓡 2) X L,
        K.1.1 = split '' twistRibbon w ∧ O.1.1 = split '' standardAnnulus ∧
        (K.1.2 = fun _ => ∅) ∧ (O.1.2 = fun _ => ∅) ∧
        ∀ {R : Type u} [CommRing R] (A : Rˣ) {M : Type v} [AddCommGroup M] [Module R M]
          (f : StatedTangle.Class (𝓡 2) X L → M),
          (∀ Tp T0 Ti : StatedTangle (𝓡 2) X L,
            (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
              IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
              (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
                (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
                IsTangleParam (𝓡 2) X c a ∧ Tp.1.1 = bandSystemSet c a ∧
                (IsCrossStrip c φ (fun p : ℝ × ℝ =>
                    (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
                  IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
                    (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
                (IsCrossStrip c φ (fun p : ℝ × ℝ =>
                    (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
                  IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
                    (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
              Tp.1.1 ∩ φ '' standardBall =
                φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
                  {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
                    standardBall) ∧
              T0.1.1 ∩ φ '' standardBall =
                φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩
                  standardBall) ∧
              Ti.1.1 ∩ φ '' standardBall =
                φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩
                  standardBall) ∧
              Tp.1.1 \ φ '' standardBall = T0.1.1 \ φ '' standardBall ∧
              Tp.1.1 \ φ '' standardBall = Ti.1.1 \ φ '' standardBall ∧
              Tp.1.2 = T0.1.2 ∧ Tp.1.2 = Ti.1.2) →
            f (Quot.mk _ Tp) = (A : R) • f (Quot.mk _ T0) + ((A⁻¹ : Rˣ) : R) • f (Quot.mk _ Ti)) →
          (∀ T T' : StatedTangle (𝓡 2) X L,
            (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
              IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
              Disjoint (φ '' standardBall) T.1.1 ∧
              T'.1.1 = T.1.1 ∪ φ '' standardAnnulus ∧ T'.1.2 = T.1.2) →
            f (Quot.mk _ T') =
              -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f (Quot.mk _ T))) →
          f (Quot.mk _ K) = -((A : R) ^ 3 • f (Quot.mk _ O)) := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_isotopic_curlLink
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨K, hK, hiso⟩ := H w hw hwε
  refine ⟨ofLink X L (splitLink K), ofLink X L (splitLink annulusLink), ?_, ?_, rfl, rfl, ?_⟩
  · show (splitLink K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = _
    rw [coe_splitLink, hK]
  · show (splitLink annulusLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = _
    rw [coe_splitLink, coe_annulusLink]
  · intro R _ A M _ _ f hT hL
    have e1 : f (Quot.mk _ (ofLink X L (splitLink K))) = f (Quot.mk _ (ofLink X L curlLink)) :=
      congrArg f (class_ofLink_eq X L hiso)
    have e2 := hT _ _ _ (curl_triple X L)
    have e3 : f (Quot.mk _ (ofLink X L zeroLink)) =
        f (Quot.mk _ (ofLink X L (splitLink twoAnnuli))) :=
      congrArg f (class_ofLink_eq X L isotopic_zeroLink)
    have e4 : f (Quot.mk _ (ofLink X L inftyLink)) =
        f (Quot.mk _ (ofLink X L (splitLink roundRing))) :=
      congrArg f (class_ofLink_eq X L isotopic_inftyLink)
    have e5 := hL _ _ (loop_twoAnnuli X L)
    have e6 := hL _ _ (loop_bigAnnulus X L)
    have e7 := hL _ _ (loop_roundRing X L)
    have e8 := hL _ _ (loop_annulus X L)
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
    have key : (A : R) * (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) -
        ((A⁻¹ : Rˣ) : R) * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) =
        (A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
      linear_combination (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A⁻¹ : Rˣ) : R)) * hab
    simp only [smul_neg, neg_neg, smul_smul]
    rw [← sub_eq_add_neg, ← sub_smul, key]

end RibbonCurl

end Skein
