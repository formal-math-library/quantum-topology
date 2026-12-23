import Canon.Lemmas.Skein.GridBands

/-!
# Moves of bands along the square grid

This file identifies the sets swept out by the bands of `Canon.Lemmas.Skein.GridBands` in `ℝ³`
and joins them by isotopies: the two vertical bands over the coordinate axes, one above the
other, move to the flat bands which cross at the integer points with a hill and a dip, and the
flat staircase band moves to the vertical band over a diagonal.  Everything is transported to a
3-manifold covered by `ℝ³` with deck group `ℤ² × 0`.

## Main results

* `Skein.bandSet_crossBands_zero`, `Skein.bandSet_stairBand_vertical`,
  `Skein.bandSet_stairBand_flat`: the sets swept out by the bands at the ends of the moves.
* `Skein.saturation_crossBands`, `Skein.saturation_stairBand`: the lattice translates of the flat
  bands, in terms of the distances to the nearest integers.
* `Skein.IsLatticeCover.bandIsotopic_crossBands`, `Skein.IsLatticeCover.bandIsotopic_stairBand`:
  the moves as isotopies of framed links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set swept out by a family consisting of one band. -/
theorem bandSet_single {X : Type*} (f : ℝ × ℝ → X) :
    bandSet ![f] = {x | ∃ s t : ℝ, |t| ≤ 1 ∧ f (s, t) = x} := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, h⟩
    fin_cases i
    exact ⟨s, t, ht, h⟩
  · rintro ⟨s, t, ht, h⟩
    exact ⟨0, s, t, ht, h⟩

/-- The set swept out by a family of two bands. -/
theorem bandSet_pair {X : Type*} (f g : ℝ × ℝ → X) :
    bandSet ![f, g] = {x | ∃ s t : ℝ, |t| ≤ 1 ∧ f (s, t) = x} ∪
      {x | ∃ s t : ℝ, |t| ≤ 1 ∧ g (s, t) = x} := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, h⟩
    fin_cases i
    · exact Or.inl ⟨s, t, ht, h⟩
    · exact Or.inr ⟨s, t, ht, h⟩
  · rintro (⟨s, t, ht, h⟩ | ⟨s, t, ht, h⟩)
    · exact ⟨0, s, t, ht, h⟩
    · exact ⟨1, s, t, ht, h⟩

/-- A point of `ℝ³` is given by its three coordinates. -/
theorem vec3_eq_iff {a b c : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    !₂[a, b, c] = q ↔ a = q 0 ∧ b = q 1 ∧ c = q 2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- A real number `x` with `|x| ≤ r` is `t r` for some `t` with `|t| ≤ 1`. -/
theorem exists_mul_eq_of_abs_le {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    ∃ t : ℝ, |t| ≤ 1 ∧ t * r = x := by
  refine ⟨x / r, ?_, div_mul_cancel₀ x hr.ne'⟩
  rw [abs_div, abs_of_pos hr, div_le_one hr]
  exact hx

/-- The band along the first axis with vertical cross-sections sweeps out the vertical strip over
the axis between the heights `m - r` and `m + r`. -/
theorem overBand_vertical_set (l : ℝ) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    {x | ∃ s t : ℝ, |t| ≤ 1 ∧ overBand l 0 r m 0 (s, t) = x} =
      {q | q 1 = 0 ∧ q 2 ∈ Icc (m - r) (m + r)} := by
  ext q
  simp only [mem_ofPred_eq, overBand, vec3_eq_iff, mem_Icc]
  constructor
  · rintro ⟨s, t, ht, -, h1, h2⟩
    have h3 := abs_le.1 ht
    refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hr (x := q 2 - m)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨q 0, t, ht, rfl, by linarith, by linarith⟩

/-- The band along the second axis with vertical cross-sections sweeps out the vertical strip
over the axis between the heights `m - r` and `m + r`. -/
theorem underBand_vertical_set (l : ℝ) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    {x | ∃ s t : ℝ, |t| ≤ 1 ∧ underBand l 0 r m 0 (s, t) = x} =
      {q | q 0 = 0 ∧ q 2 ∈ Icc (m - r) (m + r)} := by
  ext q
  simp only [mem_ofPred_eq, underBand, vec3_eq_iff, mem_Icc]
  constructor
  · rintro ⟨s, t, ht, h1, -, h2⟩
    have h3 := abs_le.1 ht
    refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hr (x := q 2 - m)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨q 1, t, ht, by linarith, rfl, by linarith⟩

/-- The two vertical bands over the coordinate axes sweep out the two vertical strips. -/
theorem bandSet_crossBands_zero (l : ℝ) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    bandSet ![overBand l 0 ((b - a) / 2) ((a + b) / 2) 0,
      underBand l 0 ((d - c) / 2) ((c + d) / 2) 0] =
      {q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d} := by
  rw [bandSet_pair, overBand_vertical_set l (by linarith), underBand_vertical_set l (by linarith)]
  have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  have h3 : (c + d) / 2 - (d - c) / 2 = c := by ring
  have h4 : (c + d) / 2 + (d - c) / 2 = d := by ring
  rw [h1, h2, h3, h4]

/-- The staircase band with straight centre line and vertical cross-sections sweeps out the
vertical strip over the diagonal `q 0 = ε q 1` between the heights `a` and `b`. -/
theorem bandSet_stairBand_vertical (ε l : ℝ) {a b : ℝ} (hab : a < b) :
    bandSet ![stairBand ε l 0 0 ((b - a) / 2) ((a + b) / 2)] =
      {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc a b} := by
  rw [bandSet_single]
  ext q
  simp only [mem_ofPred_eq, stairBand, vec3_eq_iff, mem_Icc]
  constructor
  · rintro ⟨s, t, ht, h0, h1, h2⟩
    have h3 := abs_le.1 ht
    refine ⟨?_, ?_, ?_⟩
    · rw [← h0, ← h1]
      ring
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le (r := (b - a) / 2) (by linarith)
      (x := q 2 - (a + b) / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨q 1, t, ht, ?_, ?_, by linarith⟩
    · rw [h1]
      ring
    · ring

/-- The flat staircase band sweeps out the strip of half-width `l / 2` around the smoothed
staircase, in the diagonal coordinates `q 1 + ε q 0` and `q 1 - ε q 0`. -/
theorem bandSet_stairBand_flat {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l) :
    bandSet ![stairBand ε l 1 (l / 2) 0 0] =
      {q | q 2 = 0 ∧ |q 1 - ε * q 0 - triWave l (q 1 + ε * q 0)| ≤ l / 2} := by
  have hεε : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  rw [bandSet_single]
  ext q
  simp only [mem_ofPred_eq, stairBand, vec3_eq_iff]
  constructor
  · rintro ⟨s, t, ht, h0, h1, h2⟩
    have h4 : ε * q 0 = (2 * s - (1 * triWave l (2 * s) + t * (l / 2))) / 2 := by
      rw [← h0, ← mul_assoc, hεε, one_mul]
    have h5 : q 1 + ε * q 0 = 2 * s := by
      rw [h4, ← h1]
      ring
    refine ⟨by linarith, ?_⟩
    rw [h5, h4, ← h1]
    have h6 : (2 * s + (1 * triWave l (2 * s) + t * (l / 2))) / 2 -
        (2 * s - (1 * triWave l (2 * s) + t * (l / 2))) / 2 - triWave l (2 * s) = t * (l / 2) := by
      ring
    rw [h6, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < l / 2)]
    nlinarith [abs_nonneg t]
  · rintro ⟨h2, h3⟩
    obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le (r := l / 2) (by linarith) h3
    have h7 : 2 * ((q 1 + ε * q 0) / 2) = q 1 + ε * q 0 := by ring
    refine ⟨(q 1 + ε * q 0) / 2, t, ht, ?_, ?_, by linarith⟩
    · rw [h7, htr]
      have : ε * ((q 1 + ε * q 0 - (1 * triWave l (q 1 + ε * q 0) +
          (q 1 - ε * q 0 - triWave l (q 1 + ε * q 0)))) / 2) = ε * ε * q 0 := by ring
      rw [this, hεε, one_mul]
    · rw [h7, htr]
      ring

/-- A point of `ℝ³` lies in the saturation of a set under the lattice `ℤ² × 0` exactly when some
translate of it by integers in the first two coordinates lies in the set. -/
theorem mem_saturation_gridLattice {S : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ saturation gridLattice S ↔ ∃ a b : ℤ, !₂[q 0 + a, q 1 + b, q 2] ∈ S := by
  constructor
  · rintro ⟨γ, ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩, h⟩
    refine ⟨a, b, ?_⟩
    have : !₂[q 0 + a, q 1 + b, q 2] = q + γ := by
      rw [vec3_eq_iff]
      simp [ha, hb, h2]
    rwa [this]
  · rintro ⟨a, b, h⟩
    refine ⟨!₂[(a : ℝ), (b : ℝ), 0], ⟨⟨a, by simp⟩, ⟨b, by simp⟩, by simp⟩, ?_⟩
    have : q + !₂[(a : ℝ), (b : ℝ), 0] = !₂[q 0 + a, q 1 + b, q 2] := by
      rw [eq_comm, vec3_eq_iff]
      simp
    rwa [this]

/-- The lattice translates of the two flat bands crossing at the integer points: the points
within `l / 4` of a line `q 1 ∈ ℤ`, at the height of the train of hills in the first coordinate,
and the points within `l / 4` of a line `q 0 ∈ ℤ`, at the depth of the train of hills in the
second coordinate. -/
theorem saturation_crossBands {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    saturation gridLattice (bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1]) =
      {q : EuclideanSpace ℝ (Fin 3) |
        (|q 1 - round (q 1)| ≤ l / 4 ∧ q 2 = l * hillWave l (q 0)) ∨
          (|q 0 - round (q 0)| ≤ l / 4 ∧ q 2 = -(l * hillWave l (q 1)))} := by
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  ext q
  rw [mem_saturation_gridLattice]
  simp only [bandSet_pair, mem_union, mem_ofPred_eq, overBand, underBand, vec3_eq_iff]
  constructor
  · rintro ⟨a, b, ⟨s, t, ht, h0, h1, h2⟩ | ⟨s, t, ht, h0, h1, h2⟩⟩
    · left
      have h0' : s = q 0 + a := by simpa using h0
      have h1' : t * (l / 4) = q 1 + b := by simpa using h1
      have h2' : 0 + t * 0 + 1 * (l * hillWave l s) = q 2 := by simpa using h2
      have h3 : |q 1 - ((-b : ℤ) : ℝ)| ≤ l / 4 := by
        push_cast
        rw [show q 1 - -(b : ℝ) = t * (l / 4) by linarith, abs_mul, abs_of_pos hl4]
        nlinarith [abs_nonneg t]
      have h4 : round (q 1) = -b := round_eq_of_abs_sub_lt (lt_of_le_of_lt h3 (by linarith))
      refine ⟨by rw [h4]; exact h3, ?_⟩
      rw [← h2', h0', hillWave_add_int]
      ring
    · right
      have h0' : t * (l / 4) = q 0 + a := by simpa using h0
      have h1' : s = q 1 + b := by simpa using h1
      have h2' : 0 + t * 0 - 1 * (l * hillWave l s) = q 2 := by simpa using h2
      have h3 : |q 0 - ((-a : ℤ) : ℝ)| ≤ l / 4 := by
        push_cast
        rw [show q 0 - -(a : ℝ) = t * (l / 4) by linarith, abs_mul, abs_of_pos hl4]
        nlinarith [abs_nonneg t]
      have h4 : round (q 0) = -a := round_eq_of_abs_sub_lt (lt_of_le_of_lt h3 (by linarith))
      refine ⟨by rw [h4]; exact h3, ?_⟩
      rw [← h2', h1', hillWave_add_int]
      ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hl4 h1
      refine ⟨0, -round (q 1), Or.inl ⟨q 0, t, ht, ?_, ?_, ?_⟩⟩
      · simp
      · simp only [htr]
        simp
        ring
      · simp only [h2]
        simp
    · obtain ⟨t, ht, htr⟩ := exists_mul_eq_of_abs_le hl4 h1
      refine ⟨-round (q 0), 0, Or.inr ⟨q 1, t, ht, ?_, ?_, ?_⟩⟩
      · simp only [htr]
        simp
        ring
      · simp
      · simp only [h2]
        simp

/-- The arithmetic behind the lattice translates of the flat staircase band.  For diagonal
coordinates `P`, `Q` of a point of the unit square centred at the origin, some translate by
integers `n₁`, `n₂` of the same parity lies in the strip around the smoothed triangle wave
exactly when the point lies in the strip around the two rounded corners at the origin. -/
theorem stairBand_saturation_core {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) {P Q : ℝ}
    (hPQ : |P| + |Q| ≤ 1) :
    (∃ n₁ n₂ b : ℤ, n₁ + n₂ = 2 * b ∧ |Q + n₂ - triWave l (P + n₁)| ≤ l / 2) ↔
      |(|Q|) - corner l P| ≤ l / 2 := by
  have hl4 : l ≤ 1 / 4 := by linarith
  have hl23 : l ≤ 2 / 3 := by linarith
  have hT := triWave_mem hl hl4 P
  have hQ1 : |Q| ≤ 1 := by linarith [abs_nonneg P]
  have hQ := abs_le.1 hQ1
  constructor
  · rintro ⟨n₁, n₂, b, hb, h⟩
    have hQT : |(|Q|) - triWave l P| ≤ l / 2 := by
      rcases Int.even_or_odd' n₁ with ⟨k, hk | hk⟩
      · have h1 : triWave l (P + n₁) = triWave l P := by
          rw [hk]
          push_cast
          exact triWave_add_two_mul_int l P k
        rw [h1] at h
        have h2 := abs_le.1 h
        have hn : n₂ = 0 := by
          have h3 : n₂ = 2 * (b - k) := by omega
          have h4 : b - k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h5 | h5
            · have h6 : ((b - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k : ℤ) : ℝ) := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2, h2.1, h2.2]
            · have h6 : (1 : ℝ) ≤ ((b - k : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k : ℤ) : ℝ) := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2, h2.1, h2.2]
          rw [h3, h4]
          simp
        rw [hn] at h2
        push_cast at h2
        have hQ0 : 0 ≤ Q := by linarith [hT.1, h2.1]
        rw [abs_of_nonneg hQ0]
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · have h1 : triWave l (P + n₁) = 1 - triWave l P := by
          rw [hk]
          push_cast
          rw [show P + (2 * (k : ℝ) + 1) = P + 1 + 2 * (k : ℝ) by ring, triWave_add_two_mul_int,
            triWave_add_one hl hl4]
        rw [h1] at h
        have h2 := abs_le.1 h
        have hn : n₂ = 1 := by
          have h3 : n₂ = 2 * (b - k - 1) + 1 := by omega
          have h4 : b - k - 1 = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h5 | h5
            · have h6 : ((b - k - 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k - 1 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2, h2.1, h2.2]
            · have h6 : (1 : ℝ) ≤ ((b - k - 1 : ℤ) : ℝ) := by
                exact_mod_cast Int.add_one_le_of_lt h5
              have h7 : (n₂ : ℝ) = 2 * ((b - k - 1 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
              linarith [hT.1, hT.2, hQ.1, hQ.2, h2.1, h2.2]
          rw [h3, h4]
          simp
        rw [hn] at h2
        push_cast at h2
        have hQ0 : Q ≤ 0 := by linarith [hT.1, h2.2]
        rw [abs_of_nonpos hQ0]
        exact abs_le.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hnear : |P| ≤ 1 - 3 / 2 * l → triWave l P = corner l P := by
      intro hP
      have h1 := triWave_near_even hl hl23 0 (U := P) (by simpa using hP)
      simpa using h1
    by_cases hP : |P| ≤ 1 - 3 / 2 * l
    · rwa [hnear hP] at hQT
    · exfalso
      rw [not_le] at hP
      have hQT' := abs_le.1 hQT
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
      linarith [hQT'.1]
  · intro h
    have h' := abs_le.1 h
    have hP : |P| ≤ 1 - 3 / 2 * l := by
      by_contra hP
      rw [not_le] at hP
      have := abs_le_corner hl P
      linarith [h'.1]
    have hTc : triWave l P = corner l P := by
      have h1 := triWave_near_even hl hl23 0 (U := P) (by simpa using hP)
      simpa using h1
    rcases le_or_gt 0 Q with h0 | h0
    · refine ⟨0, 0, 0, by ring, ?_⟩
      rw [abs_of_nonneg h0] at h
      simpa [hTc] using h
    · refine ⟨1, 1, 1, by ring, ?_⟩
      rw [abs_of_neg h0] at h'
      push_cast
      rw [triWave_add_one hl hl4, hTc]
      exact abs_le.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩

/-- The lattice translates of the flat staircase band of slope `(ε, 1)`: in terms of the offsets
`X = q 0 - round (q 0)` and `Y = q 1 - round (q 1)` from the nearest integer point, the points at
height `0` with `||Y - ε X| - corner l (Y + ε X)| ≤ l / 2`, a pair of rounded corners of
half-width `l / 2` at every integer point. -/
theorem saturation_stairBand {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 6) :
    saturation gridLattice (bandSet ![stairBand ε l 1 (l / 2) 0 0]) =
      {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0 ∧
        |(|(q 1 - round (q 1)) - ε * (q 0 - round (q 0))|) -
          corner l ((q 1 - round (q 1)) + ε * (q 0 - round (q 0)))| ≤ l / 2} := by
  ext q
  rw [mem_saturation_gridLattice, bandSet_stairBand_flat hε hl]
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
  rw [← stairBand_saturation_core hl hl' hPQ]
  constructor
  · rintro ⟨a, b, h2, h⟩
    refine ⟨h2, ?_⟩
    rcases hε with hε | hε
    · refine ⟨(b + round (q 1)) + (a + round (q 0)), (b + round (q 1)) - (a + round (q 0)),
        b + round (q 1), by ring, ?_⟩
      rw [hε] at h ⊢
      push_cast
      convert h using 3 <;> ring_nf
    · refine ⟨(b + round (q 1)) - (a + round (q 0)), (b + round (q 1)) + (a + round (q 0)),
        b + round (q 1), by ring, ?_⟩
      rw [hε] at h ⊢
      push_cast
      convert h using 3 <;> ring_nf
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
      convert h using 3 <;> ring_nf
    · refine ⟨b - n₁ - round (q 0), b - round (q 1), h2, ?_⟩
      rw [hε] at h ⊢
      push_cast
      rw [hb'] at h
      convert h using 3 <;> ring_nf

/-- **Vertical bands to a crossing.**  In a manifold covered by `ℝ³` with deck group `ℤ² × 0`,
the framed link made of the vertical band over the first axis between the heights `a` and `b`
and the vertical band over the second axis between the lower heights `c` and `d` is isotopic to
the framed link of the two flat bands along the axes which cross at the integer points, the
first passing over a hill and the second under a dip. -/
theorem IsLatticeCover.bandIsotopic_crossBands {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hda : d < a) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL' : (L' : Set M) =
      π '' bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1]) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic (F := fun u => ![overBand l (u * (l / 4)) ((1 - u) * ((b - a) / 2))
    ((1 - u) * ((a + b) / 2)) u, underBand l (u * (l / 4)) ((1 - u) * ((d - c) / 2))
    ((1 - u) * ((c + d) / 2)) u]) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => overBand l (p.1 * (l / 4))
        ((1 - p.1) * ((b - a) / 2)) ((1 - p.1) * ((a + b) / 2)) p.1 p.2
      exact contDiff_overBand_family hl hl' (contDiff_fst.mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_snd
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => underBand l (p.1 * (l / 4))
        ((1 - p.1) * ((d - c) / 2)) ((1 - p.1) * ((c + d) / 2)) p.1 p.2
      exact contDiff_underBand_family hl hl' (contDiff_fst.mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_snd
  · rintro u ⟨hu0, hu1⟩
    have hw : |u * (l / 4)| < 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have h1u : 0 ≤ 1 - u := by linarith
    have hr₁ : |(1 - u) * ((b - a) / 2)| = (1 - u) * ((b - a) / 2) :=
      abs_of_nonneg (mul_nonneg h1u (by linarith))
    have hr₂ : |(1 - u) * ((d - c) / 2)| = (1 - u) * ((d - c) / 2) :=
      abs_of_nonneg (mul_nonneg h1u (by linarith))
    refine isBandFamilyMod_crossBands hl hl' hw hw ?_ ?_ hu0 hu0 ?_ ?_
    · by_cases h0 : u = 0
      · right
        rw [h0]
        simp only [sub_zero, one_mul]
        linarith
      · left
        exact mul_ne_zero h0 (by linarith)
    · by_cases h0 : u = 0
      · right
        rw [h0]
        simp only [sub_zero, one_mul]
        linarith
      · left
        exact mul_ne_zero h0 (by linarith)
    · rw [hr₁, hr₂]
      nlinarith
    · by_cases h1 : u = 1
      · right
        left
        rw [h1, one_mul, abs_of_pos (by linarith)]
        exact ⟨one_pos, by linarith⟩
      · left
        have h1u' : 0 < 1 - u := by
          rcases hu1.lt_or_eq with h | h
          · linarith
          · exact absurd h h1
        rw [hr₁, hr₂]
        nlinarith
  · rw [hL, ← bandSet_crossBands_zero l hab hcd]
    simp
  · rw [hL']
    simp

/-- **A flat staircase to a vertical band.**  In a manifold covered by `ℝ³` with deck group
`ℤ² × 0`, the framed link of the flat staircase band of slope `(ε, 1)` is isotopic to the framed
link of the vertical band over the straight line `q 0 = ε q 1`, between any two heights
`a < b`. -/
theorem IsLatticeCover.bandIsotopic_stairBand {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 4) {a b : ℝ} (hab : a < b) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet ![stairBand ε l 1 (l / 2) 0 0])
    (hL' : (L' : Set M) = π '' {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc a b}) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic (F := fun u => ![stairBand ε l (1 - u) ((1 - u) * (l / 2))
    (u * ((b - a) / 2)) (u * ((a + b) / 2))]) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairBand ε l (1 - p.1) ((1 - p.1) * (l / 2))
      (p.1 * ((b - a) / 2)) (p.1 * ((a + b) / 2)) p.2
    exact contDiff_stairBand_family hl (by linarith) ε (contDiff_const.sub contDiff_fst)
      ((contDiff_const.sub contDiff_fst).mul contDiff_const) (contDiff_fst.mul contDiff_const)
      (contDiff_fst.mul contDiff_const) contDiff_snd
  · rintro u ⟨hu0, hu1⟩
    have h1u : 0 ≤ 1 - u := by linarith
    refine isBandFamilyMod_stairBand hε hl hl' ?_ ?_ ?_
    · rw [abs_of_nonneg h1u]
      linarith
    · rw [abs_of_nonneg (mul_nonneg h1u (by linarith))]
      nlinarith
    · by_cases h1 : u = 1
      · right
        rw [h1, one_mul]
        linarith
      · left
        have h1u' : 0 < 1 - u := by
          rcases hu1.lt_or_eq with h | h
          · linarith
          · exact absurd h h1
        exact mul_ne_zero h1u'.ne' (by linarith)
  · rw [hL]
    simp
  · rw [hL', ← bandSet_stairBand_vertical ε l hab]
    simp

end Skein
