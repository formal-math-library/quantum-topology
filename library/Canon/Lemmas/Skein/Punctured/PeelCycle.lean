/-
Curves in normal position with corner arcs of both kinds run round a lattice point.
-/
import Canon.Lemmas.Skein.Punctured.PeelArcs
import Canon.Lemmas.Skein.Punctured.PeelSystem

/-!
# Curves in normal position with corner arcs of both kinds run round a lattice point

The chords of the arcs of a curve in normal position, translated
into the unit square, form a chord system (`Skein.Punctured.IsNormal.isChordSystem`).  If the
curve has corner arcs of both kinds, the system has a chord at each of the four corners
(`Skein.Punctured.IsNormal.exists_isCornerChord`), so it consists of four chords which follow
each other round the corners (`Skein.Punctured.IsChordSystem.exists_round`): the four arcs of
the curve lie in the four unit squares at one lattice point.

## Main results

* `Skein.Punctured.IsNormal.exists_round`: a curve in normal position with corner arcs of both
  kinds has four wall points, on the four wall edges at one lattice point, and does not advance.
-/

noncomputable section

namespace Skein.Punctured

open Set

/-- A point of an open side of the unit square on a horizontal side has its abscissa strictly
between `0` and `1`. -/
theorem IsSidePoint.fst_mem {p : ℝ × ℝ} (h : IsSidePoint p) (h2 : p.2 = 0 ∨ p.2 = 1) :
    0 < p.1 ∧ p.1 < 1 := by
  rcases h with ⟨-, h3, h4⟩ | ⟨-, h3⟩
  · rcases h2 with h2 | h2 <;> linarith
  · exact h3

/-- A point of an open side of the unit square on a vertical side has its ordinate strictly
between `0` and `1`. -/
theorem IsSidePoint.snd_mem {p : ℝ × ℝ} (h : IsSidePoint p) (h1 : p.1 = 0 ∨ p.1 = 1) :
    0 < p.2 ∧ p.2 < 1 := by
  rcases h with ⟨-, h3⟩ | ⟨-, h3, h4⟩
  · exact h3
  · rcases h1 with h1 | h1 <;> linarith

/-- An integer vector whose coordinates are less than `1` in absolute value vanishes. -/
theorem eq_zero_of_abs_lt_one {w : ℤ × ℤ} (h1 : -1 < (w.1 : ℝ)) (h1' : (w.1 : ℝ) < 1)
    (h2 : -1 < (w.2 : ℝ)) (h2' : (w.2 : ℝ) < 1) : w = 0 := by
  have e1 : -1 < w.1 := by exact_mod_cast h1
  have e1' : w.1 < 1 := by exact_mod_cast h1'
  have e2 : -1 < w.2 := by exact_mod_cast h2
  have e2' : w.2 < 1 := by exact_mod_cast h2'
  exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)

/-- **Four chords round the corners, seen in the plane.**  Let the chords of a chord system of
period `4` be the translates, by the vectors `M k`, of the segments between the consecutive
points `P k` and `P (k + 1)`, and let four consecutive chords cut off the four corners of the
unit square one after the other, in one of the two directions.  Then `P (K + 4) - P K` is not a
nonzero integer vector, and four consecutive points lie on the four wall edges at the point
`M K`, which they meet in the counterclockwise (`σ = 1`) or in the clockwise (`σ = -1`) order,
starting to the right of `M K`; the two points on the horizontal edges are at distance less
than `1`. -/
theorem IsChordSystem.exists_round_points {u v P M : ℤ → ℝ × ℝ} (hS : IsChordSystem 4 u v)
    (hu : ∀ k, P k = M k + u k) (hv : ∀ k, P (k + 1) = M k + v k) {w : ℤ × ℤ} {K : ℤ}
    (hw : P (K + 4) = P K + ((w.1 : ℝ), (w.2 : ℝ)))
    (hK : ((u K).1 = 0 ∧ (v K).2 = 0 ∧ (u (K + 1)).2 = 1 ∧ (v (K + 1)).1 = 0 ∧ (u (K + 2)).1 = 1 ∧
        (v (K + 2)).2 = 1 ∧ (u (K + 3)).2 = 0 ∧ (v (K + 3)).1 = 1 ∧ (v K).1 < (u (K + 3)).1) ∨
      ((u K).2 = 0 ∧ (v K).1 = 0 ∧ (u (K + 1)).1 = 1 ∧ (v (K + 1)).2 = 0 ∧ (u (K + 2)).2 = 1 ∧
        (v (K + 2)).1 = 1 ∧ (u (K + 3)).1 = 0 ∧ (v (K + 3)).2 = 1 ∧ (u K).1 < (v (K + 1)).1)) :
    w = 0 ∧ ∃ (k : ℤ) (σ r₀ r₁ r₂ r₃ : ℝ), (σ = 1 ∨ σ = -1) ∧
      0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧ r₁ < 1 ∧ r₃ < 1 ∧ r₀ + r₂ < 1 ∧
      P k = M K + (r₀, 0) ∧ P (k + 1) = M K + (0, σ * r₁) ∧
      P (k + 2) = M K + (-r₂, 0) ∧ P (k + 3) = M K + (0, -(σ * r₃)) := by
  have e2 : K + 1 + 1 = K + 2 := by ring
  have e3 : K + 2 + 1 = K + 3 := by ring
  have e4 : K + 3 + 1 = K + 4 := by ring
  -- the points, seen from the two chords which end there
  have A0 := hu K
  have B0 := hv K
  have A1 := hu (K + 1)
  have B1 := hv (K + 1)
  have A2 := hu (K + 2)
  have B2 := hv (K + 2)
  have A3 := hu (K + 3)
  have B3 := hv (K + 3)
  have C0 := hS.cross K
  have C1 := hS.cross (K + 1)
  have C2 := hS.cross (K + 2)
  rw [e2] at B1 C1
  rw [e3] at B2 C2
  rw [e4] at B3
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at A0 B0 A1 B1 A2 B2 A3 B3 hw
  obtain ⟨A0x, A0y⟩ := A0
  obtain ⟨B0x, B0y⟩ := B0
  obtain ⟨A1x, A1y⟩ := A1
  obtain ⟨B1x, B1y⟩ := B1
  obtain ⟨A2x, A2y⟩ := A2
  obtain ⟨B2x, B2y⟩ := B2
  obtain ⟨A3x, A3y⟩ := A3
  obtain ⟨B3x, B3y⟩ := B3
  obtain ⟨hwx, hwy⟩ := hw
  rcases hK with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ | ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
  · -- clockwise: north, east, south, west
    have D0 := C0.2.2.1 p2
    have D1 := C1.1 p4
    have D2 := C2.2.2.2 p6
    have s0 := (hS.side_start K).snd_mem (Or.inl p1)
    have s1 := (hS.side_end K).fst_mem (Or.inl p2)
    have s2 := (hS.side_end (K + 1)).snd_mem (Or.inl p4)
    have s3 := (hS.side_end (K + 2)).fst_mem (Or.inr p6)
    have s4 := (hS.side_end (K + 3)).snd_mem (Or.inr p8)
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at D0 D1 D2
    obtain ⟨D0x, D0y⟩ := D0
    obtain ⟨D1x, D1y⟩ := D1
    obtain ⟨D2x, D2y⟩ := D2
    refine ⟨eq_zero_of_abs_lt_one ?_ ?_ ?_ ?_, K + 1, -1, (v K).1, 1 - (v (K + 1)).2,
      1 - (v (K + 2)).1, (v (K + 3)).2, Or.inr rfl, s1.1, by linarith, by linarith,
      s4.1, by linarith, s4.2, by linarith, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · rw [e2]
      exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · rw [show K + 1 + 2 = K + 3 by ring]
      exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · rw [show K + 1 + 3 = K + 4 by ring]
      exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
  · -- counterclockwise: east, north, west, south
    have D0 := C0.1 p2
    have D1 := C1.2.2.1 p4
    have D2 := C2.2.1 p6
    have s0 := (hS.side_start K).fst_mem (Or.inl p1)
    have s1 := (hS.side_end K).snd_mem (Or.inl p2)
    have s2 := (hS.side_end (K + 1)).fst_mem (Or.inl p4)
    have s3 := (hS.side_end (K + 2)).snd_mem (Or.inr p6)
    have s4 := (hS.side_end (K + 3)).fst_mem (Or.inr p8)
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at D0 D1 D2
    obtain ⟨D0x, D0y⟩ := D0
    obtain ⟨D1x, D1y⟩ := D1
    obtain ⟨D2x, D2y⟩ := D2
    refine ⟨eq_zero_of_abs_lt_one ?_ ?_ ?_ ?_, K, 1, (u K).1, (v K).2, 1 - (v (K + 1)).1,
      1 - (v (K + 2)).2, Or.inl rfl, s0.1, s1.1, by linarith, by linarith, s1.2, by linarith,
      by linarith, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
    · exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)

/-- **Four arcs round a lattice point.**  Let `c` be in normal position with four wall points,
and let the chords of four consecutive arcs cut off the four corners of the unit square one
after the other, in one of the two directions.  Then `c` does not advance, and its four wall
points lie on the four wall edges at one lattice point `O`, which they meet in the
counterclockwise (`σ = 1`) or in the clockwise (`σ = -1`) order, starting to the right of `O`;
the two points on the horizontal edges are at distance less than `1`. -/
theorem IsNormal.exists_round_of_chords {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal 4 c w) {K : ℤ}
    (hK : ((chordStart 4 c K).1 = 0 ∧ (chordEnd 4 c K).2 = 0 ∧ (chordStart 4 c (K + 1)).2 = 1 ∧
        (chordEnd 4 c (K + 1)).1 = 0 ∧ (chordStart 4 c (K + 2)).1 = 1 ∧
        (chordEnd 4 c (K + 2)).2 = 1 ∧ (chordStart 4 c (K + 3)).2 = 0 ∧
        (chordEnd 4 c (K + 3)).1 = 1 ∧ (chordEnd 4 c K).1 < (chordStart 4 c (K + 3)).1) ∨
      ((chordStart 4 c K).2 = 0 ∧ (chordEnd 4 c K).1 = 0 ∧ (chordStart 4 c (K + 1)).1 = 1 ∧
        (chordEnd 4 c (K + 1)).2 = 0 ∧ (chordStart 4 c (K + 2)).2 = 1 ∧
        (chordEnd 4 c (K + 2)).1 = 1 ∧ (chordStart 4 c (K + 3)).1 = 0 ∧
        (chordEnd 4 c (K + 3)).2 = 1 ∧ (chordStart 4 c K).1 < (chordEnd 4 c (K + 1)).1)) :
    w = 0 ∧ ∃ (O : ℝ × ℝ) (k : ℤ) (σ r₀ r₁ r₂ r₃ : ℝ), O ∈ lattice ∧ (σ = 1 ∨ σ = -1) ∧
      0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧ r₁ < 1 ∧ r₃ < 1 ∧ r₀ + r₂ < 1 ∧
      c ((k : ℝ) / 4) = O + (r₀, 0) ∧ c (((k : ℝ) + 1) / 4) = O + (0, σ * r₁) ∧
      c (((k : ℝ) + 2) / 4) = O + (-r₂, 0) ∧ c (((k : ℝ) + 3) / 4) = O + (0, -(σ * r₃)) := by
  have hu : ∀ k : ℤ, c ((k : ℝ) / 4) =
      cellOf (c (((k : ℝ) + 1 / 2) / 4)) + chordStart 4 c k := by
    intro k
    simp [chordStart]
  have hv : ∀ k : ℤ, c (((k + 1 : ℤ) : ℝ) / 4) =
      cellOf (c (((k : ℝ) + 1 / 2) / 4)) + chordEnd 4 c k := by
    intro k
    simp [chordEnd]
  have hper : c (((K + 4 : ℤ) : ℝ) / 4) = c ((K : ℝ) / 4) + ((w.1 : ℝ), (w.2 : ℝ)) := by
    rw [← h.2.1.2.1]
    congr 1
    push_cast
    ring
  obtain ⟨hw, k, σ, r₀, r₁, r₂, r₃, hσ, h₀, h₁, h₂, h₃, h₁', h₃', h₀₂, e₀, e₁, e₂, e₃⟩ :=
    h.isChordSystem.exists_round_points (P := fun k : ℤ => c ((k : ℝ) / 4))
      (M := fun k : ℤ => cellOf (c (((k : ℝ) + 1 / 2) / 4))) hu hv hper hK
  refine ⟨hw, _, k, σ, r₀, r₁, r₂, r₃, cellOf_mem_lattice _, hσ, h₀, h₁, h₂, h₃, h₁', h₃', h₀₂,
    e₀, ?_, ?_, ?_⟩
  · rw [← e₁]
    push_cast
    rfl
  · rw [← e₂]
    push_cast
    rfl
  · rw [← e₃]
    push_cast
    rfl

/-- **The curve round a lattice point.**  A curve in normal position with corner arcs of both
kinds has four wall points in a period, on the four wall edges at one lattice point `O`, and
does not advance: the wall points follow each other round `O`, counterclockwise (`σ = 1`) or
clockwise (`σ = -1`), starting to the right of `O`, and the two points on the horizontal edges
are at distance less than `1`. -/
theorem IsNormal.exists_round {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w)
    (ha : arcCount N (IsAlpha c) ≠ 0) (hb : arcCount N (IsBeta c) ≠ 0) :
    N = 4 ∧ w = 0 ∧ ∃ (O : ℝ × ℝ) (k : ℤ) (σ r₀ r₁ r₂ r₃ : ℝ), O ∈ lattice ∧ (σ = 1 ∨ σ = -1) ∧
      0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧ r₁ < 1 ∧ r₃ < 1 ∧ r₀ + r₂ < 1 ∧
      c ((k : ℝ) / 4) = O + (r₀, 0) ∧ c (((k : ℝ) + 1) / 4) = O + (0, σ * r₁) ∧
      c (((k : ℝ) + 2) / 4) = O + (-r₂, 0) ∧ c (((k : ℝ) + 3) / 4) = O + (0, -(σ * r₃)) := by
  obtain ⟨hN, K, hK⟩ := h.isChordSystem.exists_round
    fun e he₁ he₂ => h.exists_isCornerChord ha hb he₁ he₂
  subst hN
  exact ⟨rfl, h.exists_round_of_chords hK⟩

end Skein.Punctured
