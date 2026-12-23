/-
Double staircases modulo the checkerboard lattice: the grid links of the two constant smoothed
states.
-/
import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.GridState
import Canon.Lemmas.Skein.CheckerLattice

/-!
# Double staircases modulo the checkerboard lattice

Modulo the lattice `ℤ² × 0` the grid link whose tiles are all `0`-smoothings is one flat
staircase band.  Modulo the checkerboard lattice, which has index `2`, it consists of two bands:
the staircase and its translate by `(1, 0, 0)`.  This file moves the two staircases, by one
isotopy, to two vertical bands over the same diagonal at different heights; downstairs these are
two parallel copies of a curve, one above the other.  The same is done for the `∞`-smoothings
and the other diagonal.

## Main results

* `Skein.isBandFamilyMod_checkerLattice_stairBand_pair`: the two staircase bands, at every stage
  of the move, form a family of bands modulo the checkerboard lattice.
* `Skein.saturation_stairBand_pair_eq_gridSet_zero`,
  `Skein.saturation_stairBand_pair_eq_gridSet_infty`: the two flat staircases sweep out, modulo
  the checkerboard lattice, the grid link of the constant state.
* `Skein.IsLatticeCover.bandIsotopic_gridSet_zero`,
  `Skein.IsLatticeCover.bandIsotopic_gridSet_infty`: the grid link of a constant smoothed state
  is isotopic to two vertical bands over a diagonal, one above the other.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The period `(ε, 1, 0)` of a staircase band, `ε = 1` or `ε = -1`, lies in the checkerboard
lattice. -/
theorem stairPeriod_mem_checkerLattice {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (!₂[ε, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ checkerLattice := by
  rcases hε with h | h
  · exact ⟨by simp, 1, 1, by simp [h], by simp, by simp⟩
  · exact ⟨by simp, -1, 1, by simp [h], by simp, by norm_num⟩

/-- The point `(1, 0, 0)` lies in the lattice `ℤ² × 0`. -/
theorem unitVec_mem_gridLattice :
    (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ gridLattice := by
  simpa using vec_mem_gridLattice 1 0

/-- The point `(1, 0, 0)` does not lie in the checkerboard lattice. -/
theorem unitVec_notMem_checkerLattice :
    (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ checkerLattice := by
  have h := vec_mem_checkerLattice_iff (m := 1) (n := 0)
  intro hmem
  have h' : (2 : ℤ) ∣ 1 - 0 := h.1 (by simpa using hmem)
  omega

/-- A staircase band is a band modulo the checkerboard lattice, for all values of the
parameters occurring between the flat staircase and the vertical band over the diagonal. -/
theorem isBandFamilyMod_checkerLattice_stairBand {ε l κ w r m : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hl : 0 < l) (hl' : l ≤ 1 / 4) (hκ : |κ| ≤ 1) (hw : |w| ≤ l / 2) (hwr : w ≠ 0 ∨ r ≠ 0) :
    IsBandFamilyMod checkerLattice ![stairBand ε l κ w r m] := by
  refine (isBandFamilyMod_stairBand hε hl hl' hκ hw hwr).mono checkerLattice_le_gridLattice
    fun i s t => ?_
  fin_cases i
  show stairBand ε l κ w r m (s + 1, t) - stairBand ε l κ w r m (s, t) ∈ checkerLattice
  rw [stairBand_add_one]
  exact stairPeriod_mem_checkerLattice hε

/-- The third coordinate of a point of a staircase band. -/
theorem stairBand_apply_two (ε l κ w r m : ℝ) (p : ℝ × ℝ) :
    stairBand ε l κ w r m p 2 = m + p.2 * r := by
  simp [stairBand]

/-- **The two staircases along their move.**  For `0 ≤ u ≤ 1` the staircase band on its way
from the flat staircase (`u = 0`) to the vertical band between the heights `a` and `b` over the
diagonal (`u = 1`), together with a second staircase band on its way from the translate of the
flat staircase by `(1, 0, 0)` to the vertical band between the lower heights `c` and `d` over
the same diagonal, form a family of bands modulo the checkerboard lattice. -/
theorem isBandFamilyMod_checkerLattice_stairBand_pair {ε l : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hl : 0 < l) (hl' : l ≤ 1 / 4) {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsBandFamilyMod checkerLattice
      ![stairBand ε l (1 - u) ((1 - u) * (l / 2)) (u * ((b - a) / 2)) (u * ((a + b) / 2)),
        fun p => stairBand ε l (1 - u) ((1 - u) * (l / 2)) (u * ((d - c) / 2))
          (u * ((c + d) / 2)) p + (1 - u) • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))] := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hκ : |1 - u| ≤ 1 := by
    rw [abs_of_nonneg h1u]
    linarith
  have hw : |(1 - u) * (l / 2)| ≤ l / 2 := by
    rw [abs_of_nonneg (mul_nonneg h1u (by linarith))]
    nlinarith
  have hwr : ∀ {x y : ℝ}, x < y → (1 - u) * (l / 2) ≠ 0 ∨ u * ((y - x) / 2) ≠ 0 := by
    intro x y hxy
    by_cases h1 : u = 1
    · right
      rw [h1, one_mul]
      linarith
    · left
      have h1u' : 0 < 1 - u := by
        rcases hu1.lt_or_eq with h | h
        · linarith
        · exact absurd h h1
      exact mul_ne_zero h1u'.ne' (by linarith)
  refine isBandFamilyMod_pair
    (isBandFamilyMod_checkerLattice_stairBand hε hl hl' hκ hw (hwr hab))
    ((isBandFamilyMod_checkerLattice_stairBand hε hl hl' hκ hw (hwr hcd)).add_const _) ?_
  intro s t s' t' ht ht'
  by_cases hu : u = 0
  · subst hu
    have hβ : IsBandFamilyMod gridLattice ![stairBand ε l 1 (l / 2) 0 0] :=
      isBandFamilyMod_stairBand hε hl hl' (by simp)
        (by rw [abs_of_pos (by linarith)]) (Or.inl (by linarith))
    have hP : ∀ s t : ℝ, stairBand ε l 1 (l / 2) 0 0 (s + 1, t) =
        stairBand ε l 1 (l / 2) 0 0 (s, t) + !₂[ε, 1, 0] := by
      intro s t
      rw [← stairBand_add_one ε l 1 (l / 2) 0 0 s t, add_sub_cancel]
    have key := not_sub_add_mem_checkerLattice hβ hP (stairPeriod_mem_checkerLattice hε)
      unitVec_mem_gridLattice unitVec_notMem_checkerLattice (s := s) (s' := s') ht ht'
    simpa using key
  · intro hmem
    have h2 := hmem.1
    have hu' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have ht1 := abs_le.1 ht
    have ht2 := abs_le.1 ht'
    have hr₁ : 0 ≤ u * ((b - a) / 2) := mul_nonneg hu0 (by linarith)
    have hr₂ : 0 ≤ u * ((d - c) / 2) := mul_nonneg hu0 (by linarith)
    have e1 : -(u * ((b - a) / 2)) ≤ t * (u * ((b - a) / 2)) := by nlinarith
    have e2 : t' * (u * ((d - c) / 2)) ≤ u * ((d - c) / 2) := by nlinarith
    have hpos : 0 < u * (a - d) := mul_pos hu' (by linarith)
    have h3 : u * ((a + b) / 2) + t * (u * ((b - a) / 2)) -
        (u * ((c + d) / 2) + t' * (u * ((d - c) / 2)) + (1 - u) * 0) = 0 := by
      simpa [stairBand_apply_two] using h2
    linarith

/-- The lattice translates of the flat staircase band of slope `(1, 1)` form the grid link all of
whose tiles are `0`-smoothings. -/
theorem saturation_stairBand_eq_gridSet_zero {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    saturation gridLattice (bandSet ![stairBand 1 l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.zero) := by
  rw [saturation_stairBand (Or.inl rfl) hl hl']
  ext p
  rw [mem_gridSet_iff_of_zero hl rfl, mem_ofPred_eq, one_mul, add_comm (p 1 - round (p 1))]

/-- The lattice translates of the flat staircase band of slope `(-1, 1)` form the grid link all
of whose tiles are `∞`-smoothings. -/
theorem saturation_stairBand_eq_gridSet_infty {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    saturation gridLattice (bandSet ![stairBand (-1) l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.infty) := by
  rw [saturation_stairBand (Or.inr rfl) hl hl']
  ext p
  have h3 : p 1 - round (p 1) - -1 * (p 0 - round (p 0)) =
      p 0 - round (p 0) + (p 1 - round (p 1)) := by ring
  have h4 : p 1 - round (p 1) + -1 * (p 0 - round (p 0)) =
      p 1 - round (p 1) - (p 0 - round (p 0)) := by ring
  rw [mem_gridSet_iff_of_infty hl rfl, mem_ofPred_eq, h3, h4]

/-- Modulo the checkerboard lattice, the flat staircase band of slope `(1, 1)` and its translate
by `(1, 0, 0)` sweep out the grid link all of whose tiles are `0`-smoothings. -/
theorem saturation_stairBand_pair_eq_gridSet_zero {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    saturation checkerLattice (bandSet ![stairBand 1 l 1 (l / 2) 0 0,
      fun p => stairBand 1 l 1 (l / 2) 0 0 p + !₂[(1 : ℝ), 0, 0]]) =
        gridSet l (fun _ => Tile.zero) := by
  rw [saturation_checkerLattice_pair _ unitVec_mem_gridLattice unitVec_notMem_checkerLattice,
    saturation_stairBand_eq_gridSet_zero hl hl']

/-- Modulo the checkerboard lattice, the flat staircase band of slope `(-1, 1)` and its
translate by `(1, 0, 0)` sweep out the grid link all of whose tiles are `∞`-smoothings. -/
theorem saturation_stairBand_pair_eq_gridSet_infty {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    saturation checkerLattice (bandSet ![stairBand (-1) l 1 (l / 2) 0 0,
      fun p => stairBand (-1) l 1 (l / 2) 0 0 p + !₂[(1 : ℝ), 0, 0]]) =
        gridSet l (fun _ => Tile.infty) := by
  rw [saturation_checkerLattice_pair _ unitVec_mem_gridLattice unitVec_notMem_checkerLattice,
    saturation_stairBand_eq_gridSet_infty hl hl']

/-- The two vertical bands over the diagonal `q 0 = ε q 1`, between the heights `a` and `b` and
between the heights `c` and `d`, as the set swept out by two staircase bands with straight
centre lines. -/
theorem bandSet_stairBand_vertical_pair (ε l : ℝ) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    bandSet ![stairBand ε l 0 0 ((b - a) / 2) ((a + b) / 2),
      stairBand ε l 0 0 ((d - c) / 2) ((c + d) / 2)] =
      {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc c d} := by
  rw [bandSet_pair, ← bandSet_single, ← bandSet_single, bandSet_stairBand_vertical ε l hab,
    bandSet_stairBand_vertical ε l hcd]

/-- **Two flat staircases to two vertical bands.**  In a manifold covered by `ℝ³` with deck
group the checkerboard lattice, the framed link of the flat staircase band of slope `(ε, 1)` and
of its translate by `(1, 0, 0)` is isotopic to the framed link of two vertical bands over the
straight line `q 0 = ε q 1`: one between the heights `a` and `b`, the other between the lower
heights `c` and `d`. -/
theorem IsLatticeCover.bandIsotopic_stairBand_pair {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 4) {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet ![stairBand ε l 1 (l / 2) 0 0,
      fun p => stairBand ε l 1 (l / 2) 0 0 p + !₂[(1 : ℝ), 0, 0]])
    (hL' : (L' : Set M) =
      π '' ({q | q 0 = ε * q 1 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc c d})) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic (F := fun u =>
    ![stairBand ε l (1 - u) ((1 - u) * (l / 2)) (u * ((b - a) / 2)) (u * ((a + b) / 2)),
      fun p => stairBand ε l (1 - u) ((1 - u) * (l / 2)) (u * ((d - c) / 2))
        (u * ((c + d) / 2)) p + (1 - u) • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))])
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairBand ε l (1 - p.1) ((1 - p.1) * (l / 2))
        (p.1 * ((b - a) / 2)) (p.1 * ((a + b) / 2)) p.2
      exact contDiff_stairBand_family hl (by linarith) ε (contDiff_const.sub contDiff_fst)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) (contDiff_fst.mul contDiff_const)
        (contDiff_fst.mul contDiff_const) contDiff_snd
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairBand ε l (1 - p.1) ((1 - p.1) * (l / 2))
        (p.1 * ((d - c) / 2)) (p.1 * ((c + d) / 2)) p.2 +
          (1 - p.1) • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))
      exact (contDiff_stairBand_family hl (by linarith) ε (contDiff_const.sub contDiff_fst)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) (contDiff_fst.mul contDiff_const)
        (contDiff_fst.mul contDiff_const) contDiff_snd).add
          ((contDiff_const.sub contDiff_fst).smul contDiff_const)
  · rintro u ⟨hu0, hu1⟩
    exact isBandFamilyMod_checkerLattice_stairBand_pair hε hl hl' hab hcd hda hu0 hu1
  · rw [hL]
    simp
  · rw [hL', ← bandSet_stairBand_vertical_pair ε l hab hcd]
    simp

/-- **The grid link of `0`-smoothings.**  In a manifold covered by `ℝ³` with deck group the
checkerboard lattice, the framed link which is the image of the grid link all of whose tiles are
`0`-smoothings is isotopic to the framed link of two vertical bands over the diagonal
`q 0 = q 1`, one between the heights `a` and `b` and the other between the lower heights `c`
and `d`. -/
theorem IsLatticeCover.bandIsotopic_gridSet_zero {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' gridSet l (fun _ => Tile.zero))
    (hL' : (L' : Set M) =
      π '' ({q | q 0 = q 1 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = q 1 ∧ q 2 ∈ Icc c d})) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic_stairBand_pair (Or.inl rfl) hl (by linarith) hab hcd hda ?_
    (by simpa using hL')
  rw [hL]
  refine hπ.image_eq_of_saturation_eq ?_
  rw [saturation_stairBand_pair_eq_gridSet_zero hl hl',
    saturation_gridSet (fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l
      (fun _ _ _ _ _ => rfl)]

/-- **The grid link of `∞`-smoothings.**  In a manifold covered by `ℝ³` with deck group the
checkerboard lattice, the framed link which is the image of the grid link all of whose tiles are
`∞`-smoothings is isotopic to the framed link of two vertical bands over the antidiagonal
`q 0 = -q 1`, one between the heights `a` and `b` and the other between the lower heights `c`
and `d`. -/
theorem IsLatticeCover.bandIsotopic_gridSet_infty {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' gridSet l (fun _ => Tile.infty))
    (hL' : (L' : Set M) =
      π '' ({q | q 0 = -q 1 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = -q 1 ∧ q 2 ∈ Icc c d})) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic_stairBand_pair (Or.inr rfl) hl (by linarith) hab hcd hda ?_
    (by simpa using hL')
  rw [hL]
  refine hπ.image_eq_of_saturation_eq ?_
  rw [saturation_stairBand_pair_eq_gridSet_infty hl hl',
    saturation_gridSet (fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l
      (fun _ _ _ _ _ => rfl)]

/-- The flat staircase band of slope `(ε, 1)` and its translate by `(1, 0, 0)` form a family of
bands modulo the checkerboard lattice. -/
theorem isBandFamilyMod_checkerLattice_stairBand_flat_pair {ε l : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hl : 0 < l) (hl' : l ≤ 1 / 4) :
    IsBandFamilyMod checkerLattice ![stairBand ε l 1 (l / 2) 0 0,
      fun p => stairBand ε l 1 (l / 2) 0 0 p + !₂[(1 : ℝ), 0, 0]] := by
  have h := isBandFamilyMod_checkerLattice_stairBand_pair hε hl hl' (a := 0) (b := 1) (c := -2)
    (d := -1) (by norm_num) (by norm_num) (by norm_num) (u := 0) le_rfl zero_le_one
  simpa using h

/-- In a manifold covered by `ℝ³` with deck group the checkerboard lattice, the image of the grid
link all of whose tiles are `0`-smoothings is the underlying set of a framed link. -/
theorem IsLatticeCover.exists_framedLink_gridSet_zero [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    ∃ L : FramedLink I M, (L : Set M) = π '' gridSet l (fun _ => Tile.zero) := by
  refine ⟨hπ.link (isBandFamilyMod_checkerLattice_stairBand_flat_pair (Or.inl rfl) hl
    (by linarith)), ?_⟩
  rw [IsLatticeCover.coe_link]
  refine hπ.image_eq_of_saturation_eq ?_
  rw [saturation_stairBand_pair_eq_gridSet_zero hl hl',
    saturation_gridSet (fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l
      (fun _ _ _ _ _ => rfl)]

/-- In a manifold covered by `ℝ³` with deck group the checkerboard lattice, the image of the grid
link all of whose tiles are `∞`-smoothings is the underlying set of a framed link. -/
theorem IsLatticeCover.exists_framedLink_gridSet_infty [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 6) :
    ∃ L : FramedLink I M, (L : Set M) = π '' gridSet l (fun _ => Tile.infty) := by
  refine ⟨hπ.link (isBandFamilyMod_checkerLattice_stairBand_flat_pair (Or.inr rfl) hl
    (by linarith)), ?_⟩
  rw [IsLatticeCover.coe_link]
  refine hπ.image_eq_of_saturation_eq ?_
  rw [saturation_stairBand_pair_eq_gridSet_infty hl hl',
    saturation_gridSet (fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l
      (fun _ _ _ _ _ => rfl)]

end Skein
