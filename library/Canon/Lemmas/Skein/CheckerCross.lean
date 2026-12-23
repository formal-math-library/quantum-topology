/-
The two crossing bands of the square grid, modulo the checkerboard lattice.
-/
import Canon.Lemmas.Skein.GridCrossing

/-!
# Crossing bands modulo the checkerboard lattice

Let `π` be a covering of a 3-manifold by `ℝ³` whose deck group is the checkerboard lattice, the
integer points `(m, n, 0)` with `m + n` even.  The lines `q 1 = 0` and `q 0 = 0` then project to
two closed curves which cross twice, at the images of `(0, 0)` and `(1, 0)`.  This file carries
the crossing bands of the square grid over to this lattice: run through at double speed, the two
flat bands along the axes form a family of bands modulo the checkerboard lattice which sweeps
out the grid link with a crossing at every integer point, and the two vertical bands over the
axes are isotopic to it.

## Main definitions and results

* `Skein.checkerCrossBands l`: the two flat bands, at double speed.
* `Skein.isBandFamilyMod_checkerCrossBands`, `Skein.saturation_checkerCrossBands`,
  `Skein.checkerCrossBands_sub_overStrip_mem`, `Skein.checkerCrossBands_sub_underStrip_mem`:
  they are bands modulo the checkerboard lattice, sweep out the grid link of crossings, and
  contain the two strips of the standard crossing at the origin.
* `Skein.IsLatticeCover.bandIsotopic_checkerCrossBands`: the isotopy from the vertical bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The period of the band along the first axis is the first basis vector. -/
theorem overBand_add_one (l w r m z s t : ℝ) :
    overBand l w r m z (s + 1, t) =
      overBand l w r m z (s, t) + !₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] := by
  simp only [overBand, hillWave_add_one]
  ext j
  fin_cases j <;> simp

/-- The period of the band along the second axis is the second basis vector. -/
theorem underBand_add_one (l w r m z s t : ℝ) :
    underBand l w r m z (s + 1, t) =
      underBand l w r m z (s, t) + !₂[((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0] := by
  simp only [underBand, hillWave_add_one]
  ext j
  fin_cases j <;> simp

/-- A band along the first axis lying above a band along the second axis, as in
`Skein.isBandFamilyMod_crossBands`, run through at double speed, form a family of bands modulo
the checkerboard lattice. -/
theorem isBandFamilyMod_checkerLattice_crossBands {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2)
    {w₁ r₁ m₁ z₁ w₂ r₂ m₂ z₂ : ℝ} (hw₁ : |w₁| < 1 / 2) (hw₂ : |w₂| < 1 / 2)
    (h₁ : w₁ ≠ 0 ∨ r₁ ≠ 0) (h₂ : w₂ ≠ 0 ∨ r₂ ≠ 0) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hgap : m₂ + |r₂| ≤ m₁ - |r₁|)
    (hsep : m₂ + |r₂| < m₁ - |r₁| ∨ (0 < z₁ ∧ |w₂| < l) ∨ (0 < z₂ ∧ |w₁| < l)) :
    IsBandFamilyMod checkerLattice fun i p =>
      ![overBand l w₁ r₁ m₁ z₁, underBand l w₂ r₂ m₂ z₂] i (2 * p.1, p.2) := by
  refine isBandFamilyMod_checkerLattice_double
    (isBandFamilyMod_crossBands hl hl' hw₁ hw₂ h₁ h₂ hz₁ hz₂ hgap hsep)
    (P := ![!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0], !₂[((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0]])
    (fun i s t => ?_) (fun i => ?_)
  · fin_cases i
    · exact overBand_add_one l w₁ r₁ m₁ z₁ s t
    · exact underBand_add_one l w₂ r₂ m₂ z₂ s t
  · fin_cases i
    · show !₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] ∉ checkerLattice
      rw [vec_mem_checkerLattice_iff]
      decide
    · show !₂[((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0] ∉ checkerLattice
      rw [vec_mem_checkerLattice_iff]
      decide

/-- The two flat bands of half-width `l / 4` along the coordinate axes of `ℝ³`, the first
passing over a hill and the second under a dip at every integer point, run through at double
speed: modulo the checkerboard lattice each of them closes up after two units of length. -/
def checkerCrossBands (l : ℝ) (i : Fin 2) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] i (2 * p.1, p.2)

/-- The two flat crossing bands at double speed form a family of bands modulo the checkerboard
lattice. -/
theorem isBandFamilyMod_checkerCrossBands {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    IsBandFamilyMod checkerLattice (checkerCrossBands l) := by
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  have hw : |l / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    linarith
  refine isBandFamilyMod_checkerLattice_crossBands hl hl' hw hw (Or.inl hl4.ne')
    (Or.inl hl4.ne') zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
  rw [abs_of_pos hl4]
  linarith

/-- The two flat crossing bands at double speed sweep out the same set as at simple speed. -/
theorem bandSet_checkerCrossBands (l : ℝ) :
    bandSet (checkerCrossBands l) =
      bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] :=
  bandSet_double _

/-- The translates by the checkerboard lattice of the two flat crossing bands make up the grid
link with a crossing at every integer point. -/
theorem saturation_checkerCrossBands {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    saturation checkerLattice (bandSet (checkerCrossBands l)) =
      gridSet l (fun _ => Tile.cross) := by
  rw [bandSet_checkerCrossBands, saturation_checkerLattice_bandSet
    (P := ![!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0], !₂[((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0]])
    (fun i s t => ?_) (fun i => ?_) (fun i => ?_), saturation_crossBands hl hl']
  · ext p
    exact (mem_gridSet_iff_of_cross hl rfl).symm
  · fin_cases i
    · exact overBand_add_one l _ _ _ _ s t
    · exact underBand_add_one l _ _ _ _ s t
  · fin_cases i
    · exact vec_mem_gridLattice 1 0
    · exact vec_mem_gridLattice 0 1
  · fin_cases i
    · show !₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] ∉ checkerLattice
      rw [vec_mem_checkerLattice_iff]
      decide
    · show !₂[((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0] ∉ checkerLattice
      rw [vec_mem_checkerLattice_iff]
      decide

/-- Near the origin the first of the two flat crossing bands is the upper band of the standard
crossing at scale `l`. -/
theorem checkerCrossBands_sub_overStrip_mem {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) :
    ∃ (i : Fin 2) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      checkerCrossBands l i (t₀ + v * t, e * s) -
        (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s)) ∈ checkerLattice := by
  refine ⟨0, 0, l / 2, 1, (by linarith : l / 2 ≠ 0), by simp, fun t ht s _ => ?_⟩
  have h : checkerCrossBands l 0 (0 + l / 2 * t, 1 * s) =
      overBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) := by
    show overBand l (l / 4) 0 0 1 (2 * (0 + l / 2 * t), 1 * s) = _
    congr 2
    ring
  rw [h, overBand_eq_overStrip hl hl' ht s, sub_self]
  exact checkerLattice.zero_mem

/-- Near the origin the second of the two flat crossing bands is the lower band of the standard
crossing at scale `l`. -/
theorem checkerCrossBands_sub_underStrip_mem {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) :
    ∃ (i : Fin 2) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      checkerCrossBands l i (t₀ + v * t, e * s) -
        (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s)) ∈ checkerLattice := by
  refine ⟨1, 0, l / 2, 1, (by linarith : l / 2 ≠ 0), by simp, fun t ht s _ => ?_⟩
  have h : checkerCrossBands l 1 (0 + l / 2 * t, 1 * s) =
      underBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) := by
    show underBand l (l / 4) 0 0 1 (2 * (0 + l / 2 * t), 1 * s) = _
    congr 2
    ring
  rw [h, underBand_eq_underStrip hl hl' ht s, sub_self]
  exact checkerLattice.zero_mem

/-- **Vertical bands to the two crossings.**  In a manifold covered by `ℝ³` with deck group the
checkerboard lattice, the framed link made of the vertical band over the first axis between the
heights `a` and `b` and the vertical band over the second axis between the lower heights `c` and
`d` is isotopic to the framed link of the two flat bands along the axes which cross at the
integer points, the first passing over a hill and the second under a dip. -/
theorem IsLatticeCover.bandIsotopic_checkerCrossBands {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hL' : (L' : Set M) = π '' bandSet (checkerCrossBands l)) :
    L.BandIsotopic L' := by
  refine hπ.bandIsotopic (F := fun u i p => ![overBand l (u * (l / 4)) ((1 - u) * ((b - a) / 2))
    ((1 - u) * ((a + b) / 2)) u, underBand l (u * (l / 4)) ((1 - u) * ((d - c) / 2))
    ((1 - u) * ((c + d) / 2)) u] i (2 * p.1, p.2)) ?_ ?_ ?_ ?_
  · have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (2 * p.2.1, p.2.2) :=
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)
    intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => overBand l (p.1 * (l / 4))
        ((1 - p.1) * ((b - a) / 2)) ((1 - p.1) * ((a + b) / 2)) p.1 (2 * p.2.1, p.2.2)
      exact contDiff_overBand_family hl hl' (contDiff_fst.mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst hq
    · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => underBand l (p.1 * (l / 4))
        ((1 - p.1) * ((d - c) / 2)) ((1 - p.1) * ((c + d) / 2)) p.1 (2 * p.2.1, p.2.2)
      exact contDiff_underBand_family hl hl' (contDiff_fst.mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst hq
  · rintro u ⟨hu0, hu1⟩
    have hw : |u * (l / 4)| < 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have h1u : 0 ≤ 1 - u := by linarith
    have hr₁ : |(1 - u) * ((b - a) / 2)| = (1 - u) * ((b - a) / 2) :=
      abs_of_nonneg (mul_nonneg h1u (by linarith))
    have hr₂ : |(1 - u) * ((d - c) / 2)| = (1 - u) * ((d - c) / 2) :=
      abs_of_nonneg (mul_nonneg h1u (by linarith))
    refine isBandFamilyMod_checkerLattice_crossBands hl hl' hw hw ?_ ?_ hu0 hu0 ?_ ?_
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
  · rw [hL, ← bandSet_crossBands_zero l hab hcd, ← bandSet_double]
    simp
  · have h : checkerCrossBands l = fun i p => ![overBand l (1 * (l / 4))
        ((1 - 1) * ((b - a) / 2)) ((1 - 1) * ((a + b) / 2)) 1, underBand l (1 * (l / 4))
        ((1 - 1) * ((d - c) / 2)) ((1 - 1) * ((c + d) / 2)) 1] i (2 * p.1, p.2) := by
      funext i p
      simp only [checkerCrossBands, one_mul, sub_self, zero_mul]
    rw [hL', h]

end Skein
