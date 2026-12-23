/-
General position of the framed links of a manifold covered by `ℝ³` with deck lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.CoverCrossings
import Canon.Lemmas.Skein.GridBands

/-!
# General position modulo the lattice `ℤ² × 0`

The lattice `ℤ² × 0` of `ℝ³` (`Skein.gridLattice`) is countable, horizontal and discrete, so the
framed links of a manifold covered by `ℝ³` with this deck lattice, for instance a thickened
torus, can be put in general position with respect to the vertical projection, with finitely
many crossings.

## Main results

* `Skein.IsLatticeCover.exists_isotopic_isRegularMod_gridLattice`: every framed link given by
  bands modulo `ℤ² × 0` is isotopic to one whose cores are in general position modulo the
  lattice and have finitely many crossings.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The lattice `ℤ² × 0` is countable. -/
theorem countable_gridLattice : (gridLattice : Set (EuclideanSpace ℝ (Fin 3))).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ =>
    (!₂[(p.1 : ℝ), (p.2 : ℝ), 0] : EuclideanSpace ℝ (Fin 3))).mono ?_
  rintro g hg
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := mem_gridLattice.1 hg
  refine ⟨(a, b), ?_⟩
  ext k
  fin_cases k <;> simp [ha, hb, h2]

/-- The vectors of the lattice `ℤ² × 0` are horizontal. -/
theorem apply_two_of_mem_gridLattice {g : EuclideanSpace ℝ (Fin 3)} (hg : g ∈ gridLattice) :
    g 2 = 0 :=
  (mem_gridLattice.1 hg).2.2

/-- A nonzero vector of the lattice `ℤ² × 0` has norm at least one. -/
theorem one_le_norm_of_mem_gridLattice {g : EuclideanSpace ℝ (Fin 3)} (hg : g ∈ gridLattice)
    (h0 : g ≠ 0) : 1 ≤ ‖g‖ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := mem_gridLattice.1 hg
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    ext k
    fin_cases k <;> simp [ha, hb, h2, hcon.1, hcon.2]
  rcases hab with h | h
  · have h1 : (1 : ℝ) ≤ |g 0| := by
      rw [ha, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    exact h1.trans (Knot.RegularProjection.abs_coord_le_norm g 0)
  · have h1 : (1 : ℝ) ≤ |g 1| := by
      rw [hb, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    exact h1.trans (Knot.RegularProjection.abs_coord_le_norm g 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **General position in a manifold covered by `ℝ³` with deck lattice `ℤ² × 0`.**  The framed
link swept out by a family of bands modulo the lattice is isotopic to the framed link of a
family of bands modulo the lattice whose cores are in general position modulo the lattice with
respect to the vertical projection, and have only finitely many crossings modulo the lattice
with parameters in `[0, 1]`. -/
theorem IsLatticeCover.exists_isotopic_isRegularMod_gridLattice [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod gridLattice b) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsBandFamilyMod gridLattice b'),
      (hπ.link hb).IsotopicB (hπ.link hb') ∧
      IsRegularMod gridLattice (fun i s => b' i (s, 0)) ∧
      ∀ i j, ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        crossingParamsMod gridLattice (fun i s => b' i (s, 0)) i j).Finite := by
  obtain ⟨b', hb', hiso, hreg⟩ := hπ.exists_bandIsotopic_isRegularMod countable_gridLattice
    (fun g hg => apply_two_of_mem_gridLattice hg) hb
  exact ⟨b', hb', hiso.isotopic, hreg, fun i j => hb'.finite_crossingParamsMod hreg
    (fun g hg => apply_two_of_mem_gridLattice hg) one_pos
    (fun g hg h0 => one_le_norm_of_mem_gridLattice hg h0) i j⟩

end Skein
