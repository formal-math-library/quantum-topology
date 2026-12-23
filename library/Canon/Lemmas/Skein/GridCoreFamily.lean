/-
Families of cores of `ℝ³` modulo the lattice `ℤ² × 0`, given by their coordinates.
-/
import Canon.Lemmas.Skein.CoreSpan
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Families of cores modulo `ℤ² × 0` in coordinates

A family of curves `s ↦ (a u s, b u s, c u s)` of `ℝ³` is a family of cores modulo the lattice
`ℤ² × 0` (`Skein.IsCoreFamily`) as soon as the three coordinates are jointly smooth, the first
advances by a fixed integer over a period and the other two have period `1`, the three
derivatives have no common zero, and two points of a curve whose first two coordinates differ
by integers and whose third coordinates agree have parameters differing by an integer.

## Main results

* `Skein.isCoreFamily_gridLattice`: the criterion; the first coordinate may advance by an
  integer over a period.
* `Skein.coreKnotSpan_eq_of_coords`: the span of the classes of the framed knots along a closed
  curve is the same at both ends of such a family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **Families of cores in coordinates.**  A family of curves of `ℝ³` with coordinates `a u`,
`b u`, `c u` is a family of cores modulo the lattice `ℤ² × 0` when: the coordinates are jointly
smooth; over a period the first advances by an integer `d`, the same for all `u`, and the other
two return; at every point one of the three has nonzero derivative; and two points whose first
two coordinates differ by integers and whose third coordinates agree have parameters differing
by an integer. -/
theorem isCoreFamily_gridLattice {a b c : ℝ → ℝ → ℝ} {d : ℤ}
    (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2)
    (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (hap : ∀ u s, a u (s + 1) = a u s + d) (hbp : ∀ u s, b u (s + 1) = b u s)
    (hcp : ∀ u s, c u (s + 1) = c u s)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      deriv (a u) s ≠ 0 ∨ deriv (b u) s ≠ 0 ∨ deriv (c u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (s s' : ℝ) (m n : ℤ), a u s - a u s' = m →
      b u s - b u s' = n → c u s = c u s' → ∃ k : ℤ, s' = s + k) :
    IsCoreFamily gridLattice fun u s => !₂[a u s, b u s, c u s] := by
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[a p.1 p.2, b p.1 p.2, c p.1 p.2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  refine ⟨hF, ⟨!₂[(d : ℝ), 0, 0], ⟨⟨d, by simp⟩, ⟨0, by simp⟩, by simp⟩, fun u s => ?_⟩,
    fun u hu s hds => ?_, fun u hu s s' hmem => ?_⟩
  · ext i
    fin_cases i
    · simp [hap]
    · simp [hbp]
    · simp [hcp]
  · have hdiff : DifferentiableAt ℝ
        (fun s => (!₂[a u s, b u s, c u s] : EuclideanSpace ℝ (Fin 3))) s :=
      ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
    have h0 := deriv_euclidean_apply hdiff 0
    have h1 := deriv_euclidean_apply hdiff 1
    have h2 := deriv_euclidean_apply hdiff 2
    rw [hds] at h0 h1 h2
    simp at h0 h1 h2
    rcases hd u hu s with h | h | h
    · exact h h0.symm
    · exact h h1.symm
    · exact h h2.symm
  · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := mem_gridLattice.1 hmem
    simp at hm hn h2
    exact hinj u hu s s' m n hm hn (sub_eq_zero.1 h2)

/-- The criterion `Skein.isCoreFamily_gridLattice` for closed curves: all three coordinates have
period `1`. -/
theorem isCoreFamily_gridLattice_of_coords {a b c : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (hap : ∀ u s, a u (s + 1) = a u s) (hbp : ∀ u s, b u (s + 1) = b u s)
    (hcp : ∀ u s, c u (s + 1) = c u s)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (a u) s ≠ 0 ∨ deriv (b u) s ≠ 0 ∨ deriv (c u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', (∃ m n : ℤ, a u s - a u s' = m ∧ b u s - b u s' = n) →
      c u s = c u s' → ∃ k : ℤ, s' = s + k) :
    IsCoreFamily gridLattice fun u s => !₂[a u s, b u s, c u s] :=
  isCoreFamily_gridLattice (d := 0) ha hb hc (fun u s => by rw [hap, Int.cast_zero, add_zero])
    hbp hcp hv fun u hu s s' m n hm hn hc => hinj u hu s s' ⟨m, n, hm, hn⟩ hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The span of the classes of the framed knots along a closed curve of `ℝ³`, modulo the
lattice `ℤ² × 0`, is the same at both ends of a family of curves given by coordinates as in
`Skein.isCoreFamily_gridLattice_of_coords`. -/
theorem coreKnotSpan_eq_of_coords [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {a b c : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (hap : ∀ u s, a u (s + 1) = a u s) (hbp : ∀ u s, b u (s + 1) = b u s)
    (hcp : ∀ u s, c u (s + 1) = c u s)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (a u) s ≠ 0 ∨ deriv (b u) s ≠ 0 ∨ deriv (c u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', (∃ m n : ℤ, a u s - a u s' = m ∧ b u s - b u s' = n) →
      c u s = c u s' → ∃ k : ℤ, s' = s + k) :
    coreKnotSpan hπ o R A (fun s => !₂[a 0 s, b 0 s, c 0 s]) =
      coreKnotSpan hπ o R A fun s => !₂[a 1 s, b 1 s, c 1 s] := by
  have hK := isCoreFamily_gridLattice_of_coords ha hb hc hap hbp hcp hv hinj
  have h := coreKnotSpan_eq_of_isCoreFamily hπ o R A hK
  exact h

end Skein
