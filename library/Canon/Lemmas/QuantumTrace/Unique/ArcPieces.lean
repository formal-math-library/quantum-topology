/-
The points and the labelled ends of a system of vertical bands.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcParam

/-!
# Systems of vertical bands

The vertical bands over a family of curves `γ j` of a surface, with heights `η j` and a
half-width `r`, are given by their points and by their ends.  This file describes both: the
points of the bands, the end segments, and the labelled ends of the stated tangle that the bands
parametrise.  No smoothness is used.

## Main results

* `Skein.mem_bandSystemSet_verticalBand_iff`: the points of a system of vertical bands.
* `Skein.mem_endSegment_verticalBand`, `Skein.of_mem_endSegment_verticalBand`: the points of the
  end segments.
* `Skein.IsTangleParam.mem_bandEnds_verticalBand_iff`,
  `Skein.exists_of_mem_bandEnds_verticalBand`: the labelled ends.
-/

open Set

namespace Skein

section Bands

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {X : Set S} {L : Type*} {m : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ}
  {r : ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The points of a system of vertical bands without closed components. -/
theorem mem_bandSystemSet_verticalBand_iff (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (hr : 0 < r)
    (p : S × ℝ) :
    p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => verticalBand (γ j) (η j) r) ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ j t ∧ |p.2 - η j t| ≤ r := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [image_verticalBand_bandRect _ _ hr]
  rfl

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A point over the end point of a vertical band, at a height within the half-width of the
height of the end, is a point of that end. -/
theorem mem_endSegment_verticalBand (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (hr : 0 < r)
    (e : Fin m × Bool) {p : S × ℝ} (h1 : p.1 = γ e.1 (endParam e.2))
    (h2 : |p.2 - η e.1 (endParam e.2)| ≤ r) :
    p ∈ endSegment (fun j => verticalBand (γ j) (η j) r) e := by
  rw [abs_le] at h2
  refine ⟨(p.2 - η e.1 (endParam e.2)) / r, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hr]
    linarith
  · rw [div_le_iff₀ hr]
    linarith
  · refine Prod.ext h1.symm ?_
    change η e.1 (endParam e.2) + r * ((p.2 - η e.1 (endParam e.2)) / r) = p.2
    field_simp
    ring

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A point of an end of a vertical band lies over the end point, at a height within the
half-width of the height of the end. -/
theorem of_mem_endSegment_verticalBand (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (hr : 0 < r)
    (e : Fin m × Bool) {p : S × ℝ}
    (h : p ∈ endSegment (fun j => verticalBand (γ j) (η j) r) e) :
    p.1 = γ e.1 (endParam e.2) ∧ |p.2 - η e.1 (endParam e.2)| ≤ r := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  change |η e.1 (endParam e.2) + r * s - η e.1 (endParam e.2)| ≤ r
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (abs_le.2 hs)

/-- **The labelled ends of a tangle of vertical bands.**  A point over the end point of the
end `e`, at a height within the half-width of the height of that end, carries the label `l`
exactly when the end `e` does. -/
theorem IsTangleParam.mem_bandEnds_verticalBand_iff {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c fun j => verticalBand (γ j) (η j) r) (hr : 0 < r)
    (σ : Fin m → Bool → L) (e : Fin m × Bool) {p : S × ℝ} (h1 : p.1 = γ e.1 (endParam e.2))
    (h2 : |p.2 - η e.1 (endParam e.2)| ≤ r) (l : L) :
    p ∈ bandEnds (fun j => verticalBand (γ j) (η j) r) σ l ↔ σ e.1 e.2 = l := by
  have hp := mem_endSegment_verticalBand γ η hr e h1 h2
  rw [mem_bandEnds_iff]
  constructor
  · rintro ⟨e', hσ, s, hs, he⟩
    have : e = e' := h.eq_of_mem_endSegment hp ⟨s, hs, he⟩
    rw [this]
    exact hσ
  · intro hσ
    obtain ⟨s, hs, he⟩ := hp
    exact ⟨e, hσ, s, hs, he⟩

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A point of an end with the label `l` of a system of vertical bands lies over the end point
of an end that carries the label `l`, at a height within the half-width of its height. -/
theorem exists_of_mem_bandEnds_verticalBand (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ)
    (hr : 0 < r) {σ : Fin m → Bool → L} {l : L} {p : S × ℝ}
    (h : p ∈ bandEnds (fun j => verticalBand (γ j) (η j) r) σ l) :
    ∃ e : Fin m × Bool, σ e.1 e.2 = l ∧ p.1 = γ e.1 (endParam e.2) ∧
      |p.2 - η e.1 (endParam e.2)| ≤ r := by
  obtain ⟨e, hσ, s, hs, he⟩ := mem_bandEnds_iff.1 h
  exact ⟨e, hσ, of_mem_endSegment_verticalBand γ η hr e ⟨s, hs, he⟩⟩

end Bands

end Skein
