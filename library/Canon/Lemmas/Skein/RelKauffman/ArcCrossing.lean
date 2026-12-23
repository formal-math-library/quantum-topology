/-
The crossing with the other strand on top across a column of `ℝ³`, and connected subsets of
relative framed links.
-/
import Canon.Skein.Kauffman
import Canon.Skein.Relative
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.SlabBand

/-!
# A crossing of two arcs in a column

`Skein.ColumnBand` describes the standard crossing and its two smoothings, cut off by the column
`|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`, as pairs of rectangles joining the four intervals
`Skein.ColumnBand.facePoints` on the faces of the column.  This file adds the crossing with the
other strand on top, `Skein.oppositeCrossingTangle`: cut off by the column it is swept out by
the two rectangles `Skein.ColumnBand.oppositeUnderBand`, along the first coordinate axis, and
`Skein.ColumnBand.oppositeOverBand`, along the second one, which have the same ends as the two
bands of the standard crossing.  So the two crossings and the two smoothings are four relative
framed links with four framed points, all of whose components are arcs.

The file also proves that a connected subset of a relative framed link which meets one of its
closed annuli lies in this annulus, hence in the interior of the region.  In particular the
crossing in the column has no closed annulus, for any parametrisation: each of its two bands is
connected and reaches the faces of the column.

## Main results

* `Skein.ColumnBand.image_oppositeUnderBand_union_image_oppositeOverBand`: the two rectangles
  sweep out the part of the crossing with the other strand on top in the column.
* `Skein.ColumnBand.oppositeCrossingTangle_inter_column_diff`: outside the standard ball this
  crossing consists of the four straight pieces `Skein.ColumnBand.stubs`.
* `Skein.IsRelLinkParam.subset_band_of_isPreconnected`: a connected subset of a relative framed
  link which meets a closed annulus of the link lies in it.
* `Skein.ColumnBand.eq_zero_of_crossingTangle_inter_column`: every parametrisation of the crossing
  in the column consists of rectangles only, so that its two strands are pieces of rectangles.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace ColumnBand

/-! ### The two bands of the crossing with the other strand on top -/

/-- The lower band of the crossing with the other strand on top, stretched across the column:
the point `(s, t)` goes to `(8 s - 4, t / 4, -hill (8 s - 4))`. -/
def oppositeUnderBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  oppositeUnderStrip (8 * q.1 - 4, q.2)

/-- The upper band of the crossing with the other strand on top, stretched across the column:
the point `(s, t)` goes to `(-t / 4, 8 s - 4, hill (8 s - 4))`. -/
def oppositeOverBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  oppositeOverStrip (8 * q.1 - 4, -q.2)

/-- The first coordinate of the lower band at `(s, t)` is `8 s - 4`. -/
@[simp]
theorem oppositeUnderBand_apply_zero (q : ℝ × ℝ) : oppositeUnderBand q 0 = 8 * q.1 - 4 := by
  simp [oppositeUnderBand, oppositeUnderStrip]

/-- The second coordinate of the lower band at `(s, t)` is `t / 4`. -/
@[simp]
theorem oppositeUnderBand_apply_one (q : ℝ × ℝ) : oppositeUnderBand q 1 = q.2 / 4 := by
  simp [oppositeUnderBand, oppositeUnderStrip]

/-- The height of the lower band at `(s, t)` is `-hill (8 s - 4)`. -/
@[simp]
theorem oppositeUnderBand_apply_two (q : ℝ × ℝ) :
    oppositeUnderBand q 2 = -hill (8 * q.1 - 4) := by
  simp [oppositeUnderBand, oppositeUnderStrip]

/-- The first coordinate of the upper band at `(s, t)` is `-t / 4`. -/
@[simp]
theorem oppositeOverBand_apply_zero (q : ℝ × ℝ) : oppositeOverBand q 0 = -q.2 / 4 := by
  simp [oppositeOverBand, oppositeOverStrip]

/-- The second coordinate of the upper band at `(s, t)` is `8 s - 4`. -/
@[simp]
theorem oppositeOverBand_apply_one (q : ℝ × ℝ) : oppositeOverBand q 1 = 8 * q.1 - 4 := by
  simp [oppositeOverBand, oppositeOverStrip]

/-- The height of the upper band at `(s, t)` is `hill (8 s - 4)`. -/
@[simp]
theorem oppositeOverBand_apply_two (q : ℝ × ℝ) :
    oppositeOverBand q 2 = hill (8 * q.1 - 4) := by
  simp [oppositeOverBand, oppositeOverStrip]

/-- The lower band of the crossing with the other strand on top is a smooth map. -/
theorem contDiff_oppositeUnderBand : ContDiff ℝ ∞ oppositeUnderBand := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => hill (8 * q.1 - 4) :=
    contDiff_hill.comp (by fun_prop)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeUnderBand q 0
    simp only [oppositeUnderBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeUnderBand q 1
    simp only [oppositeUnderBand_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeUnderBand q 2
    simp only [oppositeUnderBand_apply_two]
    exact hh.neg

/-- The upper band of the crossing with the other strand on top is a smooth map. -/
theorem contDiff_oppositeOverBand : ContDiff ℝ ∞ oppositeOverBand := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => hill (8 * q.1 - 4) :=
    contDiff_hill.comp (by fun_prop)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeOverBand q 0
    simp only [oppositeOverBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeOverBand q 1
    simp only [oppositeOverBand_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => oppositeOverBand q 2
    simp only [oppositeOverBand_apply_two]
    exact hh

/-- The lower band of the crossing with the other strand on top has injective differential within
the rectangle. -/
theorem injective_mfderivWithin_oppositeUnderBand {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      oppositeUnderBand (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
  injective_mfderivWithin_of_coordInverse contDiff_oppositeUnderBand 0 1 4 8 4
    (fun q => by
      simp only [oppositeUnderBand_apply_zero, oppositeUnderBand_apply_one]
      exact Prod.ext (by simp) (by simp; ring)) hp

/-- The upper band of the crossing with the other strand on top has injective differential within
the rectangle. -/
theorem injective_mfderivWithin_oppositeOverBand {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      oppositeOverBand (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
  injective_mfderivWithin_of_coordInverse contDiff_oppositeOverBand 1 0 4 8 (-4)
    (fun q => by
      simp only [oppositeOverBand_apply_zero, oppositeOverBand_apply_one]
      exact Prod.ext (by simp) (by simp; ring)) hp

/-- The lower band of the crossing with the other strand on top is injective. -/
theorem oppositeUnderBand_injective : Function.Injective oppositeUnderBand := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [oppositeUnderBand_apply_zero, oppositeUnderBand_apply_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- The upper band of the crossing with the other strand on top is injective. -/
theorem oppositeOverBand_injective : Function.Injective oppositeOverBand := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [oppositeOverBand_apply_zero, oppositeOverBand_apply_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- The two bands of the crossing with the other strand on top are disjoint. -/
theorem oppositeUnderBand_ne_oppositeOverBand {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    oppositeUnderBand p ≠ oppositeOverBand q := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [oppositeUnderBand_apply_one, oppositeOverBand_apply_one,
    oppositeUnderBand_apply_two, oppositeOverBand_apply_two] at h1 h2
  have hq : hill (8 * q.1 - 4) = 0 := by
    linarith [hill_nonneg (8 * p.1 - 4), hill_nonneg (8 * q.1 - 4)]
  have hq' : 1 ≤ |8 * q.1 - 4| := hill_eq_zero_iff.1 hq
  rw [← h1] at hq'
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hq'
  have := abs_le.2 hp
  linarith

/-- The lower band of the crossing with the other strand on top lies in the column, and away from
its two ends it stays off the faces. -/
theorem oppositeUnderBand_mem_column {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    oppositeUnderBand q ∈ column ∧
      (0 < q.1 → q.1 < 1 → |oppositeUnderBand q 0| < 4 ∧ |oppositeUnderBand q 1| < 4) := by
  have h1 : |q.2 / 4| < 4 := abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  refine ⟨⟨?_, ?_⟩, fun h0 h1' => ⟨?_, ?_⟩⟩
  · rw [oppositeUnderBand_apply_zero]
    exact abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · rw [oppositeUnderBand_apply_one]
    exact h1.le
  · rw [oppositeUnderBand_apply_zero]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [oppositeUnderBand_apply_one]
    exact h1

/-- The upper band of the crossing with the other strand on top lies in the column, and away from
its two ends it stays off the faces. -/
theorem oppositeOverBand_mem_column {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    oppositeOverBand q ∈ column ∧
      (0 < q.1 → q.1 < 1 → |oppositeOverBand q 0| < 4 ∧ |oppositeOverBand q 1| < 4) := by
  have h1 : |-q.2 / 4| < 4 := abs_lt.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  refine ⟨⟨?_, ?_⟩, fun h0 h1' => ⟨?_, ?_⟩⟩
  · rw [oppositeOverBand_apply_zero]
    exact h1.le
  · rw [oppositeOverBand_apply_one]
    exact abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · rw [oppositeOverBand_apply_zero]
    exact h1
  · rw [oppositeOverBand_apply_one]
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The ends of the lower band of the crossing with the other strand on top are the intervals in
the faces `x = -4` and `x = 4`, those of the upper band of the standard crossing. -/
theorem oppositeUnderBand_ends (t : ℝ) :
    oppositeUnderBand (0, t) = xPoint (-1) (-t) ∧ oppositeUnderBand (1, t) = xPoint 1 t := by
  have h4 : hill (-4) = 0 := hill_of_one_le (by norm_num)
  have h4' : hill (8 - 4) = 0 := hill_of_one_le (by norm_num)
  constructor
  · ext i
    fin_cases i
    · simp
    · simp
    · simp [h4]
  · ext i
    fin_cases i
    · simp
      norm_num
    · simp
    · simp [h4']

/-- The ends of the upper band of the crossing with the other strand on top are the intervals in
the faces `y = -4` and `y = 4`, those of the lower band of the standard crossing. -/
theorem oppositeOverBand_ends (t : ℝ) :
    oppositeOverBand (0, t) = yPoint (-1) (-t) ∧ oppositeOverBand (1, t) = yPoint 1 t := by
  have h4 : hill (-4) = 0 := hill_of_one_le (by norm_num)
  have h4' : hill (8 - 4) = 0 := hill_of_one_le (by norm_num)
  constructor
  · ext i
    fin_cases i
    · simp
    · simp
    · simp [h4]
  · ext i
    fin_cases i
    · simp
    · simp
      norm_num
    · simp [h4']

/-- The two rectangles sweep out the part of the crossing with the other strand on top in the
column. -/
theorem image_oppositeUnderBand_union_image_oppositeOverBand :
    oppositeUnderBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        oppositeOverBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      oppositeCrossingTangle ∩ column := by
  ext p
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · have h0 : |8 * q.1 - 4| ≤ 4 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h1 : |q.2 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [oppositeUnderBand_apply_one]
        exact h1
      · rw [oppositeUnderBand_apply_two, oppositeUnderBand_apply_zero]
      · rw [oppositeUnderBand_apply_zero]
        exact h0
      · rw [oppositeUnderBand_apply_one]
        exact h1.trans (by norm_num)
    · have h0 : |8 * q.1 - 4| ≤ 4 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h1 : |-q.2 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [oppositeOverBand_apply_zero]
        exact h1
      · rw [oppositeOverBand_apply_two, oppositeOverBand_apply_one]
      · rw [oppositeOverBand_apply_zero]
        exact h1.trans (by norm_num)
      · rw [oppositeOverBand_apply_one]
        exact h0
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hc0, hc1⟩
    · left
      have h0' := abs_le.1 hc0
      have h1' := abs_le.1 h1
      refine ⟨((p 0 + 4) / 8, 4 * p 1), ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩,
        by linarith [h1'.1], by linarith [h1'.2]⟩, ?_⟩
      ext i
      fin_cases i
      · show oppositeUnderBand _ 0 = p 0
        rw [oppositeUnderBand_apply_zero]
        ring
      · show oppositeUnderBand _ 1 = p 1
        rw [oppositeUnderBand_apply_one]
        ring
      · show oppositeUnderBand _ 2 = p 2
        rw [oppositeUnderBand_apply_two, h2]
        congr 2
        ring
    · right
      have h0' := abs_le.1 hc1
      have h1' := abs_le.1 h1
      refine ⟨((p 1 + 4) / 8, -(4 * p 0)), ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩,
        by linarith [h1'.2], by linarith [h1'.1]⟩, ?_⟩
      ext i
      fin_cases i
      · show oppositeOverBand _ 0 = p 0
        rw [oppositeOverBand_apply_zero]
        ring
      · show oppositeOverBand _ 1 = p 1
        rw [oppositeOverBand_apply_one]
        ring
      · show oppositeOverBand _ 2 = p 2
        rw [oppositeOverBand_apply_two, h2]
        congr 1
        ring

/-- Outside the standard ball, the part of the crossing with the other strand on top in the
column consists of the four straight pieces. -/
theorem oppositeCrossingTangle_inter_column_diff :
    (oppositeCrossingTangle ∩ column) \ standardBall = stubs := by
  ext p
  constructor
  · rintro ⟨⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hc0, hc1⟩, hB⟩
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 0)]
      rcases lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · refine ⟨?_, Or.inl ⟨h3, hc0, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith), neg_zero]
      · linarith
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 1)]
      rcases lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · linarith
      · refine ⟨?_, Or.inr ⟨h3, hc1, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith)]
  · rintro ⟨h2, ⟨h3, h4, h1⟩ | ⟨h3, h4, h1⟩⟩
    · refine ⟨⟨Or.inl ⟨h1, ?_⟩, h4, h1.trans (by norm_num)⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith), neg_zero]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.1]
    · refine ⟨⟨Or.inr ⟨h1, ?_⟩, h1.trans (by norm_num), h4⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith)]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.2.1]

end ColumnBand

/-! ### Connected subsets of a relative framed link -/

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- A preconnected subset of a relative framed link which meets one of the closed annuli of the
link lies in this annulus: the annuli and the rectangles of the link are finitely many pairwise
disjoint closed sets. -/
theorem IsRelLinkParam.subset_band_of_isPreconnected {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {C : Set W} (hC : IsPreconnected C)
    (hsub : C ⊆ bandSet b ∪ arcSet a) {i : Fin n} (hi : (C ∩ band b i).Nonempty) :
    C ⊆ band b i := by
  have hU : IsClosed (band b i) := (h.1.isCompact_band i).isClosed
  have hVc : IsClosed ((⋃ i' ∈ ({i}ᶜ : Set (Fin n)), band b i') ∪
      ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    refine IsClosed.union ?_ ?_
    · exact (Set.toFinite _).isClosed_biUnion fun i' _ => (h.1.isCompact_band i').isClosed
    · exact isClosed_iUnion_of_finite fun j =>
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (h.2.2.1 j).continuousOn).isClosed
  have hcov : C ⊆ band b i ∪ ((⋃ i' ∈ ({i}ᶜ : Set (Fin n)), band b i') ∪
      ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    intro x hx
    rcases hsub hx with hb | ha
    · rw [bandSet_eq_iUnion, mem_iUnion] at hb
      obtain ⟨i', hi'⟩ := hb
      by_cases hii : i' = i
      · exact Or.inl (hii ▸ hi')
      · exact Or.inr (Or.inl (mem_biUnion hii hi'))
    · obtain ⟨j, s, t, hs0, hs1, ht, rfl⟩ := ha
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩))
  have hdisj : Disjoint (band b i) ((⋃ i' ∈ ({i}ᶜ : Set (Fin n)), band b i') ∪
      ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [Set.disjoint_left]
    rintro x hx (hx' | hx')
    · obtain ⟨i', hii, hi'⟩ := mem_iUnion₂.1 hx'
      exact Set.disjoint_left.1 (h.1.pairwise_disjoint_band (Ne.symm hii)) hx hi'
    · obtain ⟨j, p, hp, hpx⟩ := mem_iUnion.1 hx'
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      exact h.2.2.2.2.2.1 i j s t (abs_le.2 ht) p hp hpx.symm
  by_contra hnot
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.1 hnot
  obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1 hC) _ _ hU hVc hcov hi
    ⟨y, hy, (hcov hy).resolve_left hyn⟩
  exact Set.disjoint_left.1 hdisj hx1 hx2

/-- A preconnected subset of a relative framed link which meets one of the closed annuli of the
link lies in the interior of the region: it does not reach the framed points. -/
theorem IsRelLinkParam.subset_interior_of_isPreconnected {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {C : Set W} (hC : IsPreconnected C)
    (hsub : C ⊆ bandSet b ∪ arcSet a) {i : Fin n} (hi : (C ∩ band b i).Nonempty) :
    C ⊆ interior N := fun x hx => by
  obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := h.subset_band_of_isPreconnected hC hsub hi hx
  exact h.2.1 i s t (abs_le.2 ht)

end Connected

namespace ColumnBand

/-- Every parametrisation of the part of the standard crossing in the column, as a relative framed
link with any framed points, consists of rectangles only: a closed annulus of the link would contain
one of the two bands of the crossing, which end on the faces of the column. -/
theorem eq_zero_of_crossingTangle_inter_column {k n m : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ξ b a)
    (hL : crossingTangle ∩ column = bandSet b ∪ arcSet a) : n = 0 := by
  by_contra hn
  have h1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrect : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
  have hend : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, h1⟩
  have hx : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ band b ⟨0, Nat.pos_of_ne_zero hn⟩ :=
    ⟨(0, 0), ⟨mem_univ _, h1⟩, rfl⟩
  have hxL : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ crossingTangle ∩ column := by
    rw [hL]
    exact Or.inl ⟨_, 0, 0, by norm_num, rfl⟩
  have hunion := image_overBand_union_image_underBand
  rw [← hunion] at hxL
  rcases hxL with hx1 | hx1
  · have hint : overBand (1, 0) ∈ interior column :=
      h.subset_interior_of_isPreconnected
        (hrect.image _ contDiff_overBand.continuous.continuousOn)
        (by rw [← hL, ← hunion]; exact subset_union_left) ⟨_, hx1, hx⟩ ⟨(1, 0), hend, rfl⟩
    rw [(overBand_ends 0).2] at hint
    exact (xPoint_mem_frontier abs_one (by norm_num : |(0 : ℝ)| ≤ 1)).2 hint
  · have hint : underBand (1, 0) ∈ interior column :=
      h.subset_interior_of_isPreconnected
        (hrect.image _ contDiff_underBand.continuous.continuousOn)
        (by rw [← hL, ← hunion]; exact subset_union_right) ⟨_, hx1, hx⟩ ⟨(1, 0), hend, rfl⟩
    rw [(underBand_ends 0).2] at hint
    exact (yPoint_mem_frontier abs_one (by norm_num : |(0 : ℝ)| ≤ 1)).2 hint

/-- For every parametrisation of the part of the standard crossing in the column as a relative
framed link, no band of a standard picture is a lengthwise piece of a closed annulus of the link,
through any map: the link has no closed annulus. -/
theorem not_isCrossStrip_of_crossingTangle_inter_column {k n m : ℕ}
    {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ξ b a)
    (hL : crossingTangle ∩ column = bandSet b ∪ arcSet a)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ¬ IsCrossStrip b φ σ := by
  rintro ⟨i, -⟩
  have hn := eq_zero_of_crossingTangle_inter_column h hL
  subst hn
  exact i.elim0

end ColumnBand

end Skein
