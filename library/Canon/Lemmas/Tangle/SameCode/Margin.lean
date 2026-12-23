/-
Tangles with standard ends keep a distance from the walls of the box.
-/
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.SameCode.StandardEnds
import Canon.Tangle.Presents

/-!
# The margin of a tangle

A tangle with standard ends keeps a positive distance from the walls of its box, except for the end
pieces of its arcs, which run straight from the bottom or the top face into the inner box.

## Main definitions and results

* `TangleB.HasMargin`: the tangle keeps the distance `δ`.
* `TangleB.HasStandardEnds.eventually_hasMargin`: it does for every small `δ`.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l : ℕ} {S : TangleB k l} {δ ε : ℝ}

/-- The tangle keeps the distance `δ` from the walls of the box, except for the first and the last
piece of length `δ` of each arc, which are standard. -/
structure HasMargin (S : TangleB k l) (δ : ℝ) : Prop where
  /-- The distance is positive. -/
  pos : 0 < δ
  /-- The end pieces are short. -/
  lt : δ < 1 / 4
  /-- The ends are standard. -/
  ends : S.HasStandardEnds (2 * δ)
  /-- The tangle keeps the distance from the side walls. -/
  side : ∀ x, ∀ t ∈ familyDomain x, (S.curve x t).1 ∈ Ioo δ (S.width - δ) ∧
    (S.curve x t).2.1 ∈ Ioo (-1 + δ) (1 - δ)
  /-- The middle part of an arc keeps the distance from the bottom and the top. -/
  arc_level : ∀ i, ∀ t ∈ Ioo δ (1 - δ), (S.arc i t).2.2 ∈ Ioo δ (S.height - δ)
  /-- A closed component keeps the distance from the bottom and the top. -/
  circle_level : ∀ j t, (S.circle j t).2.2 ∈ Ioo δ (S.height - δ)

/-- A continuous positive function on a compact set of parameters exceeds every small number. -/
theorem eventually_lt_of_isCompact {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t ∈ K, 0 < f t) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ K, δ < f t := by
  obtain ⟨r, hr, h⟩ := hK.exists_forall_le' hf.continuousOn h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with δ hδ t ht using hδ.trans_le (h t ht)

/-- **A tangle with standard ends has a margin**, of every small size. -/
theorem HasStandardEnds.eventually_hasMargin (h : S.HasStandardEnds ε) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.HasMargin δ := by
  have hH := S.height_pos
  set r := min ε (min (1 / 4) (S.height / 2)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ ε := min_le_left _ _
  have hr2 : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ S.height / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the distance from the side walls
  have hside : ∀ γ : ℝ → ℝ × ℝ × ℝ, Continuous γ → (∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).1 ∧
      (γ t).1 < S.width ∧ -1 < (γ t).2.1 ∧ (γ t).2.1 < 1) → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ Ioo δ (S.width - δ) ∧ (γ t).2.1 ∈ Ioo (-1 + δ) (1 - δ) := by
    intro γ hγ hpos
    filter_upwards [eventually_lt_of_isCompact isCompact_Icc hγ.fst fun t ht => (hpos t ht).1,
      eventually_lt_of_isCompact isCompact_Icc (f := fun t => S.width - (γ t).1) (by fun_prop)
        fun t ht => sub_pos.2 (hpos t ht).2.1,
      eventually_lt_of_isCompact isCompact_Icc (f := fun t => 1 + (γ t).2.1) (by fun_prop)
        fun t ht => by linarith [(hpos t ht).2.2.1],
      eventually_lt_of_isCompact isCompact_Icc (f := fun t => 1 - (γ t).2.1) (by fun_prop)
        fun t ht => sub_pos.2 (hpos t ht).2.2.2] with δ h1 h2 h3 h4 t ht
    exact ⟨⟨h1 t ht, by linarith [h2 t ht]⟩, by linarith [h3 t ht], by linarith [h4 t ht]⟩
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (S.arc i t).1 ∧ (S.arc i t).1 < S.width ∧
      -1 < (S.arc i t).2.1 ∧ (S.arc i t).2.1 < 1 := by
    intro i t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · obtain ⟨h1, h2, h3, -⟩ := S.arc_zero_mem i
      rw [← h0, h3]
      exact ⟨h1, h2, by norm_num, by norm_num⟩
    rcases ht.2.eq_or_lt with h0' | h0'
    · obtain ⟨h1, h2, h3, -⟩ := S.arc_one_mem i
      rw [h0', h3]
      exact ⟨h1, h2, by norm_num, by norm_num⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := S.arc_mem_openBox i t ⟨h0, h0'⟩
      exact ⟨h1, h2, h3, h4⟩
  -- the distance from the bottom and the top
  have hlevel : ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), Continuous γ → (∀ t ∈ Icc a b, 0 < (γ t).2.2 ∧
      (γ t).2.2 < S.height) → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a b,
      (γ t).2.2 ∈ Ioo δ (S.height - δ) := by
    intro a b γ hγ hpos
    filter_upwards [eventually_lt_of_isCompact isCompact_Icc hγ.snd.snd fun t ht => (hpos t ht).1,
      eventually_lt_of_isCompact isCompact_Icc (f := fun t => S.height - (γ t).2.2) (by fun_prop)
        fun t ht => sub_pos.2 (hpos t ht).2] with δ h1 h2 t ht
    exact ⟨h1 t ht, by linarith [h2 t ht]⟩
  have hfract : ∀ j t, ∃ s ∈ Icc (0 : ℝ) 1, S.circle j t = S.circle j s := fun j t =>
    ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      have h := (S.circle_periodic j).sub_zsmul_eq (x := t) ⌊t⌋
      rw [zsmul_one] at h
      exact h.symm⟩
  filter_upwards [eventually_all.2 fun i => hside _ (S.arc_contDiff i).continuous (harc i),
    eventually_all.2 fun j => hside _ (S.circle_contDiff j).continuous fun t _ => by
      obtain ⟨h1, h2, h3, h4, -⟩ := S.circle_mem_openBox j t
      exact ⟨h1, h2, h3, h4⟩,
    eventually_all.2 fun i => hlevel r (1 - r) _ (S.arc_contDiff i).continuous fun t ht =>
      (S.arc_mem_openBox i t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2.2,
    eventually_all.2 fun j => hlevel 0 1 _ (S.circle_contDiff j).continuous fun t _ =>
      (S.circle_mem_openBox j t).2.2.2.2,
    Ioo_mem_nhdsGT (half_pos hr0)] with δ h1 h2 h3 h4 h5
  refine ⟨h5.1, by linarith [h5.2], h.mono (by linarith [h5.2]), ?_, fun i t ht => ?_,
    fun j t => ?_⟩
  · rintro (i | j) t ht
    · exact h1 i t ht
    · obtain ⟨s, hs, e⟩ := hfract j t
      show (S.circle j t).1 ∈ _ ∧ (S.circle j t).2.1 ∈ _
      rw [e]
      exact h2 j s hs
  · have hend : ∀ e : Fin k × Bool, ∀ τ, δ < τ → τ < r →
        (S.arc e.1 (if e.2 then 1 - τ else τ)).2.2 ∈ Ioo δ (S.height - δ) := by
      intro e τ hτ hτr
      rw [h e τ (by rw [abs_of_pos (h5.1.trans hτ)]; linarith)]
      have := h5.2
      simp only
      split_ifs
      · exact ⟨hτ, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    by_cases c1 : t < r
    · exact hend (i, false) t ht.1 c1
    by_cases c2 : 1 - t < r
    · have := hend (i, true) (1 - t) (by linarith [ht.2]) c2
      simpa using this
    · exact h3 i t ⟨by linarith, by linarith⟩
  · obtain ⟨s, hs, e⟩ := hfract j t
    rw [e]
    exact h4 j s hs

end TangleB
