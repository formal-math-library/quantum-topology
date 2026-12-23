/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.CutComplement
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.UrysohnsLemma

/-!
# The complement of a pushed surface with a slab removed

Remove from the open four-ball, in radial coordinates, a surface `F` at radius `1/2`, the radii at
least `1/2` over its boundary `C`, and a slab `Z × [1/2, 1/2 + δ]`, but keep the radius `1/2` over
an open subset `W` of `Z`.  Here `Z` is the part over `N` of a two-sided collar of `F \ C`, of
height at most one.  As the slab does not reach the sphere, nothing of the linking of `F` is lost.
Cut along the radii greater than `1/2` over `F`, the space is deformed into a star-shaped one by
pushing it off `Z` along the collar, so its group is infinite cyclic.

## Main definitions and results

* `TopologicalFour.InfiniteCyclic.slabComplement`: the space.
* `TopologicalFour.InfiniteCyclic.contractibleSpace_slab_cut`: cut along the surface it is
  contractible.
* `TopologicalFour.InfiniteCyclic.fundamentalGroup_slabComplement`: it is path connected and its
  group is infinite cyclic.
-/

open Set Metric Knot Topology
open scoped unitInterval

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {δ : ℝ} {F C Z W : Set (EuclideanSpace ℝ (Fin 3))}

/-- The points of the open ball off `F × {1/2}`, `C × [1/2, ∞)` and `Z × [1/2, 1/2 + δ]`,
together with those of `W × {1/2}`. -/
def slabComplement (δ : ℝ) (F C Z W : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ‖y‖ < 1} \ (radialChart ''
    (C ×ˢ Ici (1 / 2) ∪ Z ×ˢ Icc (1 / 2) (1 / 2 + δ) ∪ F ×ˢ {1 / 2}) \
      radialChart '' (W ×ˢ {1 / 2}))

/-- In radial coordinates of radius above `1/2` the space is the ball less `C` and the slab. -/
theorem radialChart_mem_slabComplement_iff {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 1 / 2 < r) :
    radialChart (x, r) ∈ slabComplement δ F C Z W ↔
      r < 1 ∧ x ∉ C ∧ (x ∈ Z → 1 / 2 + δ < r) := by
  have hr0 : 0 < r := by linarith
  simp only [slabComplement, mem_sdiff, mem_ofPred_eq, norm_radialChart x hr0.le]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun hx => ?_, fun hx => ?_⟩, ?_⟩
  rotate_left 2
  · rintro ⟨hxC, hxZ⟩ ⟨⟨⟨x', r'⟩, h, he⟩, -⟩
    rcases h with (⟨hx', hr' : 1 / 2 ≤ r'⟩ | ⟨hx', hr'⟩) | ⟨-, hr' : r' = 1 / 2⟩
    · exact hxC ((radialChart_injOn (by linarith) hr0 he).1 ▸ hx')
    · obtain ⟨rfl, rfl⟩ := radialChart_injOn (by linarith [hr'.1]) hr0 he
      linarith [hr'.2, hxZ hx']
    · have := (radialChart_injOn (by linarith) hr0 he).2
      linarith
  all_goals
    have hn : radialChart (x, r) ∉ radialChart '' (W ×ˢ {1 / 2}) := by
      rintro ⟨⟨x', r'⟩, ⟨-, hr' : r' = 1 / 2⟩, he⟩
      have := (radialChart_injOn (by linarith) hr0 he).2
      linarith
  · exact h ⟨⟨(x, r), Or.inl (Or.inl ⟨hx, hr.le⟩), rfl⟩, hn⟩
  · exact not_le.1 fun hle => h ⟨⟨(x, r), Or.inl (Or.inr ⟨hx, hr.le, hle⟩), rfl⟩, hn⟩

/-- Up to the radius `1/2` the space is the cut complement. -/
theorem mem_slabComplement_iff_of_le (hδ : 0 ≤ δ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : ‖y‖ ≤ 1 / 2) :
    y ∈ slabComplement δ F C Z W ↔ y ∈ cutComplement (Iio 1) F C Z W := by
  refine and_congr_right fun _ => not_congr (and_congr_left fun _ => ⟨?_, ?_⟩)
  · rintro ⟨q, (hq | hq) | hq, rfl⟩
    · exact ⟨q, Or.inl ⟨Or.inl hq.1, hq.2⟩, rfl⟩
    · exact ⟨q, Or.inl ⟨Or.inr hq.1, hq.2.1⟩, rfl⟩
    · exact ⟨q, Or.inr hq, rfl⟩
  · rintro ⟨⟨x, r⟩, ⟨hx | hx, hr : 1 / 2 ≤ r⟩ | hq, rfl⟩
    · exact ⟨(x, r), Or.inl (Or.inl ⟨hx, hr⟩), rfl⟩
    · rw [norm_radialChart x (by linarith)] at hy
      exact ⟨(x, r), Or.inl (Or.inr ⟨hx, hr, by linarith⟩), rfl⟩
    · exact ⟨(x, r), Or.inr hq, rfl⟩

/-- Where the space is cut: the radii `[1/2, 1]` over `F`, less those below `1/2 + δ` over `W`. -/
def cutLocus (δ : ℝ) (F W : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  radialChart '' (F ×ˢ Icc (1 / 2) 1) \ radialChart '' (W ×ˢ Ioo 0 (1 / 2 + δ))

/-- The cut locus is closed. -/
theorem isClosed_cutLocus (hF : IsCompact F) (hW : IsOpen W) : IsClosed (cutLocus δ F W) := by
  refine (((hF.prod isCompact_Icc).image ?_).isClosed).sdiff
    (radialChart.isOpen_image_of_subset_source (hW.prod isOpen_Ioo)
      fun q hq => ⟨mem_univ _, hq.2.1⟩)
  exact continuous_snd.smul (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_fst))

/-- In the space the cut locus is the part of radius above `1/2` over `F`. -/
theorem mem_cutLocus_iff (hWZ : W ⊆ Z) (hδ : 0 < δ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ slabComplement δ F C Z W) :
    y ∈ cutLocus δ F W ↔ 1 / 2 < ‖y‖ ∧ ∃ x ∈ F, radialChart (x, ‖y‖) = y := by
  constructor
  · rintro ⟨⟨⟨x, r⟩, ⟨hx, hr1, hr2⟩, rfl⟩, hn⟩
    have hr0 : 0 < r := by linarith [show 1 / 2 ≤ r from hr1]
    rw [norm_radialChart x hr0.le]
    refine ⟨(show 1 / 2 ≤ r from hr1).lt_of_ne fun h => hy.2
      ⟨⟨(x, r), Or.inr ⟨hx, h.symm⟩, rfl⟩, ?_⟩, x, hx, rfl⟩
    rintro ⟨⟨x', r'⟩, ⟨hx', hr' : r' = 1 / 2⟩, he⟩
    obtain ⟨rfl, rfl⟩ := radialChart_injOn (by linarith) hr0 he
    exact hn ⟨(x', r'), ⟨hx', hr0, by linarith⟩, rfl⟩
  · rintro ⟨hlt, x, hx, he⟩
    obtain ⟨h1, -, hZ⟩ := (radialChart_mem_slabComplement_iff hlt).1 (he.symm ▸ hy)
    refine ⟨⟨(x, ‖y‖), ⟨hx, hlt.le, h1.le⟩, he⟩, ?_⟩
    rintro ⟨⟨x', r'⟩, ⟨hx', hr'0, hr'⟩, he'⟩
    obtain ⟨rfl, rfl⟩ := radialChart_injOn hr'0 (by linarith) (he'.trans he.symm)
    exact absurd (hZ (hWZ hx')) (not_lt.2 hr'.le)

/-- The height moved away from zero to at least `c` in absolute value. -/
def pushOff (c u : ℝ) : ℝ := if 0 ≤ u then max u c else min u (-c)

/-- Without strength nothing moves. -/
theorem pushOff_zero (u : ℝ) : pushOff 0 u = u := by
  unfold pushOff
  split_ifs with h
  · exact max_eq_left h
  · exact min_eq_left (by linarith [not_le.1 h])

/-- The height moves at most by the strength. -/
theorem abs_pushOff_sub_le (c u : ℝ) (hc : 0 ≤ c) : |pushOff c u - u| ≤ c := by
  unfold pushOff
  split_ifs with h
  · exact abs_le.2 ⟨by linarith [le_max_left u c], sub_le_iff_le_add.2 (max_le (by linarith)
      (by linarith))⟩
  · exact abs_le.2 ⟨by rcases min_choice u (-c) with h' | h' <;> rw [h'] <;> linarith [not_le.1 h],
      by linarith [min_le_left u (-c)]⟩

/-- The height moves away from zero, to at least the strength. -/
theorem le_abs_pushOff (c u : ℝ) : c ≤ |pushOff c u| ∧ |u| ≤ |pushOff c u| := by
  unfold pushOff
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (h.trans (le_max_left u c))]
    exact ⟨le_max_right _ _, le_max_left _ _⟩
  · have hu : u < 0 := not_le.1 h
    rw [abs_of_neg hu, abs_of_neg (lt_of_le_of_lt (min_le_left _ _) hu)]
    exact ⟨le_neg.2 (min_le_right _ _), neg_le_neg (min_le_left _ _)⟩

/-- Heights of absolute value at least the strength stay. -/
theorem pushOff_of_le (c u : ℝ) (h : c ≤ |u|) : pushOff c u = u := by
  unfold pushOff
  split_ifs with hu
  · exact max_eq_left (by rwa [abs_of_nonneg hu] at h)
  · exact min_eq_left (by rw [abs_of_neg (not_le.1 hu)] at h; linarith)

/-- Moving away from zero is continuous off the points of height zero and positive strength. -/
theorem continuousOn_pushOff :
    ContinuousOn (fun q : ℝ × ℝ => pushOff q.1 q.2) {q | 0 ≤ q.1 ∧ (q.2 = 0 → q.1 = 0)} := by
  rintro ⟨c, u⟩ ⟨-, h0⟩
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine ((continuous_snd.min continuous_fst.neg).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hu] with q hq
    exact (if_neg (not_le.2 hq)).symm
  · obtain rfl : c = 0 := h0 rfl
    have hb : Filter.Tendsto (fun q : ℝ × ℝ => |q.2| + q.1)
        (𝓝[{q | 0 ≤ q.1 ∧ (q.2 = 0 → q.1 = 0)}] (0, 0)) (𝓝 0) :=
      ((continuous_snd.abs.add continuous_fst).tendsto' ((0 : ℝ), (0 : ℝ)) (0 : ℝ)
        (by simp)).mono_left nhdsWithin_le_nhds
    have h00 : pushOff ((0 : ℝ), (0 : ℝ)).1 ((0 : ℝ), (0 : ℝ)).2 = 0 := pushOff_zero 0
    rw [ContinuousWithinAt, h00]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun q hq => ?_) hb
    rw [Real.norm_eq_abs]
    linarith [abs_add_le q.2 (pushOff q.1 q.2 - q.2), abs_pushOff_sub_le q.1 q.2 hq.1,
      show |pushOff q.1 q.2| = |q.2 + (pushOff q.1 q.2 - q.2)| by rw [add_sub_cancel]]
  · refine ((continuous_snd.max continuous_fst).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hu] with q hq
    exact (if_pos hq.le).symm

variable {Φ : ↥(F \ C) × ℝ → ↥Cᶜ} {N : Set ↥(F \ C)}

/-- **Cut along the surface, the slab complement is contractible**, when the slab lies over the
part `N` of a collar, at the heights of absolute value at most one. -/
theorem contractibleSpace_slab_cut (hF : IsCompact F) (hC : IsCompact C) (hδ : 0 < δ)
    (hδ1 : 1 / 2 + δ < 1) (hΦ : IsOpenEmbedding Φ)
    (hΦ0 : ∀ p, (Φ (p, 0) : EuclideanSpace ℝ (Fin 3)) = p) (hN : IsCompact N)
    [Nonempty ↥(F \ C)] (hWZ : W ⊆ (fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) ''
      (N ×ˢ Icc (-1) 1)) :
    ContractibleSpace {y : ↥(slabComplement δ F C ((fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) ''
      (N ×ˢ Icc (-1) 1)) W) | (y : EuclideanSpace ℝ (Fin 4)) ∉ cutLocus δ F W} := by
  set Z := (fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) '' (N ×ˢ Icc (-1 : ℝ) 1) with hZdef
  set U := {y : ↥(slabComplement δ F C Z W) | (y : EuclideanSpace ℝ (Fin 4)) ∉ cutLocus δ F W}
  have : LocallyCompactSpace ↥(F \ C) := by
    have : IsLocallyClosed (F \ C) :=
      IsLocallyClosed.inter hF.isClosed.isLocallyClosed hC.isClosed.isOpen_compl.isLocallyClosed
    exact IsInducing.subtypeVal.locallyCompactSpace (by rwa [Subtype.range_coe])
  have hΦ' : IsOpenEmbedding fun q => (Φ q : EuclideanSpace ℝ (Fin 3)) :=
    hC.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp hΦ
  have hZc : IsCompact Z := (hN.prod isCompact_Icc).image hΦ'.continuous
  obtain ⟨η, hη1, -, hηs, hη01⟩ :=
    exists_continuous_one_zero_of_isCompact hN isClosed_empty (disjoint_empty N)
  let φ := hΦ'.toOpenPartialHomeomorph fun q => (Φ q : EuclideanSpace ℝ (Fin 3))
  have hφt : φ.target = range fun q => (Φ q : EuclideanSpace ℝ (Fin 3)) := by simp [φ]
  have hFu : ∀ p u, (Φ (p, u) : EuclideanSpace ℝ (Fin 3)) ∈ F → u = 0 := fun p u h =>
    (Prod.ext_iff.1 (hΦ'.injective (a₁ := (p, u)) (a₂ := (⟨_, h, (Φ (p, u)).2⟩, 0))
      (hΦ0 ⟨_, h, (Φ (p, u)).2⟩).symm)).2
  -- the points of the cut space over the collar
  have hUmem : ∀ {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ slabComplement δ F C Z W),
      y ∉ cutLocus δ F W → ∀ {p u}, y ∈ radialChart.target →
      (radialChart.symm y).1 = (Φ (p, u) : EuclideanSpace ℝ (Fin 3)) → u = 0 → ‖y‖ ≤ 1 / 2 := by
    intro y hy hyL p u hyt he hu
    refine not_lt.1 fun hlt => hyL ((mem_cutLocus_iff hWZ hδ hy).2 ⟨hlt, p, p.2.1, ?_⟩)
    rw [← hΦ0 p, ← hu, ← he]
    exact radialChart.right_inv hyt
  let w : ℝ → ℝ := fun r => 3 / 2 * max 0 (min 1 ((r - 1 / 2) / δ))
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (by norm_num) (le_max_left _ _)
  have hwlo : ∀ {r}, r ≤ 1 / 2 → w r = 0 := fun {r} hr => by
    have : (r - 1 / 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp only [w, max_eq_left (min_le_of_right_le this), mul_zero]
  have hwhi : ∀ {r}, 1 / 2 + δ < r → w r = 3 / 2 := fun {r} hr => by
    have : 1 ≤ (r - 1 / 2) / δ := (le_div_iff₀ hδ).2 (by linarith)
    simp only [w, min_eq_left this, max_eq_right (zero_le_one (α := ℝ)), mul_one]
  let str : I × U → ↥(F \ C) → ℝ := fun z p => (z.1 : ℝ) * η p * w ‖(z.2.1.1)‖
  have hstr0 : ∀ z p, 0 ≤ str z p := fun z p =>
    mul_nonneg (mul_nonneg z.1.2.1 (hη01 p).1) (hw0 _)
  let P : Set (EuclideanSpace ℝ (Fin 4)) :=
    radialChart.target ∩ radialChart.symm ⁻¹' (φ.target ×ˢ univ)
  have hPo : IsOpen P := radialChart.isOpen_inter_preimage_symm
    (φ.open_target.prod isOpen_univ)
  classical
  let g : I × U → EuclideanSpace ℝ (Fin 4) := fun z =>
    if (z.2.1.1) ∈ P then
      let q := φ.symm (radialChart.symm z.2.1.1).1
      radialChart ((Φ (q.1, pushOff (str z q.1) q.2) : EuclideanSpace ℝ (Fin 3)), ‖z.2.1.1‖)
    else z.2.1.1
  -- where nothing moves
  have hstay : ∀ z p u, z.2.1.1 ∈ radialChart.target →
      (radialChart.symm z.2.1.1).1 = (Φ (p, u) : EuclideanSpace ℝ (Fin 3)) →
      str z p ≤ |u| → g z = z.2.1.1 := by
    intro z p u hzt he h
    have hq : φ.symm (radialChart.symm z.2.1.1).1 = (p, u) := by
      rw [he]
      exact φ.left_inv (by simp [φ])
    by_cases hzP : z.2.1.1 ∈ P
    · simp only [g, if_pos hzP, hq, pushOff_of_le _ _ h, ← he]
      exact radialChart.right_inv hzt
    · exact if_neg hzP
  have hgP : ∀ z, z.2.1.1 ∈ P → ∃ p u, z.2.1.1 ∈ radialChart.target ∧
      (radialChart.symm z.2.1.1).1 = (Φ (p, u) : EuclideanSpace ℝ (Fin 3)) ∧
      g z = radialChart ((Φ (p, pushOff (str z p) u) : EuclideanSpace ℝ (Fin 3)), ‖z.2.1.1‖) :=
    fun z hz => ⟨_, _, hz.1, (φ.right_inv hz.2.1).symm, if_pos hz⟩
  have hgsmall : ∀ z, ‖z.2.1.1‖ ≤ 1 / 2 → g z = z.2.1.1 := by
    intro z hz
    by_cases hzP : z.2.1.1 ∈ P
    · obtain ⟨p, u, hzt, he, -⟩ := hgP z hzP
      exact hstay z p u hzt he (by simp [str, hwlo hz])
    · exact if_neg hzP
  -- the moved points stay in the cut space, and at full strength leave the slab
  have hg : ∀ z, g z ∈ slabComplement δ F C Z W ∧ g z ∉ cutLocus δ F W ∧
      ((z.1 : ℝ) = 1 → g z ∈ cutComplement (Iio 1) F C Z W \
        {y | 1 / 2 ≤ ‖y‖ ∧ ∃ x ∈ F \ W, radialChart (x, ‖y‖) = y}) := by
    intro z
    obtain ⟨hy, hyL⟩ := And.intro z.2.1.2 z.2.2
    rcases le_or_gt ‖z.2.1.1‖ (1 / 2) with hr | hr
    · rw [hgsmall z hr]
      refine ⟨hy, hyL, fun _ => ⟨(mem_slabComplement_iff_of_le hδ.le hr).1 hy, ?_⟩⟩
      rintro ⟨hr', x, hx, he⟩
      refine hy.2 ⟨⟨(x, _), Or.inr ⟨hx.1, le_antisymm hr hr'⟩, he⟩, ?_⟩
      rintro ⟨⟨x', r'⟩, ⟨hx', hr'' : r' = 1 / 2⟩, he'⟩
      exact hx.2 ((radialChart_injOn (by linarith) (by linarith) (he'.trans he.symm)).1 ▸ hx')
    -- a point of radius above `1/2` moved to `x'`
    suffices ∀ x', g z = radialChart (x', ‖z.2.1.1‖) → x' ∉ C → x' ∉ F →
        (x' ∈ Z → 1 / 2 + δ < ‖z.2.1.1‖ ∧ (z.1 : ℝ) ≠ 1) → g z ∈ slabComplement δ F C Z W ∧
        g z ∉ cutLocus δ F W ∧ ((z.1 : ℝ) = 1 → g z ∈ cutComplement (Iio 1) F C Z W \
          {y | 1 / 2 ≤ ‖y‖ ∧ ∃ x ∈ F \ W, radialChart (x, ‖y‖) = y}) by
      by_cases hzP : z.2.1.1 ∈ P
      · obtain ⟨p, u, hzt, he, hgz⟩ := hgP z hzP
        refine this _ hgz (Φ (p, pushOff (str z p) u)).2 (fun hx => ?_) fun hxZ => ?_
        · have := le_abs_pushOff (str z p) u
          rw [hFu _ _ hx, abs_zero] at this
          exact absurd (hUmem hy hyL hzt he (abs_nonpos_iff.1 this.2)) (not_le.2 hr)
        · obtain ⟨⟨p', u'⟩, ⟨hp', hu'⟩, he'⟩ := hxZ
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hΦ'.injective he')
          dsimp only at h₁ h₂
          subst h₁ h₂
          obtain ⟨hc, hu⟩ := le_abs_pushOff (str z p') u
          have hu1 : |pushOff (str z p') u| ≤ 1 := abs_le.2 hu'
          have hy' : z.2.1.1 = radialChart ((Φ (p', u) : EuclideanSpace ℝ (Fin 3)), ‖z.2.1.1‖) := by
            rw [← he]
            exact (radialChart.right_inv hzt).symm
          rw [hy'] at hy
          have hlt : 1 / 2 + δ < ‖z.2.1.1‖ := ((radialChart_mem_slabComplement_iff hr).1 hy).2.2
            ⟨(p', u), ⟨hp', abs_le.1 (hu.trans hu1)⟩, rfl⟩
          refine ⟨hlt, fun h1 => ?_⟩
          have : str z p' = 3 / 2 := by simp [str, h1, hη1 hp', hwhi hlt]
          linarith
      · have hgz : g z = z.2.1.1 := if_neg hzP
        by_cases hzt : z.2.1.1 ∈ radialChart.target
        · have he : radialChart ((radialChart.symm z.2.1.1).1, ‖z.2.1.1‖) = z.2.1.1 :=
            radialChart.right_inv hzt
          refine this _ (hgz.trans he.symm) ((radialChart_mem_slabComplement_iff hr).1
            (he.symm ▸ hy)).2.1 (fun hx => hyL ((mem_cutLocus_iff hWZ hδ hy).2 ⟨hr, _, hx, he⟩))
            fun hxZ => ?_
          obtain ⟨q, -, hq⟩ := hxZ
          exact absurd ⟨hzt, hφt ▸ ⟨q, hq⟩, trivial⟩ hzP
        · -- the ray through the pole
          have hno : ∀ x, radialChart (x, ‖z.2.1.1‖) ≠ z.2.1.1 := fun x h =>
            hzt (h ▸ radialChart.map_source ⟨mem_univ _, show (0 : ℝ) < ‖z.2.1.1‖ by linarith⟩)
          rw [hgz]
          refine ⟨hy, hyL, fun _ => ⟨⟨hy.1, ?_⟩, fun ⟨_, x, _, he⟩ => hno x he⟩⟩
          rintro ⟨⟨⟨x, r⟩, h, he⟩, -⟩
          have h0 : 1 / 2 ≤ r := h.elim (fun h => h.2) fun h => (show r = 1 / 2 from h.2).ge
          refine hno x ?_
          rw [← he, norm_radialChart x (by linarith)]
    intro x' hgz hC' hF' hZ'
    have hn : ‖g z‖ = ‖z.2.1.1‖ := by rw [hgz, norm_radialChart _ (norm_nonneg _)]
    have hM : g z ∈ slabComplement δ F C Z W :=
      hgz ▸ (radialChart_mem_slabComplement_iff hr).2 ⟨hy.1, hC', fun h => (hZ' h).1⟩
    refine ⟨hM, fun hL => ?_, fun h1 => ⟨?_, ?_⟩⟩
    · obtain ⟨-, x, hx, he⟩ := (mem_cutLocus_iff hWZ hδ hM).1 hL
      exact hF' ((radialChart_injOn (by linarith) (by linarith) (he.trans hgz)).1 ▸ hx)
    · rw [hgz]
      exact (radialChart_mem_cutComplement_iff hr).2
        ⟨hy.1, fun h => h.elim hC' fun h => (hZ' h).2 h1⟩
    · rintro ⟨-, x, hx, he⟩
      exact hF' ((radialChart_injOn (by linarith) (by linarith) (he.trans hgz)).1 ▸ hx.1)
  -- continuity
  have hKc : IsCompact ((fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) ''
      (tsupport η ×ˢ Icc (-2) 2)) := (hηs.prod isCompact_Icc).image hΦ'.continuous
  have hgc : Continuous g := by
    set K := radialChart '' (((fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) ''
      (tsupport η ×ˢ Icc (-2 : ℝ) 2)) ×ˢ Icc (1 / 2) 1) with hK
    have hKcl : IsClosed K := ((hKc.prod isCompact_Icc).image (continuous_snd.smul
      (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_fst)))).isClosed
    have hval : Continuous fun z : I × U => z.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.2.1.1 ∈ P
    · have hP' : (fun z : I × U => z.2.1.1) ⁻¹' P ∈ 𝓝 z := (hPo.preimage hval).mem_nhds hz
      have hq : ContinuousOn (fun z : I × U => φ.symm (radialChart.symm z.2.1.1).1)
          ((fun z : I × U => z.2.1.1) ⁻¹' P) :=
        φ.continuousOn_symm.comp ((radialChart.continuousOn_symm.comp hval.continuousOn
          fun _ h => h.1).fst) fun _ h => h.2.1
      have hs : ContinuousOn (fun z : I × U => (str z (φ.symm (radialChart.symm z.2.1.1).1).1,
          (φ.symm (radialChart.symm z.2.1.1).1).2)) ((fun z : I × U => z.2.1.1) ⁻¹' P) := by
        refine ContinuousOn.prodMk ?_ hq.snd
        exact ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
          (η.continuous.comp_continuousOn hq.fst)).mul
            (hwc.comp hval.norm).continuousOn
      have hmaps : MapsTo (fun z : I × U => (str z (φ.symm (radialChart.symm z.2.1.1).1).1,
          (φ.symm (radialChart.symm z.2.1.1).1).2)) ((fun z : I × U => z.2.1.1) ⁻¹' P)
          {q | 0 ≤ q.1 ∧ (q.2 = 0 → q.1 = 0)} := fun z hz => ⟨hstr0 _ _, fun h => by
        simp [str, hwlo (hUmem z.2.1.2 z.2.2 hz.1 (φ.right_inv hz.2.1).symm h)]⟩
      exact (((continuous_snd.smul (continuous_subtype_val.comp (continuous_stereoInv.comp
        continuous_fst))).comp_continuousOn ((hΦ'.continuous.comp_continuousOn (hq.fst.prodMk
          (continuousOn_pushOff.comp hs hmaps))).prodMk hval.norm.continuousOn)).congr
            fun v hv => if_pos hv).continuousAt hP'
    · -- off the compact part of the collar nothing moves
      have hzK : z.2.1.1 ∉ K := by
        rintro ⟨⟨x, r⟩, ⟨⟨q, -, rfl⟩, hr⟩, he⟩
        have hr0 : 0 < r := by linarith [hr.1]
        have hsrc : ((Φ q : EuclideanSpace ℝ (Fin 3)), r) ∈ radialChart.source := ⟨mem_univ _, hr0⟩
        refine hz (he ▸ ⟨radialChart.map_source hsrc, ?_⟩)
        rw [mem_preimage, radialChart.left_inv hsrc, hφt]
        exact ⟨mem_range_self q, trivial⟩
      refine hval.continuousAt.congr ?_
      filter_upwards [(hKcl.isOpen_compl.preimage hval).mem_nhds hzK] with v hv
      by_cases hvP : v.2.1.1 ∈ P
      · rcases le_or_gt ‖v.2.1.1‖ (1 / 2) with hr | hr
        · exact (hgsmall v hr).symm
        obtain ⟨p, u, hvt, he, -⟩ := hgP v hvP
        refine (hstay v p u hvt he ?_).symm
        by_cases hp : p ∈ tsupport η
        · by_contra hlt
          have h2 : str v p ≤ 2 := by
            have h1 : max 0 (min 1 ((‖v.2.1.1‖ - 1 / 2) / δ)) ≤ 1 :=
              max_le zero_le_one (min_le_left _ _)
            have h3 : (v.1 : ℝ) * η p ≤ 1 :=
              mul_le_one₀ v.1.2.2 (hη01 p).1 (hη01 p).2
            have h4 : str v p ≤ 1 * w ‖v.2.1.1‖ := mul_le_mul_of_nonneg_right h3 (hw0 _)
            simp only [w] at h4
            linarith
          refine hv ⟨(_, ‖v.2.1.1‖), ⟨⟨(p, u), ⟨hp, abs_le.1 ((not_le.1 hlt).le.trans h2)⟩,
            he.symm⟩, hr.le, v.2.1.2.1.le⟩, radialChart.right_inv hvt⟩
        · simp [str, image_eq_zero_of_notMem_tsupport hp]
      · exact (if_neg hvP).symm
  -- the deformation
  let G : I × U → U := fun z => ⟨⟨g z, (hg z).1⟩, (hg z).2.1⟩
  have hGc : Continuous G := (hgc.subtype_mk _).subtype_mk _
  have hG0 : ∀ y, G (0, y) = y := fun y => by
    refine Subtype.ext (Subtype.ext ?_)
    show g (0, y) = _
    by_cases hP : y.1.1 ∈ P
    · obtain ⟨p, u, hyt, he, -⟩ := hgP (0, y) hP
      exact hstay (0, y) p u hyt he (by simp [str])
    · exact if_neg hP
  set S := cutComplement (Iio 1) F C Z W \
    {y | 1 / 2 ≤ ‖y‖ ∧ ∃ x ∈ F \ W, radialChart (x, ‖y‖) = y} with hS
  have hSU : ∀ y ∈ S, y ∈ slabComplement δ F C Z W ∧ y ∉ cutLocus δ F W := by
    intro y hy
    have hM : y ∈ slabComplement δ F C Z W := by
      refine ⟨hy.1.1, fun h => hy.1.2 ⟨?_, h.2⟩⟩
      exact image_mono (union_subset (union_subset
        ((prod_mono subset_union_left le_rfl).trans subset_union_left)
        ((prod_mono subset_union_right Icc_subset_Ici_self).trans subset_union_left))
        subset_union_right) h.1
    refine ⟨hM, fun hL => ?_⟩
    obtain ⟨hr, x, hx, he⟩ := (mem_cutLocus_iff hWZ hδ hM).1 hL
    refine hy.2 ⟨hr.le, x, ⟨hx, fun hxW => ?_⟩, he⟩
    exact ((radialChart_mem_cutComplement_iff hr).1 (he.symm ▸ hy.1)).2 (Or.inr (hWZ hxW))
  have hS0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ S := by
    refine ⟨⟨by simp, ?_⟩, fun h => ?_⟩
    · rintro ⟨⟨⟨x, r⟩, h, he⟩, -⟩
      have hr : 1 / 2 ≤ r := h.elim (fun h => h.2) fun h => (show r = 1 / 2 from h.2).ge
      have := norm_radialChart x (show 0 ≤ r by linarith)
      rw [he, norm_zero] at this
      linarith
    · have : (1 : ℝ) / 2 ≤ ‖(0 : EuclideanSpace ℝ (Fin 4))‖ := h.1
      norm_num at this
  have : ContractibleSpace S :=
    (starConvex_cut (F := F) (C := C) (fun r hr r' _ h => lt_of_le_of_lt h hr)
      hWZ).contractibleSpace ⟨0, hS0⟩
  let ρ : C(U, S) := ⟨fun y => ⟨g (1, y), (hg (1, y)).2.2 rfl⟩,
    (hgc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let ι : C(S, U) := ⟨fun y => ⟨⟨y, (hSU y y.2).1⟩, (hSU y y.2).2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨c, hc⟩ := ((contractible_iff_id_nullhomotopic S).1 inferInstance).comp_left ρ
  refine ⟨ι c, ?_⟩
  have h1 : ContinuousMap.Homotopic (ContinuousMap.id U) (ι.comp ρ) :=
    ⟨{ toFun := G, continuous_toFun := hGc, map_zero_left := hG0, map_one_left := fun y => rfl }⟩
  have h2 : ContinuousMap.Homotopic (ι.comp ρ) (ι.comp (ContinuousMap.const _ c)) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) (by simpa using hc)
  exact h1.trans h2

/-- **The group of the slab complement is infinite cyclic.** -/
theorem fundamentalGroup_slabComplement (hF : IsCompact F) (hC : IsCompact C) (hδ : 0 < δ)
    (hδ1 : 1 / 2 + δ < 1) (hΦ : IsOpenEmbedding Φ)
    (hΦ0 : ∀ p, (Φ (p, 0) : EuclideanSpace ℝ (Fin 3)) = p) (hN : IsCompact N) (hW : IsOpen W)
    (hWZ : W ⊆ (fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) '' (N ×ˢ Icc (-1) 1))
    (hB : IsPathConnected (F \ C)) :
    IsPathConnected
        (slabComplement δ F C ((fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) '' (N ×ˢ Icc (-1) 1))
          W) ∧
      ∀ x : ↥(slabComplement δ F C
          ((fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) '' (N ×ˢ Icc (-1) 1)) W),
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  set Z := (fun q => (Φ q : EuclideanSpace ℝ (Fin 3))) '' (N ×ˢ Icc (-1 : ℝ) 1) with hZdef
  set M := slabComplement δ F C Z W
  have hne : Nonempty ↥(F \ C) := hB.nonempty.to_subtype
  have hFC : PathConnectedSpace ↥(F \ C) := isPathConnected_iff_pathConnectedSpace.1 hB
  have hΦ' : IsOpenEmbedding fun q => (Φ q : EuclideanSpace ℝ (Fin 3)) :=
    hC.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp hΦ
  set B : Set (↥(F \ C) × ℝ) :=
    {b | 1 / 2 < b.2 ∧ b.2 < 1 ∧ (b.1 ∈ N → 1 / 2 + δ < b.2)} with hBdef
  have hBo : IsOpen B := by
    have : B = (univ ×ˢ Ioo (1 / 2) 1) ∩ (N ×ˢ Iic (1 / 2 + δ))ᶜ := by
      ext b
      simp [hBdef, and_assoc, not_and]
    rw [this]
    exact (isOpen_univ.prod isOpen_Ioo).inter (hN.isClosed.prod isClosed_Iic).isOpen_compl
  have hmem : ∀ q : B × ℝ,
      radialChart ((Φ (q.1.1.1, q.2) : EuclideanSpace ℝ (Fin 3)), q.1.1.2) ∈ M := by
    rintro ⟨⟨⟨p, r⟩, hr1, hr2, hr3⟩, t⟩
    refine (radialChart_mem_slabComplement_iff hr1).2 ⟨hr2, (Φ (p, t)).2, fun hx => ?_⟩
    obtain ⟨⟨p', t'⟩, ⟨hp', -⟩, he⟩ := hx
    exact hr3 ((Prod.ext_iff.1 (hΦ'.injective he)).1 ▸ hp')
  let Ψ : B × ℝ → M := fun q => ⟨_, hmem q⟩
  have hf : IsOpenEmbedding fun q : B × ℝ =>
      (⟨((Φ (q.1.1.1, q.2) : EuclideanSpace ℝ (Fin 3)), q.1.1.2),
        mem_univ _, lt_trans (by norm_num) q.1.2.1⟩ : radialChart.source) := by
    refine IsOpenEmbedding.of_comp _ radialChart.open_source.isOpenEmbedding_subtypeVal ?_
    exact ((hΦ'.prodMap IsOpenEmbedding.id).comp
      ((((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
        (Homeomorph.prodComm _ _))).trans (Homeomorph.prodAssoc _ _ _).symm).isOpenEmbedding)).comp
          (hBo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  have hΨ0 : IsOpenEmbedding fun q => (Ψ q : EuclideanSpace ℝ (Fin 4)) :=
    radialChart.isOpenEmbedding_restrict.comp hf
  have hΨ : IsOpenEmbedding Ψ := by
    refine ⟨hΨ0.isEmbedding.codRestrict _ _, ?_⟩
    have : range Ψ = Subtype.val ⁻¹' range fun q => (Ψ q : EuclideanSpace ℝ (Fin 4)) :=
      ext fun y => ⟨fun ⟨q, h⟩ => ⟨q, congrArg Subtype.val h⟩, fun ⟨q, h⟩ => ⟨q, Subtype.ext h⟩⟩
    rw [this]
    exact hΨ0.isOpen_range.preimage continuous_subtype_val
  set U : Set M := {y | (y : EuclideanSpace ℝ (Fin 4)) ∉ cutLocus δ F W}
  have hUo : IsOpen U := (isClosed_cutLocus hF hW).isOpen_compl.preimage continuous_subtype_val
  have hcut : Uᶜ = Ψ '' {z | z.2 = 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hr, x, hx, he⟩ := (mem_cutLocus_iff hWZ hδ y.2).1 (not_not.1 hy)
      obtain ⟨h1, h2, h3⟩ := (radialChart_mem_slabComplement_iff hr).1 (he.symm ▸ y.2)
      refine ⟨(⟨(⟨x, hx, h2⟩, _), hr, h1, fun hp => h3 ⟨(_, 0), ⟨hp, by norm_num⟩, hΦ0 _⟩⟩, 0),
        rfl, Subtype.ext ?_⟩
      show radialChart ((Φ _ : EuclideanSpace ℝ (Fin 3)), _) = _
      rw [hΦ0]
      exact he
    · rintro ⟨⟨b, t⟩, ht, rfl⟩
      obtain rfl : t = 0 := ht
      refine not_not.2 ((mem_cutLocus_iff hWZ hδ (Ψ (b, 0)).2).2 ?_)
      have hn : ‖(Ψ (b, 0)).1‖ = b.1.2 := norm_radialChart _ (by linarith [b.2.1])
      rw [hn]
      exact ⟨b.2.1, b.1.1, b.1.1.2.1, by rw [← hΦ0 b.1.1]⟩
  have : PathConnectedSpace B := by
    obtain ⟨p₀⟩ := hne
    obtain ⟨R, hR1, hR2⟩ := exists_between hδ1
    refine isPathConnected_iff_pathConnectedSpace.1
      ⟨(p₀, R), ⟨by linarith, hR2, fun _ => hR1⟩, fun {b} hb => ?_⟩
    refine (JoinedIn.symm ?_)
    refine JoinedIn.trans (y := (b.1, R)) ?_ ⟨((PathConnectedSpace.somePath b.1 p₀).prod
      (Path.refl R)), fun t => ⟨by show 1 / 2 < R; linarith, hR2, fun _ => hR1⟩⟩
    obtain ⟨h1, h2, h3⟩ := hb
    refine (show JoinedIn {r : ℝ | 1 / 2 < r ∧ r < 1 ∧ (b.1 ∈ N → 1 / 2 + δ < r)} b.2 R from ?_).map
      (f := fun r => (b.1, r)) (by fun_prop) |>.mono (by rintro _ ⟨r, hr, rfl⟩; exact hr)
    have hoc : {r : ℝ | 1 / 2 < r ∧ r < 1 ∧ (b.1 ∈ N → 1 / 2 + δ < r)}.OrdConnected :=
      ⟨fun u hu v hv w hw => ⟨lt_of_lt_of_le hu.1 hw.1, lt_of_le_of_lt hw.2 hv.2.1,
        fun h => lt_of_lt_of_le (hu.2.2 h) hw.1⟩⟩
    exact (hoc.convex.isPathConnected ⟨R, by linarith, hR2, fun _ => hR1⟩).joinedIn
      _ ⟨h1, h2, h3⟩ _ ⟨by linarith, hR2, fun _ => hR1⟩
  have := contractibleSpace_slab_cut hF hC hδ hδ1 hΦ hΦ0 hN hWZ
  obtain ⟨hc, hg⟩ := fundamentalGroup_of_collar hΨ hUo hcut
  exact ⟨isPathConnected_iff_pathConnectedSpace.2 hc, hg⟩

end TopologicalFour.InfiniteCyclic
