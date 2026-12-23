/-
Smooth loops in the class of a loop of an open set of a normed space.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth loops in an open set

A loop in an open set of a normed space is homotopic there to a smooth one that rests at the base
point near both ends: squeeze it into the middle of the interval, approximate it smoothly and move
it along segments.

## Main results

* `FarTopology.Rank.exists_smooth_loop`: the smooth loop.
-/

open Set Metric Topology Filter
open scoped unitInterval ContDiff

noncomputable section

namespace FarTopology.Rank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A loop of an open set is homotopic in it to one given by a smooth map of the line that rests
at the base point outside the interval. -/
theorem exists_smooth_loop {V : Set E} (hV : IsOpen V) {b : E} (l : Path b b)
    (hl : ∀ t, l t ∈ V) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ (∀ u ≤ 0, f u = b) ∧ (∀ u, 1 ≤ u → f u = b) ∧
      (∀ u, f u ∈ V) ∧ ∃ (l' : Path b b) (hl' : ∀ t, l' t ∈ V),
        (∀ t : I, l' t = f t) ∧ (l.subtypeMk hl).Homotopic (l'.subtypeMk hl') := by
  set c : ℝ → E := fun u => l.extend (3 * u - 1) with hc
  have hcc : Continuous c := l.continuous_extend.comp (by fun_prop)
  have hc0 : ∀ u ≤ 1 / 3, c u = b := fun u hu => l.extend_of_le_zero (by linarith)
  have hc1 : ∀ u, 2 / 3 ≤ u → c u = b := fun u hu => l.extend_of_one_le (by linarith)
  have hcrange : range c ⊆ range l := by
    rw [← l.extend_range]
    exact range_comp_subset_range (fun u => 3 * u - 1) l.extend
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_range l.continuous).exists_thickening_subset_open hV
    (range_subset_iff.2 hl)
  have hcflat : ContDiffOn ℝ ∞ c (Iio (1 / 3) ∪ Ioi (2 / 3)) :=
    (contDiffOn_const (c := b)).congr fun u hu =>
      hu.elim (fun h => hc0 u (le_of_lt h)) fun h => hc1 u (le_of_lt h)
  obtain ⟨f, hf, hfd, hfS, -⟩ := hcc.exists_contDiff_approx_and_eqOn (ε := fun _ => δ) ⊤
    continuous_const (fun _ => hδ) (isClosed_Iic.union isClosed_Ici)
    (S := Iic (0 : ℝ) ∪ Ici 1) (U := Iio (1 / 3) ∪ Ioi (2 / 3))
    ((isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.2 (union_subset_union
      (fun x (hx : x ≤ 0) => show x < 1 / 3 by linarith)
      fun x (hx : 1 ≤ x) => show 2 / 3 < x by linarith))
    hcflat
  have hf0 : ∀ u ≤ 0, f u = b := fun u hu => (hfS (.inl hu)).trans (hc0 u (by linarith))
  have hf1 : ∀ u, 1 ≤ u → f u = b := fun u hu => (hfS (.inr hu)).trans (hc1 u (by linarith))
  have hseg : ∀ u : ℝ, ∀ y, dist y (c u) < δ → y ∈ V := fun u y hy =>
    hδV (mem_thickening_iff.2 ⟨c u, hcrange (mem_range_self u), hy⟩)
  have hfV : ∀ u, f u ∈ V := fun u => hseg u _ (hfd u)
  let l' : Path b b :=
    { toFun := fun t => f t
      continuous_toFun := hf.continuous.comp continuous_subtype_val
      source' := hf0 _ le_rfl
      target' := hf1 _ le_rfl }
  refine ⟨f, hf, hf0, hf1, hfV, l', fun t => hfV t, fun t => rfl, ?_⟩
  let σ₀ : I → I := fun t => Set.projIcc 0 1 zero_le_one (3 * t - 1)
  have hσ0 : σ₀ 0 = 0 := Set.projIcc_of_le_left _ (by norm_num)
  have hσ1 : σ₀ 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)
  refine (Path.Homotopic.trans ⟨Path.Homotopy.reparam (l.subtypeMk hl) σ₀ (by fun_prop) hσ0 hσ1⟩ ?_)
  have hmem : ∀ p : I × I, (1 - (p.1 : ℝ)) • c p.2 + (p.1 : ℝ) • f p.2 ∈ V := fun p => by
    refine hseg p.2 _ ?_
    have h : (1 - (p.1 : ℝ)) • c p.2 + (p.1 : ℝ) • f p.2 - c p.2 =
        (p.1 : ℝ) • (f p.2 - c p.2) := by module
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg p.1.2.1]
    calc (p.1 : ℝ) * ‖f p.2 - c p.2‖ ≤ 1 * ‖f p.2 - c p.2‖ :=
          mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
      _ < δ := by rw [one_mul, ← dist_eq_norm]; exact hfd _
  refine ⟨{
    toFun := fun p => ⟨_, hmem p⟩
    continuous_toFun := ?_
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun t u hu => Subtype.ext ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcc.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hf.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  · show (1 - ((0 : I) : ℝ)) • c t + ((0 : I) : ℝ) • f t = l (σ₀ t)
    simp [hc, σ₀, IccExtend, Path.extend]
  · show (1 - ((1 : I) : ℝ)) • c t + ((1 : I) : ℝ) • f t = f t
    simp
  · show (1 - (t : ℝ)) • c u + (t : ℝ) • f u = l (σ₀ u)
    rcases hu with rfl | rfl
    · rw [hσ0, l.source, hc0 _ (by norm_num), hf0 _ (by simp)]
      module
    · rw [hσ1, l.target, hc1 _ (by norm_num), hf1 _ (by simp)]
      module

end FarTopology.Rank
