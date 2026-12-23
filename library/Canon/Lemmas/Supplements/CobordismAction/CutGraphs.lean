import Canon.Lemmas.Supplements.CobordismAction.CutStrand

/-!
# The framed strata of the cut region in coordinates

The framed strata of the cut region consist of the points and vectors of their parametrizations: of
space for the regular part, of the heights for the strands, and single points for the beads.

## Main results

* `Supplements.mem_cutGraphs_zero_iff`: the regular part.
* `Supplements.mem_cutGraphs_two_iff`: the strands.
* `Supplements.mem_cutGraphs_three_iff`: the beads.
-/

open scoped ContDiff Topology
open Bundle CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-! ### The regular part -/

/-- The framed regular part: the images of the points and vectors of space in the orthant. -/
theorem mem_cutGraphs_zero_iff {z : (gapDatum len).toShape.Graph 0 l} :
    z ∈ cutGraphs len l 0 ↔ ∃ q ξ : Fin 3 → ℝ, 0 ≤ cutPosition q 0 ∧ 0 ≤ cutPosition q 1 ∧
      (extendZero 7 (cutPosition q), regionCollapse 1 q) = (z.1.1.1, z.1.1.2.1) ∧
      (extendZero 7 (fderiv ℝ cutPosition q ξ), fderiv ℝ (regionCollapse 1) q ξ) = z.1.2 ∧
      (⟨WithTopology.toTopology ⊥ PUnit.unit, cutFrame (cutPosition q) (regionCollapse 1 q)
        (fderiv ℝ cutPosition q ξ, fderiv ℝ (regionCollapse 1) q ξ)⟩ : TotalSpace _ _) = z.2 := by
  constructor
  · rintro ⟨⟨⟨y, p, s⟩, u⟩, ⟨⟨hx, hu⟩, h⟩, rfl⟩
    obtain ⟨q, hq⟩ := (eventually_mem_cutRegion_iff (p := (y, p)) h).self_of_nhds.1 hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    obtain ⟨ξ, rfl⟩ := (mem_verticalSpace_cutRegion_iff h u).1 hu
    exact ⟨q, ξ, h 0 (by decide), h 1 (by decide), rfl, rfl, rfl⟩
  · obtain ⟨⟨⟨y, p, s⟩, w⟩, φ⟩ := z
    rintro ⟨q, ξ, h₀, h₁, hz, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
    have h : ∀ i : Fin 7, (i : ℕ) < 3 → 0 ≤ cutPosition q i := fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      exacts [h₀, h₁, zero_le_one.trans (cutPosition_apply_two q).ge]
    exact ⟨((cutPosition q, regionCollapse 1 q, s), _), ⟨⟨(eventually_mem_cutRegion_iff
      (p := (cutPosition q, regionCollapse 1 q)) h).self_of_nhds.2 ⟨q, rfl⟩,
      (mem_verticalSpace_cutRegion_iff h _).2 ⟨ξ, rfl⟩⟩, h⟩, rfl⟩

/-! ### The strands -/

/-- The framed strands: the points of the curves in the half-space with the multiples of their
vectors. -/
theorem mem_cutGraphs_two_iff {z : (gapDatum len).toShape.Graph 2 l} :
    z ∈ cutGraphs len l 2 ↔ ∃ (v : GapStrand len) (t c : ℝ), t ∈ Set.Ioo (-2 : ℝ) 2 ∧
      0 ≤ (strandCurve v t).1 0 ∧
      (extendZero 7 (strandCurve v t).1, (strandCurve v t).2) = (z.1.1.1, z.1.1.2.1) ∧
      (extendZero 7 (c • deriv (strandCurve v) t).1, (c • deriv (strandCurve v) t).2) = z.1.2 ∧
      (⟨WithTopology.toTopology ⊥ v, strandRegionFrame (strandCurve v t).1 (strandCurve v t).2
        (c • deriv (strandCurve v) t)⟩ : TotalSpace _ _) = z.2 := by
  refine Set.mem_iUnion.trans (exists_congr fun v => ?_)
  constructor
  · rintro ⟨⟨⟨y, p, s⟩, u⟩, ⟨⟨hx, hu⟩, h⟩, rfl⟩
    obtain ⟨t, ht, hq⟩ := ((isSymmetricNear_strandCurve v).eventually_mem_iff (p := (y, p))
      (h 0 (by decide))).self_of_nhds.1 hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    obtain ⟨c, rfl⟩ := (mem_verticalSpace_cutStrand_iff ht (h 0 (by decide)) u).1 hu
    exact ⟨t, c, ht, h 0 (by decide), rfl, rfl, rfl⟩
  · obtain ⟨⟨⟨y, p, s⟩, w⟩, φ⟩ := z
    rintro ⟨t, c, ht, h₀, hz, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
    refine ⟨(((strandCurve v t).1, (strandCurve v t).2, s), _), ⟨⟨((isSymmetricNear_strandCurve
      v).eventually_mem_iff (p := strandCurve v t) h₀).self_of_nhds.2 ⟨t, ht, rfl⟩,
      (mem_verticalSpace_cutStrand_iff ht h₀ _).2 ⟨c, rfl⟩⟩, fun p hp => ?_⟩, rfl⟩
    obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
    exact h₀

/-! ### The beads -/

/-- The framed beads. -/
theorem mem_cutGraphs_three_iff {z : (gapDatum len).toShape.Graph 3 l} :
    z ∈ cutGraphs len l 3 ↔ ∃ e : GapBead len, (0, beadPoint e) = (z.1.1.1, z.1.1.2.1) ∧
      0 = z.1.2 ∧ (⟨WithTopology.toTopology ⊥ e, 0⟩ : TotalSpace _ _) = z.2 := by
  have h₀ : extendZero 7 (0 : Fin 7 → ℝ) = 0 := funext fun p => by simp [extendZero]
  refine Set.mem_iUnion.trans (exists_congr fun e => ?_)
  constructor
  · rintro ⟨⟨⟨y, p, s⟩, u⟩, ⟨⟨hx, hu⟩, -⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (show (y, p) = (0, beadPoint e) from hx)
    obtain rfl := (mem_verticalSpace_cutBead_iff u).1 hu
    exact ⟨Prod.ext h₀.symm rfl, Prod.ext h₀.symm rfl, rfl⟩
  · obtain ⟨⟨⟨y, p, s⟩, w⟩, φ⟩ := z
    rintro ⟨hz, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
    exact ⟨((0, beadPoint e, s), 0), ⟨⟨rfl, (mem_verticalSpace_cutBead_iff 0).2 rfl⟩,
      fun p hp => absurd hp (Nat.not_lt_zero _)⟩,
      Prod.ext (Prod.ext (Prod.ext h₀ rfl) (Prod.ext h₀ rfl)) rfl⟩

end Supplements
