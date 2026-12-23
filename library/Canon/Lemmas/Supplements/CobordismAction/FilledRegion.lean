import Canon.Lemmas.Supplements.CobordismAction.CutRegion
import Canon.Lemmas.Supplements.CobordismAction.PictureBord

/-!
# The strand region as a framed family over itself

Every point of the strand region has a position and an image under the collapse.  Without any
condition on the radial coordinates of the positions these points form a framed manifold over the
strand region: the cut region with its strands and beads filled again.

## Main definitions

* `Supplements.regionVector q ξ`: the vectors of this manifold.
* `Supplements.filledRegion l`: its graph.

## Main results

* `Supplements.exists_regionVector_eq`: the vectors form a space of dimension three.
-/

open scoped Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The vector of the region in the direction `ξ` at the point `q`. -/
def regionVector (q ξ : Fin 3 → ℝ) : (Fin 7 → ℝ) × (Fin 3 → ℝ) :=
  (fderiv ℝ cutPosition q ξ, fderiv ℝ (regionCollapse 1) q ξ)

/-- The graph of the framing of the strand region: its points are those of the strand region, with
their positions, over their images under the collapse. -/
def filledRegion (l : ℕ) : Set (FramedGraph l) :=
  {z | ∃ q ξ, z.1.1.1 = extendZero 7 (cutPosition q) ∧ z.1.1.2.1 = regionCollapse 1 q ∧
    z.1.2 = (extendZero 7 (regionVector q ξ).1, (regionVector q ξ).2) ∧
    z.2 = ⟨PUnit.unit, cutFrame (cutPosition q) (regionCollapse 1 q) (regionVector q ξ)⟩}

variable {q : Fin 3 → ℝ}

/-- The parametrization of the region is an immersion, so that a space of vectors of dimension three
that contains the vectors of the region consists of them. -/
theorem exists_regionVector_eq {S : Submodule ℝ ((Fin 7 → ℝ) × (Fin 3 → ℝ))}
    (hS : Module.finrank ℝ S ≤ 3) (h : ∀ ξ, regionVector q ξ ∈ S) {v : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hv : v ∈ S) : ∃ ξ, regionVector q ξ = v := by
  have hg : ∀ q, cutReturn (cutPosition q, regionCollapse 1 q) = q :=
    cutReturn_cutPosition zero_le_one le_rfl
  have h₁ := ((contDiff_cutReturn.differentiable (by simp))
    (cutPosition q, regionCollapse 1 q)).hasFDerivAt.comp q
      ((contDiff_position.differentiable (by simp)) q).hasFDerivAt
  have h₃ := h₁.unique ((hasFDerivAt_id q).congr_of_eventuallyEq (Filter.Eventually.of_forall hg))
  have hinj : Function.Injective
      (fderiv ℝ (fun q => (cutPosition q, regionCollapse 1 q)) q).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ cutReturn (cutPosition q, regionCollapse 1 q))
      fun u => congrArg (· u) h₃
  have hle : LinearMap.range
      (fderiv ℝ (fun q => (cutPosition q, regionCollapse 1 q)) q).toLinearMap ≤ S := by
    rintro _ ⟨ξ, rfl⟩
    exact (fderiv_position q ξ).symm ▸ h ξ
  have := Submodule.eq_of_le_of_finrank_le hle (hS.trans (by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp))
  obtain ⟨ξ, hξ⟩ := this.ge hv
  exact ⟨ξ, (fderiv_position q ξ).symm.trans hξ⟩

/-- Near a point the centre of the gap does not change as long as the offset is small. -/
theorem eventually_sub_gapOffset (x : ℝ) :
    ∀ᶠ y in 𝓝 x, |gapOffset y| < 1 → y - gapOffset y = x - gapOffset x := by
  filter_upwards [eventually_gapOffset x] with y hy h
  rw [hy.resolve_right fun h' => h.not_ge h'.1, gapOffset]
  ring

/-- Where the radial coordinate of a strand is less than one the offsets from the strand are
small. -/
theorem abs_gapOffset_lt_of_strand (h : cutPosition q 1 < 1) :
    |gapOffset (q 0)| < 1 ∧ |gapOffset (q 1)| < 1 := by
  have hq : q ∈ cutCore := by
    by_contra hq
    rw [cutPosition_of_notMem hq] at h
    exact absurd h (by norm_num)
  have hq : gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 3 / 4 := hq
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (gapOffset (q 1))]),
    (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (gapOffset (q 0))])⟩

end Supplements
