/-
The space of bounded paths which tend to zero at both ends of the line.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Paths which vanish at both ends

The bounded continuous paths with limit zero at both ends form a closed subspace of the bounded
paths.  It is complementary enough to the right hand sides of the equation: together they give
every bounded path.  It is the closed span of the products of a bump function of the time with a
vector of a dense set, and a multiplier with limit zero at both ends maps every bounded path
into it.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.vanishingPaths H`: the subspace.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isClosed_vanishingPaths`: it is closed.
* `FarTopology.InstantonClosed.Cylinder.rightHandSides_sup_vanishingPaths`: with the right hand
  sides it gives everything.
* `FarTopology.InstantonClosed.Cylinder.vanishingPaths_le_of_forall_smul_mem`: the bumps span it.
* `FarTopology.InstantonClosed.Cylinder.mulOp_mem_vanishingPaths`: vanishing multipliers.
-/

open Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

section Normed

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

variable (H) in
/-- The bounded paths which tend to zero at both ends. -/
def vanishingPaths : Submodule ℝ (ℝ →ᵇ H) where
  carrier := {f | Tendsto (⇑f) atTop (𝓝 0) ∧ Tendsto (⇑f) atBot (𝓝 0)}
  zero_mem' := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  add_mem' {f g} hf hg := ⟨by simpa [Pi.add_def] using hf.1.add hg.1,
    by simpa [Pi.add_def] using hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨by simpa [Pi.smul_def] using hf.1.const_smul c,
    by simpa [Pi.smul_def] using hf.2.const_smul c⟩

/-- The two limits of a vanishing path. -/
theorem mem_vanishingPaths {f : ℝ →ᵇ H} : f ∈ vanishingPaths H ↔
    Tendsto (⇑f) atTop (𝓝 0) ∧ Tendsto (⇑f) atBot (𝓝 0) :=
  Iff.rfl

omit [NormedSpace ℝ H] in
/-- The paths with limit zero along a filter are closed. -/
theorem isClosed_setOf_tendsto_zero (l : Filter ℝ) :
    IsClosed {f : ℝ →ᵇ H | Tendsto (⇑f) l (𝓝 0)} := by
  refine isClosed_iff_clusterPt.2 fun f hf => ?_
  rw [Set.mem_ofPred_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hf) (ε / 2)
    (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)] with t ht
  calc dist (f t) 0 ≤ dist (f t) (g t) + dist (g t) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add_of_le_of_lt ((BoundedContinuousFunction.dist_coe_le_dist t).trans hfg.le) ht
    _ = ε := add_halves ε

/-- **The vanishing paths are closed.** -/
theorem isClosed_vanishingPaths : IsClosed (vanishingPaths H : Set (ℝ →ᵇ H)) :=
  (isClosed_setOf_tendsto_zero atTop).inter (isClosed_setOf_tendsto_zero atBot)

/-- **The bumps span the vanishing paths.**  A closed subspace which has every product of a bump
function of the time with a vector of a dense set has every vanishing path. -/
theorem vanishingPaths_le_of_forall_smul_mem {D : Set H} (hD : Dense D)
    {T : Submodule ℝ (ℝ →ᵇ H)} (hT : IsClosed (T : Set (ℝ →ᵇ H)))
    (hmem : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v ∈ D,
      ∃ w ∈ T, ∀ t, w t = χ t • v) :
    vanishingPaths H ≤ T := by
  intro f hf
  refine hT.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, χ, v, hχ, hsupp, hv, happ⟩ :=
    exists_bump_approx hD f.continuous hf.1 hf.2 (half_pos hε)
  choose w hw hwt using fun j => hmem (χ j) (hχ j) (hsupp j) (v j) (hv j)
  refine ⟨∑ j, w j, Submodule.sum_mem _ fun j _ => hw j, ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_
  rw [dist_eq_norm, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simpa only [hwt] using happ t

/-- A multiplier with limit zero at both ends maps every bounded path to a vanishing one. -/
theorem mulOp_mem_vanishingPaths {m : ℝ →ᵇ (E →L[ℝ] H)} (hp : Tendsto (⇑m) atTop (𝓝 0))
    (hm : Tendsto (⇑m) atBot (𝓝 0)) (f : ℝ →ᵇ E) : mulOp m f ∈ vanishingPaths H := by
  have hle : ∀ t, ‖mulOp m f t‖ ≤ ‖m t‖ * ‖f‖ := fun t =>
    ((m t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg _))
  exact ⟨squeeze_zero_norm hle
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hp).mul_const ‖f‖),
    squeeze_zero_norm hle
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hm).mul_const ‖f‖)⟩

end Normed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
  {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- **Right hand sides and vanishing paths give every bounded path.**  The term of order zero has
limits with end operators at both ends. -/
theorem rightHandSides_sup_vanishingPaths (hp : IsEndOperator i A Bp Gp)
    (hm : IsEndOperator i A Bm Gm) (hBp : Tendsto B atTop (𝓝 Bp))
    (hBm : Tendsto B atBot (𝓝 Bm)) :
    rightHandSides i A B ⊔ vanishingPaths H = ⊤ :=
  eq_top_iff.2 fun f _ => by
    obtain ⟨g, hg, hlim⟩ := exists_rightHandSide_sub_tendsto_zero hp hm hBp hBm f
    rw [← add_sub_cancel g f]
    exact add_mem (Submodule.mem_sup_left hg) (Submodule.mem_sup_right hlim)

end FarTopology.InstantonClosed.Cylinder

end
