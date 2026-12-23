/-
The curves of the chart over the paths of a junction stay away from its two corners.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionFamily

/-!
# The paths of a junction stay away from the corners

In the junction of a chord with the two legs of its arc, `RibbonGraphB.ArcJunction`, the paths
`J.path u` for `u ∈ [0, 1]` run in the unit square from the point `(x₀, 0)` of the bottom base
to the point `(x₁, 1)` of the top base, with increasing height. The chart `J.K` is injective on
the square, and it carries the two end points to the two corners of the junction, the points
`J.γ J.lo` and `J.γ J.hi` at which the arc enters and leaves the square. So the curves of the
chart over the paths meet a corner only at the end of the parameter interval, and by compactness
they stay at a positive distance from it on the rest of the interval, uniformly in `u`.

## Main statements

* `RibbonGraphB.ArcJunction.exists_forall_le_dist_bot`: away from the parameter `J.lo` the
  curves of the chart over the paths stay away from the bottom corner.
* `RibbonGraphB.ArcJunction.exists_forall_le_dist_top`: away from the parameter `J.hi` they
  stay away from the top corner.
-/

open Set

namespace RibbonGraphB

namespace ArcJunction

variable (J : ArcJunction)

/-- The curves of the chart over the paths, away from the bottom corner, stay away from the
bottom corner: for `η > 0` there is `d > 0` such that for every `u ∈ [0, 1]` the points of the
curve `v ↦ J.K (J.path u v)` with `v ∈ [J.lo + η, J.hi]` are at a distance at least `d` from
`J.γ J.lo`. -/
theorem exists_forall_le_dist_bot {η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (J.lo + η) J.hi,
      d ≤ dist (J.K (J.path u v)) (J.γ J.lo) := by
  have hγ : J.γ J.lo = J.K (J.x₀, 0) := by
    rw [J.arc J.lo J.lo_mem, J.Q_lo]
    simp [chord]
  have hcont : Continuous fun z : ℝ × ℝ => dist (J.K (J.path z.1 z.2)) (J.γ J.lo) :=
    (J.contDiff_K.continuous.comp J.contDiff_path.continuous).dist continuous_const
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (J.lo + η) J.hi,
      0 < dist (J.K (J.path z.1 z.2)) (J.γ J.lo) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    have hv' : v ∈ Icc J.lo J.hi := ⟨by linarith [hv.1], hv.2⟩
    rw [dist_pos, hγ, ← J.path_lo u]
    intro h
    have h1 := J.injOn_K (J.path_mem_unitSquare hu' hv') (J.path_mem_unitSquare hu' J.lo_mem) h
    have h2 : (J.path u v).2 = (J.path u J.lo).2 := congrArg Prod.snd h1
    have h3 : v = J.lo := (J.strictMonoOn_path_snd hu').injOn hv' J.lo_mem h2
    have h4 : J.lo + η ≤ v := hv.1
    linarith
  by_cases hne : (Icc (0 : ℝ) 1 ×ˢ Icc (J.lo + η) J.hi).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont.continuousOn
    exact ⟨_, hpos z₀ hz₀, fun u hu v hv => isMinOn_iff.1 hmin (u, v) ⟨hu, hv⟩⟩
  · exact ⟨1, one_pos, fun u hu v hv => absurd ⟨(u, v), hu, hv⟩ hne⟩

/-- The curves of the chart over the paths, away from the top corner, stay away from the top
corner: for `η > 0` there is `d > 0` such that for every `u ∈ [0, 1]` the points of the curve
`v ↦ J.K (J.path u v)` with `v ∈ [J.lo, J.hi - η]` are at a distance at least `d` from
`J.γ J.hi`. -/
theorem exists_forall_le_dist_top {η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc J.lo (J.hi - η),
      d ≤ dist (J.K (J.path u v)) (J.γ J.hi) := by
  have hγ : J.γ J.hi = J.K (J.x₁, 1) := by
    rw [J.arc J.hi J.hi_mem, J.Q_hi]
    simp [chord]
  have hcont : Continuous fun z : ℝ × ℝ => dist (J.K (J.path z.1 z.2)) (J.γ J.hi) :=
    (J.contDiff_K.continuous.comp J.contDiff_path.continuous).dist continuous_const
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc J.lo (J.hi - η),
      0 < dist (J.K (J.path z.1 z.2)) (J.γ J.hi) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    have hv' : v ∈ Icc J.lo J.hi := ⟨hv.1, by linarith [hv.2]⟩
    rw [dist_pos, hγ, ← J.path_hi u]
    intro h
    have h1 := J.injOn_K (J.path_mem_unitSquare hu' hv') (J.path_mem_unitSquare hu' J.hi_mem) h
    have h2 : (J.path u v).2 = (J.path u J.hi).2 := congrArg Prod.snd h1
    have h3 : v = J.hi := (J.strictMonoOn_path_snd hu').injOn hv' J.hi_mem h2
    have h4 : v ≤ J.hi - η := hv.2
    linarith
  by_cases hne : (Icc (0 : ℝ) 1 ×ˢ Icc J.lo (J.hi - η)).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont.continuousOn
    exact ⟨_, hpos z₀ hz₀, fun u hu v hv => isMinOn_iff.1 hmin (u, v) ⟨hu, hv⟩⟩
  · exact ⟨1, one_pos, fun u hu v hv => absurd ⟨(u, v), hu, hv⟩ hne⟩

end ArcJunction

end RibbonGraphB
