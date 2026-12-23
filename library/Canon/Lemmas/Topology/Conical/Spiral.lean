/-
Along a ray into the apex a conically smooth map has a limiting direction.
-/
import Canon.Lemmas.Topology.Conical.Calculus
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.OpenConeSpiral
import Canon.Lemmas.Topology.Stratified.OneStratum

/-!
# Rays into the apex

A conically smooth map that takes a point of the cone-locus into the cone-locus has a limiting
direction along each ray into this point: the rescaled cone coordinates of its values converge,
the radius and the point of the link together.  So a homeomorphism that turns the plane around the
origin by an angle which grows without bound towards the origin is not conically smooth, although
it preserves the distance from the origin.

* `Topology.ConicallyContDiffAlong.exists_tendsto_scale`: the limiting direction.
* `Topology.Conical.not_conicallyContDiffAlong_spiral`, `Topology.Conical.not_smoothOn_spiral`: the
  homeomorphism `r e^{iθ} ↦ r e^{i(θ + log r)}` of the cone over the circle is not conically smooth.
-/

open Filter Set Topology
open scoped NNReal

noncomputable section

namespace Topology

/-- Along the ray from a point `p` of the cone-locus through `(p, c)` the cone coordinates of the
values of a map which is `C^1` along the cone-locus, rescaled, have a limit. -/
theorem ConicallyContDiffAlong.exists_tendsto_scale {Y Z : Type} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace Z] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z} (h : ConicallyContDiffAlong 1 E F U g) (hU : IsOpen U)
    {p : E} (hp : (p, OpenCone.apex) ∈ U) (c : OpenCone Y) :
    ∃ c' : OpenCone Z,
      Tendsto (fun t : ℝ≥0 => OpenCone.scale t⁻¹ (g (p, OpenCone.scale t c)).2) (𝓝[>] 0)
        (𝓝 c') := by
  obtain ⟨-, -, Dg, -, hD⟩ := h
  refine ⟨(Dg ((p, 0), c)).2, ?_⟩
  have ht : Tendsto (fun t : ℝ≥0 => (t, ((p, (0 : E)), c))) (𝓝[>] 0)
      (𝓝[{q | 0 < q.1 ∧ (q.2.1.1, OpenCone.apex) ∈ U ∧ coneRay q ∈ U}] (0, ((p, 0), c))) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left inf_le_left, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (((tendsto_coneRay ((p, (0 : E)), c)).comp
        ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ≥0) _ rfl)).mono_left
          inf_le_left).eventually_mem (hU.mem_nhds hp)] with t ht ht'
    exact ⟨ht, hp, ht'⟩
  refine (((hD ((p, 0), c) hp).2.comp ht).snd_nhds).congr fun t => ?_
  show OpenCone.scale t⁻¹ (g (coneRay (t, ((p, (0 : E)), c)))).2 = _
  rw [coneRay, smul_zero, add_zero]

namespace Conical

/-- On the cone over the circle, the plane stratified at the origin, the homeomorphism
`r e^{iθ} ↦ r e^{i(θ + log r)}` is not `C^1` along the cone-locus: as `r` tends to `0` the angle
`θ + log r` has no limit. -/
theorem not_conicallyContDiffAlong_spiral (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × OpenCone Circle)} (hU : IsOpen U) (h0 : (0, OpenCone.apex) ∈ U) :
    ¬ ConicallyContDiffAlong 1 E E U fun z => (z.1, OpenCone.spiral z.2) := by
  intro h
  obtain ⟨c', hc⟩ := h.exists_tendsto_scale hU h0 (OpenCone.mk 1 (1 : Circle))
  have key : ∀ θ : ℝ, c' = OpenCone.mk 1 (Circle.exp θ) := fun θ => by
    let t : ℕ → ℝ≥0 := fun n => Real.toNNReal (Real.exp (θ - n * (2 * Real.pi)))
    have ht : ∀ n, 0 < t n := fun n => Real.toNNReal_pos.2 (Real.exp_pos _)
    have ht0 : Tendsto t atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht⟩
      have h1 : Tendsto (fun n : ℕ => θ - n * (2 * Real.pi)) atTop atBot :=
        tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos))
      simpa using tendsto_real_toNNReal (Real.tendsto_exp_atBot.comp h1)
    refine tendsto_nhds_unique (hc.comp ht0) (tendsto_const_nhds.congr fun n => ?_)
    have hlog : Real.log (t n) = θ - n * (2 * Real.pi) := by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
    show _ = OpenCone.scale (t n)⁻¹ (OpenCone.spiral (OpenCone.scale (t n) (OpenCone.mk 1 1)))
    rw [OpenCone.scale_mk, mul_one, OpenCone.spiral_mk, OpenCone.scale_mk,
      inv_mul_cancel₀ (ht n).ne', hlog, mul_one]
    exact congrArg (OpenCone.mk 1) (Circle.exp_eq_exp.2 ⟨n, by push_cast; ring⟩)
  rcases OpenCone.mk_eq_mk_iff.1 ((key 0).symm.trans (key Real.pi)) with ⟨-, h1⟩ | ⟨h1, -⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h2 : (1 + m * 2 : ℝ) = 0 := by
      have h3 : Real.pi * (1 + m * 2) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    have h4 : (1 + m * 2 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · exact one_ne_zero h1

/-- So it is not conically smooth, whatever the structure of the circle. -/
theorem not_smoothOn_spiral (a b : ConicallySmoothStructure (StratifiedSpace.oneStratum Circle))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ conicallySmoothLevel.SmoothOn a b E E univ fun z => (z.1, OpenCone.spiral z.2) := by
  intro h
  obtain ⟨W, hW, h0W, hk⟩ := h.exists_along 0 (mem_univ _) rfl
  exact not_conicallyContDiffAlong_spiral E (isOpen_univ.inter hW) ⟨mem_univ _, h0W⟩ (hk 1)

end Conical

end Topology
