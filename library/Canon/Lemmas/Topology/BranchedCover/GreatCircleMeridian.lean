import Canon.Lemmas.BranchedCover.FlatRemoval
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Topology.BranchedCover.Simple
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The meridians of the great circle

The meridians of the great circle of the 3-sphere are the two generators of the group of the
unknot, whatever flat chart they come from: inside the chart a small standard circle about a
point of the great circle is a power of the meridian of the chart.

* `BranchedCover.FlatChart.exists_zpow_eq`: a loop in a flat chart off the flat set is, along a
  path, a power of the meridian of the chart.
* `Knot.SphereTube.isMeridianAt_greatCircle_iff`: the meridians of the great circle.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

/-- A loop off `C` in the domain of a flat chart of `C` is conjugate, along some path off `C`, to
a power of the meridian of the chart. -/
theorem BranchedCover.FlatChart.exists_zpow_eq {Y : Type*} [TopologicalSpace Y] {C : Set Y}
    (hC : IsClosed C) (c : BranchedCover.FlatChart Y C) {z : ↥Cᶜ} (μ : Path z z)
    (hμ : ∀ t, (μ t : Y) ∈ c.source) :
    ∃ (δ : Path z c.base) (j : ℤ),
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian) ^ j := by
  obtain ⟨hpc, hgen⟩ := c.isPathConnected_inter_source_and_forall_mem_zpowers hC.isOpen_compl
    subset_rfl
  have : PathConnectedSpace ↥(Cᶜ ∩ c.source) := isPathConnected_iff_pathConnectedSpace.1 hpc
  let ι : C(↥(Cᶜ ∩ c.source), ↥Cᶜ) := ContinuousMap.inclusion inter_subset_left
  have hmem : ∀ t, (μ.map continuous_subtype_val) t ∈ Cᶜ ∩ c.source := fun t => ⟨(μ t).2, hμ t⟩
  have hmer : ∀ t, (c.meridian.map continuous_subtype_val) t ∈ Cᶜ ∩ c.source := fun t =>
    ⟨(c.meridian t).2, c.coe_circlePt_mem_source _⟩
  let μ₁ := (μ.map continuous_subtype_val).subtypeMk hmem
  let M₁ := (c.meridian.map continuous_subtype_val).subtypeMk hmer
  have hz : (z : Y) ∈ c.source := by simpa using hμ 0
  let δ₁ := PathConnectedSpace.somePath
    (⟨z, z.2, hz⟩ : ↥(Cᶜ ∩ c.source))
    ⟨c.base, c.base.2, c.coe_circlePt_mem_source 0⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen M₁ (fun _ => rfl)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ₁.symm.trans (μ₁.trans δ₁)))))
  refine ⟨δ₁.map ι.continuous, j, ?_⟩
  have h := congrArg (FundamentalGroup.map ι _) hj
  rw [map_zpow] at h
  have hμ₁ : μ₁.map ι.continuous = μ := Path.ext rfl
  have hM₁ : M₁.map ι.continuous = c.meridian := Path.ext rfl
  rw [← hμ₁, ← hM₁]
  refine Eq.trans ?_ h.symm
  show Path.Homotopic.Quotient.mk ((δ₁.map ι.continuous).symm.trans
      ((μ₁.map ι.continuous).trans (δ₁.map ι.continuous))) =
    Path.Homotopic.Quotient.mk ((δ₁.symm.trans (μ₁.trans δ₁)).map ι.continuous)
  rw [Path.map_trans, Path.map_trans]
  rfl

namespace Knot.SphereTube

/-- An element of the group of the great circle is a meridian exactly if it is one of the two
generators. -/
theorem isMeridianAt_greatCircle_iff {x : ↥greatCircle.carrierᶜ}
    (g : FundamentalGroup ↥greatCircle.carrierᶜ x) :
    IsMeridianAt greatCircle.carrier g ↔
      groupEquiv x g = Multiplicative.ofAdd 1 ∨ groupEquiv x g = Multiplicative.ofAdd (-1) := by
  -- every meridian goes once around the circle
  have key : ∀ {y : ↥greatCircle.carrierᶜ} (h : FundamentalGroup ↥greatCircle.carrierᶜ y),
      IsMeridianAt greatCircle.carrier h →
        groupEquiv y h = Multiplicative.ofAdd 1 ∨ groupEquiv y h = Multiplicative.ofAdd (-1) := by
    intro y h hh
    obtain ⟨c, γ, rfl⟩ := hh.exists_flatChart
    rw [show groupEquiv y (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) =
      groupEquiv c.base (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))
      from groupEquiv_transport γ _]
    -- the centre of the chart is a point of the circle
    have hx₀ : ((c.toHomeomorph.symm ((0 : ℂ), (0 : ℝ)) : ↥c.source) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ greatCircle.carrier := by
      rw [c.mem_iff, Homeomorph.apply_symm_apply]
    obtain ⟨i, a, ha⟩ : ∃ i a, greatCircle i a = (c.toHomeomorph.symm ((0 : ℂ), (0 : ℝ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
      obtain ⟨i, a, ha⟩ := mem_iUnion.1 hx₀
      exact ⟨i, a, ha⟩
    have ha' : tube 0 i (a, 0) ∈ c.source := by
      rw [(tube 0).core, ha]
      exact (c.toHomeomorph.symm _).2
    -- a small standard circle in the chart
    have hcont : Continuous (tubeMap 0) := (contMDiff_tubeMap 0).continuous
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_source.preimage hcont) (a, 0) ha'
    set f : unitInterval → ℂ := fun s =>
      ((ρ / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I)
    have hf : ∀ s, tubeMap 0 (a, f s) ∈ c.source := fun s => hball (by
      rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, norm_mul,
        Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith)]
      exact max_lt hρ (by linarith))
    have hoff : ∀ s, tubeMap 0 (a, f s) ∈ greatCircle.carrierᶜ := fun s hs => by
      obtain ⟨i', a', ha'⟩ := mem_iUnion.1 hs
      have h1 : tube 0 i (a, f s) = tube 0 i' (a', 0) := ha'.symm.trans ((tube 0).core i' a').symm
      simpa [f, hρ.ne'] using ((tube 0).injective h1).2.1
    have hf01 : f 1 = f 0 := by
      simp only [f, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
    let z : ↥greatCircle.carrierᶜ := ⟨tubeMap 0 (a, f 0), hoff 0⟩
    let μ : Path z z :=
      { toFun := fun s => ⟨tubeMap 0 (a, f s), hoff s⟩
        continuous_toFun := (hcont.comp (by fun_prop)).subtype_mk _
        source' := rfl
        target' := Subtype.ext (congrArg (fun w => tubeMap 0 (a, w)) hf01) }
    have htwist : ∀ w : ℂ, twist 0 (a, w) = w := fun w => by simp [twist]
    have hμ : groupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
        Multiplicative.ofAdd 1 := by
      refine (groupEquiv_eq_iff μ ⟨fun s => 2 * Real.pi * s, by fun_prop⟩
        (fun s => (rho (a, f s))⁻¹ * (ρ / 2)) (fun s => ?_) (fun s => ?_) (fun s => ?_) 1).2 ?_
      · have := rho_pos (a, f s)
        positivity
      · show (tubeMap 0 (a, f s)).1 2 = _
        rw [coe_tubeMap, tubeFun_apply_two, htwist, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re, ← mul_assoc]
        rfl
      · show (tubeMap 0 (a, f s)).1 3 = _
        rw [coe_tubeMap, tubeFun_apply_three, htwist, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_im, ← mul_assoc]
        rfl
      · simp
    obtain ⟨δ, j, hj⟩ := c.exists_zpow_eq
      greatCircle.isClosed_carrier μ hf
    have h1 := (groupEquiv_transport δ _).trans hμ
    have h2 := congrArg Multiplicative.toAdd
      (((congrArg (groupEquiv c.base) hj).trans (map_zpow _ _ _)).symm.trans h1)
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h2
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl (congrArg Multiplicative.ofAdd h)
    · exact .inr (congrArg Multiplicative.ofAdd h)
  refine ⟨key g, fun hg => ?_⟩
  obtain ⟨y, m, -, hm⟩ := (tube 0).exists_isMeridianAt 0 0
  obtain ⟨δ⟩ := (inferInstance : PathConnectedSpace greatCircle.complement).joined y x
  have hmx := hm.map_path δ
  have hinv := map_inv (groupEquiv x) (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)))
  obtain hm' | hm' := key _ hmx <;> obtain hg' | hg' := hg
  · exact (groupEquiv x).injective (hg'.trans hm'.symm) ▸ hmx
  · exact (groupEquiv x).injective (hg'.trans ((hinv.trans (congrArg _ hm')).trans rfl).symm) ▸
      hmx.inv
  · exact (groupEquiv x).injective (hg'.trans ((hinv.trans (congrArg _ hm')).trans rfl).symm) ▸
      hmx.inv
  · exact (groupEquiv x).injective (hg'.trans hm'.symm) ▸ hmx

end Knot.SphereTube
