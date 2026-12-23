/-
A motion of the sphere with one point whose central term is not zero.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.RegularTuple
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms.Bend
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# The central term on the sphere

In the bent coordinate `ξ = z / (1 + z²)` the normalised connection of the sphere has constant
term six, and the field `z⁻¹ d/dz` moves the constant path with a simple pole of residue one.
So the central term of this motion is `c / 2`: a vacuum is covariantly constant along the constant
path exactly because the Sugawara operator of the motion multiplies it by `-c / 2`.

## Main results

* `FarTopology.ConformalBlocks.OnePointSphere.exists_isMotion_bentCurve`: the motion.
* `FarTopology.ConformalBlocks.OnePointSphere.exists_isHorizontal_bentCurve`: the vacuum, constant
  along it, with the value of the Sugawara operator.
-/

open Set Filter BordismB CFT HahnSeries
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks.OnePointSphere

open SphereDifferentials (bend bendChange coordinate isChange_bend zChart wChart origin)

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace
  SphereDifferentials.sphereChartedSpace

/-- The sphere with one marked point and the bent coordinate there. -/
def bentCurve : PointedCurve surface 0 where
  complexStructure := complexStructure
  insertion := ⟨⟨⟨fun _ => pole, Function.injective_of_subsingleton _⟩,
    fun _ => coordinate bendChange⟩, fun _ => isChange_bend.isChartAt⟩
  point_inl := curve.point_inl
  exists_point_mem := curve.exists_point_mem
  coord_ray := by
    intro p v hv hp
    obtain rfl : p = ⟨pole, Finset.mem_singleton_self _⟩ :=
      Subtype.ext (Finset.mem_singleton.1 p.2)
    have h := SphereDifferentials.mfderiv_of_eventuallyEq_comp (F := coordinate bendChange)
      (g := bend) (SphereDifferentials.mdifferentiableAt_chart
        SphereDifferentials.mem_zChart_maximalAtlas SphereDifferentials.origin_mem)
      (by rw [SphereDifferentials.zChart_origin]
          exact SphereDifferentials.hasStrictDerivAt_bend.hasDerivAt.differentiableAt)
      (Eventually.of_forall fun y => rfl) v
    rw [SphereDifferentials.zChart_origin,
      SphereDifferentials.hasStrictDerivAt_bend.hasDerivAt.deriv, one_mul] at h
    have hc := curve.coord_ray ⟨pole, Finset.mem_singleton_self _⟩ v hv hp
    exact ⟨(congrArg Complex.im h).trans hc.1, hc.2.trans_eq (congrArg Complex.re h).symm⟩

/-- In the bent coordinate the normalised connection has constant term six and no pole. -/
theorem exists_isNormalisedConnectionAt_bentCurve :
    ∃ σ, IsNormalisedConnectionAt bentCurve σ ∧
      ∀ i, (∀ k < 0, (σ i).coeff k = 0) ∧ (σ i).coeff 0 = 6 := by
  obtain ⟨η, c, hc, a0, -⟩ := SphereDifferentials.exists_forms_bend
  let F : ℤ → ℂ := fun k => if k < 0 then 0
    else 6 * ∑ m ∈ Finset.range (k.toNat + 1), (m + 1 : ℂ) * (c m).coeff (k - m)
  have hF : BddBelow (Function.support F) :=
    ⟨0, fun k hk => le_of_not_gt fun hlt => hk (if_pos hlt)⟩
  refine ⟨fun _ => HahnSeries.ofSuppBddBelow F hF, fun i => ⟨isChange_bend.isChartAt, η, c,
    fun m => ?_, fun k hk => if_pos hk, fun k => ?_⟩, fun i => ⟨fun k hk => if_pos hk, ?_⟩⟩
  · exact hc m
  · show F k = _
    simp [F]
  · show F 0 = 6
    simp [F, a0]

/-- **The field `z⁻¹ d/dz` moves the constant path**: in the bent coordinate its series has a
simple pole of residue one. -/
theorem exists_isMotion_bentCurve :
    ∃ V ℓ, PointedCurve.IsMotion (fun _ => bentCurve) 0 V ℓ ∧
      ∀ i, (∀ k < -1, (ℓ i).coeff k = 0) ∧ (ℓ i).coeff (-1) = 1 := by
  classical
  set φ := bendChange.symm
  have h0t : (0 : ℂ) ∈ bendChange.target :=
    isChange_bend.map_zero ▸ bendChange.map_source isChange_bend.zero_mem
  have hφ : AnalyticAt ℂ φ 0 := isChange_bend.analyticAt_symm
  have hφ0 : φ 0 = 0 := isChange_bend.symm_zero
  have hφd : deriv φ 0 = 1 := by
    have h := (bendChange.hasDerivAt_symm h0t one_ne_zero (f' := (1 : ℂ)) (by
      rw [show bendChange.symm 0 = 0 from hφ0]
      exact SphereDifferentials.hasStrictDerivAt_bend.hasDerivAt)).deriv
    simpa using h
  have hbend : AnalyticAt ℂ (deriv bend) (φ 0) := by
    rw [hφ0]
    exact (isChange_bend.differentiableOn.analyticAt
      (bendChange.open_source.mem_nhds isChange_bend.zero_mem)).deriv
  set M : ℂ → ℂ := fun s => deriv bend (φ s) / dslope φ 0 s
  have hM : AnalyticAt ℂ M 0 := (hbend.comp hφ).div
    hφ.choose_spec.has_fpower_series_dslope_fslope.analyticAt
    (by rw [dslope_same, hφd]; exact one_ne_zero)
  have hM0 : M 0 = 1 := by
    show deriv bend (φ 0) / dslope φ 0 0 = 1
    rw [hφ0, dslope_same, hφd, SphereDifferentials.hasStrictDerivAt_bend.hasDerivAt.deriv,
      div_one]
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hM
  have hd1 : d.coeff 0 = 1 := by
    obtain ⟨A, hA, hFA, hco⟩ := hd.exists_eq_zpow_mul (N := 0) hd0
    have hAF : M =ᶠ[𝓝 0] A := by
      refine (hM.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hA.continuousAt).1 ?_
      filter_upwards [hFA] with x hx
      simpa using hx
    rw [show (0 : ℤ) = 0 + ((0 : ℕ) : ℤ) by simp, ← hco, ← hM0, hAF.eq_of_nhds]
    simp [TopologicalRecursion.taylorSeries]
  set X : PointIndex surface 0 → LaurentSeries ℂ := fun _ => single (-1 : ℤ) (1 : ℂ) * d
  have hXc : ∀ i k, (X i).coeff k = d.coeff (k + 1) := fun i k => by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := d) (a := k + 1) (b := (-1 : ℤ))
    rw [one_mul, show k + 1 + -1 = k by ring] at h
    exact h
  obtain ⟨V, hV⟩ := bentCurve.exists_isMotion_const_of_forall_mem (X := X) fun f hf => by
    obtain ⟨F, hF, hFe⟩ := hf
    set G : ℂ → ℂ := fun w => F (wChart.symm w)
    have hwmem : ∀ w : ℂ, wChart.symm w ∈ wChart.source := fun w =>
      wChart.map_target (mem_univ w)
    have hG : Differentiable ℂ G := fun w =>
      mdifferentiableAt_iff_differentiableAt.1 ((hF _ fun ⟨_, hi⟩ =>
          SphereDifferentials.mem_wChart_source.1 (hwmem w) hi.symm).comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas
          SphereDifferentials.mem_wChart_maximalAtlas).contMDiffAt
            (wChart.open_target.mem_nhds (mem_univ w))).mdifferentiableAt (by simp)))
    refine ⟨fun y => -(wChart y) ^ 3 * deriv G (wChart y), fun y hy => ?_, fun i => ?_⟩
    · have hyw : y ∈ wChart.source :=
        SphereDifferentials.mem_wChart_source.2 fun e => hy ⟨default, e.symm⟩
      have hg : Differentiable ℂ fun w => -w ^ 3 * deriv G w :=
        ((differentiable_id.pow 3).neg).mul
          (fun w => (hG.analyticAt w).deriv.differentiableAt)
      exact (mdifferentiableAt_iff_differentiableAt.2 (hg _)).comp y
        (((contMDiffOn_of_mem_maximalAtlas
          SphereDifferentials.mem_wChart_maximalAtlas).contMDiffAt
            (wChart.open_source.mem_nhds hyw)).mdifferentiableAt (by simp))
    · refine (((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series hd).mul_series
        (isExpansionAtZero_deriv (hFe i))).of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (bendChange.open_target.mem_nhds h0t),
        self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
      have key : ∀ r ∈ bendChange.target, r ≠ 0 →
          (coordinate bendChange).symm r ∈ wChart.source ∧
            wChart ((coordinate bendChange).symm r) = (φ r)⁻¹ ∧ φ r ≠ 0 := by
        intro r hr hr0
        have hu : φ r ≠ 0 := fun h => hr0 (by
          rw [← bendChange.right_inv hr, show bendChange.symm r = 0 from h,
            isChange_bend.map_zero])
        have hz : zChart (zChart.symm (φ r)) = φ r := zChart.right_inv (mem_univ _)
        have hne : zChart.symm (φ r) ≠ origin := fun h => hu (by
          rw [← hz, h, SphereDifferentials.zChart_origin])
        exact ⟨SphereDifferentials.mem_wChart_source.2 hne,
          (SphereDifferentials.wChart_eq_inv (zChart.map_target (mem_univ _)) hne).trans
            (by rw [hz]), hu⟩
      obtain ⟨-, hw, hu⟩ := key s hs hs0
      have hev : (F ∘ (coordinate bendChange).symm) =ᶠ[𝓝 s] fun r => G ((φ r)⁻¹) := by
        filter_upwards [bendChange.open_target.mem_nhds hs, eventually_ne_nhds hs0] with r hr hr0
        obtain ⟨hm, hw', -⟩ := key r hr hr0
        show F ((coordinate bendChange).symm r) = F (wChart.symm (φ r)⁻¹)
        rw [← hw', wChart.left_inv hm]
      have hm := bendChange.map_target hs
      have hb : deriv bend (φ s) ≠ 0 := by
        rw [(SphereDifferentials.hasDerivAt_bend hm.2.1).deriv]
        exact div_ne_zero hm.2.2 (pow_ne_zero 2 hm.2.1)
      have hφs : HasDerivAt φ (deriv bend (φ s))⁻¹ s :=
        bendChange.hasDerivAt_symm hs hb
          (SphereDifferentials.hasDerivAt_bend hm.2.1).differentiableAt.hasDerivAt
      have hdF : deriv (F ∘ (coordinate bendChange).symm) s =
          deriv G (φ s)⁻¹ * (-(deriv bend (φ s))⁻¹ / φ s ^ 2) :=
        hev.deriv_eq.trans (((hG _).hasDerivAt.comp s (hφs.inv hu)).deriv)
      show _ = -(wChart ((coordinate bendChange).symm s)) ^ 3 *
        deriv G (wChart ((coordinate bendChange).symm s))
      simp only [Pi.mul_apply]
      rw [show deriv (F ∘ (bentCurve.insertion.coord i).symm) s = _ from hdF, hw, show M s =
        deriv bend (φ s) / dslope φ 0 s from rfl, dslope_of_ne _ hs0, slope_def_field, hφ0]
      field_simp
      ring
  refine ⟨V, X, hV, fun i => ⟨fun k hk => (hXc i k).trans (hd0 _ (by omega)),
    (hXc i (-1)).trans (by simpa using hd1)⟩⟩

/-- **A vacuum is covariantly constant where the central term is not zero.**  In the bent
coordinate the motion has central term `c / 2`, so on the vacuum which is one on the highest
vector its Sugawara operator is multiplication by `-c / 2`. -/
theorem exists_isHorizontal_bentCurve {N : ℕ} (hN : 2 ≤ N) {K : ℕ} :
    ∃ (Φ : Module.Dual ℂ (StateSpace hN (fun _ : surface.points => zeroWeight (K := K) hN) 0))
      (V : ∀ y : surface.surface.carrier, TangentSpace (𝓡 2) y)
      (ℓ σ : PointIndex surface 0 → LaurentSeries ℂ),
      Φ ∈ vacua hN bentCurve _ ∧
      Φ (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) = 1 ∧
      PointedCurve.IsMotion (fun _ => bentCurve) 0 V ℓ ∧
      IsNormalisedConnectionAt bentCurve σ ∧
      (∑ i, (σ i * ℓ i).coeff (-1)) = 6 ∧
      IsHorizontal hN (fun _ => bentCurve) _ (fun _ => Φ) ∧
      ∀ u, Φ (motionOperator hN _ ℓ u) = -(centralCharge N K / 2) * Φ u := by
  classical
  have : ConnectedSpace bentCurve.complexStructure.Curve :=
    inferInstanceAs (ConnectedSpace curve.complexStructure.Curve)
  have hgenus : RiemannSurface.holomorphicOneForms bentCurve.complexStructure.Curve = ⊥ :=
    holomorphicOneForms_curve
  let := Classical.decEq (PointIndex surface 0)
  obtain ⟨e, he⟩ := exists_slVacua_equiv_of_unique hN hgenus
    bentCurve.insertion (pointWeight hN fun _ : surface.points => zeroWeight (K := K) hN) rfl
  have hΦ : (e.symm 1).1 ∈ vacua hN bentCurve
      (fun _ : surface.points => zeroWeight (K := K) hN) := by
    rw [vacua_eq_slVacua]
    convert (e.symm 1).2
  obtain ⟨σ, hσ, hσc⟩ := exists_isNormalisedConnectionAt_bentCurve
  obtain ⟨V, ℓ, hV, hℓ⟩ := exists_isMotion_bentCurve
  have hres : (∑ i, (σ i * ℓ i).coeff (-1)) = 6 := by
    have hi : ∀ i, (σ i * ℓ i).coeff (-1) = 6 := fun i => by
      obtain ⟨hs, hs0⟩ := hσc i
      obtain ⟨hl, hl1⟩ := hℓ i
      have hr : ℓ i - single (-1) 1 ∈ LaurentSeries.orderFrom ℂ 0 := fun k hk => by
        rcases lt_or_eq_of_le (show k ≤ -1 by omega) with h | rfl
        · simp [hl k h, HahnSeries.coeff_single_of_ne h.ne]
        · simp [hl1]
      rw [← sub_add_cancel (ℓ i) (single (-1) 1), mul_add, HahnSeries.coeff_add,
        LaurentSeries.mul_mem_orderFrom (fun k hk => hs k hk) hr (-1)
          (by norm_num), zero_add]
      have h := HahnSeries.coeff_mul_single_add (r := (1 : ℂ)) (x := σ i) (a := (0 : ℤ))
        (b := (-1 : ℤ))
      rw [zero_add, mul_one, hs0] at h
      exact h
    simp [hi]
  refine ⟨(e.symm 1).1, V, ℓ, σ, hΦ, (he _).symm.trans (e.apply_symm_apply 1), hV, hσ, hres,
    (isHorizontal_iff (PointedCurve.isSmoothPath_const _) surface.isIntegralLagrangian).2
      fun t W k s hW hs u => (hasDerivAt_const t _).congr_deriv
        (connectionOperator_eq_zero_of_isMotion_const hW hs hΦ u).symm, fun u => ?_⟩
  have h := connectionOperator_eq_zero_of_isMotion_const hV hσ hΦ u
  rw [connectionOperator, LinearMap.add_apply, map_add, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, smul_eq_mul, hres] at h
  linear_combination h

end FarTopology.ConformalBlocks.OnePointSphere

end
