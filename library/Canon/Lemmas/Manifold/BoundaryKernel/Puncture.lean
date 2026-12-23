/-
Stokes' theorem off an interior point.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.ParametricContinuity
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Stokes' theorem off an interior point

* `Manifold.BoundaryKernel.exists_extDeriv_eq_near`: a form of top degree has a primitive near an
  interior point.
* `Manifold.BoundaryKernel.tendsto_integral_sphere`: the integral of a smooth form over a small
  sphere tends to zero.
* `Manifold.BoundaryKernel.integral_boundary_eq_add`: if `θ` is smooth off an interior point `x`
  with `dθ = χ` there, the integral of `θ` over the boundary is the integral of `χ` plus the
  limit of the integrals of `θ` over small spheres about `x`.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M] {oM : Orientation (𝓡∂ (n + 1)) M} {x : M}

omit [CompactSpace M] in
/-- A form of top degree has a primitive near an interior point. -/
theorem exists_extDeriv_eq_near {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) x x) R ⊆
      interior (extChartAt (𝓡∂ (n + 1)) x).target)
    {χ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hχ : IsSmoothForm (𝓡∂ (n + 1)) χ) :
    ∃ β : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) β ∧
      ∀ z ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) r,
        extDeriv (𝓡∂ (n + 1)) β ((extChartAt (𝓡∂ (n + 1)) x).symm z) =
          χ ((extChartAt (𝓡∂ (n + 1)) x).symm z) := by
  classical
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  have hsub : ball c₀ R ⊆ e.target := fun z hz =>
    interior_subset (hball (ball_subset_closedBall hz))
  have hsub' : ball c₀ R ⊆ interior (range (𝓡∂ (n + 1))) := fun z hz =>
    interior_mono (extChartAt_target_subset_range x) (hball (ball_subset_closedBall hz))
  set b : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    formInChartB (𝓡∂ (n + 1)) x χ
  have hb : ContDiffOn ℝ ∞ b (ball c₀ R) := fun z hz =>
    (hχ x z (hsub hz)).mono hsub
  have hzero : ∀ z ∈ ball c₀ R, _root_.extDeriv b z = 0 := fun z _ => by
    ext v
    refine (_root_.extDeriv b z).toAlternatingMap.map_linearDependent v fun h => ?_
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨θ₁, hθ₁, hθ₁d⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_ball
    ((convex_ball c₀ R).starConvex (mem_ball_self (hr.trans hrR))) hb hzero
  let φ : ContDiffBump c₀ := ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith⟩
  set θ₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
    fun z => φ z • θ₁ z
  have hθ₂ : ContDiff ℝ ∞ θ₂ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball c₀ R
    · exact φ.contDiff.contDiffAt.smul (hθ₁.contDiffAt (isOpen_ball.mem_nhds hz))
    · refine (contDiffAt_const
        (c := (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
      have hout : z ∉ closedBall c₀ φ.rOut := fun h =>
        hz (closedBall_subset_ball (show (r + 2 * R) / 3 < R by linarith) h)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw
      show φ w • θ₁ w = 0
      rw [φ.zero_of_le_dist (le_of_not_ge hw), zero_smul]
  set C : Set M := e.symm '' closedBall c₀ φ.rOut
  have hin : closedBall c₀ φ.rOut ⊆ ball c₀ R :=
    closedBall_subset_ball (show (r + 2 * R) / 3 < R by linarith)
  have hC : IsClosed C := ((isCompact_closedBall c₀ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono (hin.trans hsub))).isClosed
  set β : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ := fun y =>
    if y ∈ e.source then chartForm (𝓡∂ (n + 1)) x θ₂ y else 0
  have hzC : ∀ y ∈ e.source, y ∉ C → θ₂ (e y) = 0 := fun y hy hyC => by
    show φ (e y) • θ₁ (e y) = 0
    rw [φ.zero_of_le_dist (le_of_not_ge fun h => hyC ⟨e y, h, e.left_inv hy⟩), zero_smul]
  refine ⟨β, isSmoothForm_of_forall_contDiffWithinAt fun y => ?_, fun z hz => ?_⟩
  · by_cases hy : y ∈ e.source
    · have hev : ∀ᶠ w in 𝓝 y, β w = chartForm (𝓡∂ (n + 1)) x θ₂ w := by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with w hw
        exact if_pos hw
      have h := formInChart_eventuallyEq_of_eventuallyEq (η := β) y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact hev)
      exact (contDiffWithinAt_chartForm hy hθ₂.contDiffWithinAt).congr_of_eventuallyEq h
        (h.self_of_nhdsWithin (mem_range_self _))
    · have hyC : y ∉ C := fun ⟨w, hw, he⟩ => hy (he ▸ e.map_target (hsub (hin hw)))
      have hev : ∀ᶠ w in 𝓝 y, β w =
          (0 : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ) w := by
        filter_upwards [hC.isOpen_compl.mem_nhds hyC] with w hw
        by_cases hws : w ∈ e.source
        · show (if w ∈ e.source then _ else _) = _
          rw [if_pos hws]
          ext v
          show θ₂ (e w) _ = 0
          rw [hzC w hws hw]
          rfl
        · exact if_neg hws
      have h := formInChart_eventuallyEq_of_eventuallyEq (η := β) y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact hev)
      exact ((isSmoothForm_zero (I := 𝓡∂ (n + 1)) (M := M)).contDiffWithinAt y
        ).congr_of_eventuallyEq h (h.self_of_nhdsWithin (mem_range_self _))
  · have hzR : z ∈ ball c₀ R := closedBall_subset_ball hrR hz
    have hy : e.symm z ∈ e.source := e.map_target (hsub hzR)
    have hev : ∀ᶠ w in 𝓝 (e.symm z), β w = chartForm (𝓡∂ (n + 1)) x θ₂ w := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with w hw
      exact if_pos hw
    rw [extDeriv_congr_of_eventuallyEq hev, extDeriv_chartForm hy hθ₂.contDiffWithinAt]
    rw [← chartForm_formInChartB x χ hy]
    have hzz : e (e.symm z) = z := e.right_inv (hsub hzR)
    ext v
    show extDerivWithin θ₂ (range (𝓡∂ (n + 1))) (e (e.symm z)) _ = b (e (e.symm z)) _
    rw [hzz, show extDerivWithin θ₂ (range (𝓡∂ (n + 1))) z = _root_.extDeriv θ₂ z by
      rw [extDerivWithin, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsub' hzR))]
      rfl, ← hθ₁d z hzR]
    congr 1
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds
      (show z ∈ ball c₀ φ.rIn from closedBall_subset_ball
        (show r < (2 * r + R) / 3 by linarith) hz)] with w hw
    show φ w • θ₁ w = θ₁ w
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]

omit [T2Space M] [CompactSpace M] in
/-- The integral of a smooth form over a small sphere about an interior point tends to zero. -/
theorem tendsto_integral_sphere {R : ℝ} (hR : 0 < R)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) x x) R ⊆
      interior (extChartAt (𝓡∂ (n + 1)) x).target)
    {β : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (n + 1)) β) :
    Tendsto (fun r : ℝ => integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
          r • (u : EuclideanSpace ℝ (Fin (n + 1))))) β)) (𝓝[>] 0) (𝓝 0) := by
  have hfact : Fact (0 < R) := ⟨hR⟩
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  set G : ℝ → ℝ := fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) β)
  set P : Icc (0 : ℝ) R × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M := fun q =>
    e.symm (c₀ + (q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin (n + 1))))
  have hP : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ P := by
    have h₁ : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        fun q : Icc (0 : ℝ) R × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (q.1 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    refine (contMDiffOn_extChartAt_symm x).comp_contMDiff
      (contMDiff_const.add (h₁.smul (contMDiff_coe_sphere.comp contMDiff_snd))) fun q =>
        interior_subset (hball (mem_closedBall.2 ?_))
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere q.2, mul_one,
      Real.norm_eq_abs, abs_of_nonneg q.1.2.1]
    exact q.1.2.2
  have hc := continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm
    (sphereOrientation n) (hβ.pullback hP)
  have hG : ∀ t : Icc (0 : ℝ) R, integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ 1).prod (𝓡 n)) (fun u => (t, u))
        (pullback ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) P β)) = G t := fun t => by
    have hmk : ContMDiff (𝓡 n) ((𝓡∂ 1).prod (𝓡 n)) ∞
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (t, u)) :=
      contMDiff_const.prodMk contMDiff_id
    rw [← pullback_comp (hP.mdifferentiable (by simp)) (hmk.mdifferentiable (by simp))]
    rfl
  simp only [hG] at hc
  have hG0 : G 0 = 0 := by
    set A := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection
    have hdet : LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 := by
      have h1 := (Submodule.span ℝ
        {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.det_reflection
      rw [Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp), pow_one] at h1
      exact h1.trans_lt (by norm_num)
    let Φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨sphereEquiv A, (contMDiff_sphereEquiv (n := n) A).of_le le_top,
        (contMDiff_sphereEquiv (n := n) A.symm).of_le le_top⟩
    have hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + (0 : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))))) := by
      simp only [zero_smul, add_zero]
      exact contMDiff_const
    have h := integral_pullback_of_preserves (o := sphereOrientation n)
      (o' := -sphereOrientation n) (by simp) Φ ((reverses_sphereEquiv_iff n A).2 hdet)
      (hβ.pullback hf)
    rw [← pullback_comp (hf.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp)),
      integral_orientation_neg] at h
    have hfix : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        e.symm (c₀ + (0 : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))))) ∘ Φ =
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + (0 : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1)))) := by
      funext u
      simp
    rw [hfix] at h
    show G 0 = 0
    have h' : G 0 = -G 0 := h
    linarith
  have h0 : Tendsto G (𝓝[Icc 0 R] 0) (𝓝 0) := by
    have h := hc.continuousAt (x := (⟨0, left_mem_Icc.2 hR.le⟩ : Icc (0 : ℝ) R))
    rw [ContinuousAt, hG0] at h
    exact (tendsto_nhdsWithin_iff_subtype (left_mem_Icc.2 hR.le) G (𝓝 0)).2 h
  refine h0.mono_left (nhdsWithin_le_iff.2 ?_)
  exact mem_of_superset (Ioo_mem_nhdsGT hR) fun t ht => ⟨ht.1.le, ht.2.le⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {j : N → M} {oN : Orientation (𝓡 n) N}

/-- **Stokes' theorem off an interior point.** -/
theorem integral_boundary_eq_add (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {θ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y, y ≠ x → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) y θ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y))
    {χ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hχ : IsSmoothForm (𝓡∂ (n + 1)) χ)
    (hdθ : ∀ y, y ≠ x → extDeriv (𝓡∂ (n + 1)) θ y = χ y) {L : ℝ}
    (hL : Tendsto (fun r : ℝ => frameSign (oM.toFun x) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
            r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (𝓝[>] 0) (𝓝 L)) :
    integral (𝓡 n) oN (pullback (𝓡 n) (𝓡∂ (n + 1)) j θ) =
      integral (𝓡∂ (n + 1)) oM χ + L := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  set s := frameSign (oM.toFun x) (fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1))))
  have hxb : x ∉ (𝓡∂ (n + 1)).boundary M := fun h =>
    Set.disjoint_left.1 ((𝓡∂ (n + 1)).disjoint_interior_boundary (M := M)) hx h
  have hnhds : interior e.target ∈ 𝓝 c₀ :=
    isOpen_interior.mem_nhds (mem_interior_target (mem_extChartAt_source x) hxb)
  obtain ⟨R, hR, hRt⟩ : ∃ R > 0, closedBall c₀ R ⊆ interior e.target :=
    nhds_basis_closedBall.mem_iff.1 hnhds
  obtain ⟨β, hβ, hβd⟩ := exists_extDeriv_eq_near (half_pos hR) (half_lt_self hR) hRt hχ
  have hN : ∀ (r : ℝ), r < R → ∀ (α α' : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ),
      (∀ z ∉ closedBall c₀ r, z ∈ e.target → α (e.symm z) = α' (e.symm z)) →
      (∀ y ∉ e.source, α y = α' y) →
      pullback (𝓡 n) (𝓡∂ (n + 1)) j α = pullback (𝓡 n) (𝓡∂ (n + 1)) j α' := by
    intro r hr α α' h h'
    funext z
    ext v
    rw [pullback_apply, pullback_apply]
    by_cases hz : j z ∈ e.source
    · have hnot : e (j z) ∉ closedBall c₀ r := fun hc => by
        have hi := hRt (closedBall_subset_closedBall hr.le hc)
        have hb' : j z ∈ (𝓡∂ (n + 1)).boundary M := hb.2.2.1 ▸ mem_range_self z
        have h0 := (isBoundaryPoint_iff_extChartAt_apply_zero hz).1 hb'
        have hpos := interior_mono (extChartAt_target_subset_range x) hi
        rw [interior_range_modelWithCornersEuclideanHalfSpace] at hpos
        exact absurd h0 (ne_of_gt (show (0 : ℝ) < e (j z) 0 from hpos))
      have := h (e (j z)) hnot (e.map_source hz)
      rw [e.left_inv hz] at this
      rw [this]
    · rw [h' _ hz]
  set gθ : ℝ → ℝ := fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)
  set gβ : ℝ → ℝ := fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) β)
  have key : ∀ r, 0 < r → r < R / 2 → integral (𝓡 n) oN (pullback (𝓡 n) (𝓡∂ (n + 1)) j θ) =
      integral (𝓡∂ (n + 1)) oM χ + (s * gθ r - s * gβ r) := by
    intro r hr hrR
    set K : Set M := e.symm '' closedBall c₀ (r / 4)
    have hrt : closedBall c₀ r ⊆ e.target := fun z hz =>
      interior_subset (hRt (closedBall_subset_closedBall (by linarith) hz))
    have hK : IsClosed K := ((isCompact_closedBall c₀ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono
        ((closedBall_subset_closedBall (by linarith)).trans hrt))).isClosed
    set O : Set M := e.source ∩ e ⁻¹' ball c₀ (3 * r / 4)
    have hO : IsOpen O :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
    have hKO : K ⊆ O := by
      rintro _ ⟨z, hz, rfl⟩
      have hzt := hrt (closedBall_subset_closedBall (by linarith) hz)
      refine ⟨e.map_target hzt, ?_⟩
      show e (e.symm z) ∈ ball c₀ (3 * r / 4)
      rw [e.right_inv hzt]
      exact closedBall_subset_ball (by linarith) hz
    have hxK : x ∈ K := ⟨c₀, mem_closedBall_self (by linarith),
      e.left_inv (mem_extChartAt_source x)⟩
    set θ' : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ := θ - β with hθ'def
    have hθ' : ∀ y ∉ K, ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) y θ')
        (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y) := fun y hy => by
      rw [hθ'def, formInChart_sub]
      exact (hθ y fun he => hy (he ▸ hxK)).sub (hβ.contDiffWithinAt y)
    obtain ⟨η, hη, hηO, hη0⟩ := exists_isSmoothForm_eq_outside hK hO hKO hθ'
    have hdθ' : ∀ y ∉ K, extDeriv (𝓡∂ (n + 1)) θ' y = χ y - extDeriv (𝓡∂ (n + 1)) β y :=
      fun y hy => by
        have h := extDeriv_add_apply ((hθ' y hy).differentiableWithinAt (by simp))
          ((hβ.contDiffWithinAt y).differentiableWithinAt (by simp))
        rw [hθ'def, sub_add_cancel, hdθ y fun he => hy (he ▸ hxK)] at h
        exact eq_sub_of_add_eq h.symm
    set χ' := χ - extDeriv (𝓡∂ (n + 1)) β
    have hχ' : IsSmoothForm (𝓡∂ (n + 1)) χ' :=
      (smoothForms (𝓡∂ (n + 1)) M (n + 1)).sub_mem hχ hβ.extDeriv
    set α := extDeriv (𝓡∂ (n + 1)) η - χ'
    have hα : IsSmoothForm (𝓡∂ (n + 1)) α :=
      (smoothForms (𝓡∂ (n + 1)) M (n + 1)).sub_mem hη.extDeriv hχ'
    have hχ0 : ∀ z ∈ closedBall c₀ r, χ' (e.symm z) = 0 := fun z hz => by
      show χ (e.symm z) - extDeriv (𝓡∂ (n + 1)) β (e.symm z) = 0
      rw [hβd z (closedBall_subset_closedBall hrR.le hz), sub_self]
    have hout : ∀ y, y ∉ O → η y = θ' y ∧ α y = 0 := fun y hy => by
      refine ⟨(hηO y hy).1, ?_⟩
      show extDeriv (𝓡∂ (n + 1)) η y - (χ y - extDeriv (𝓡∂ (n + 1)) β y) = 0
      rw [(hηO y hy).2, hdθ' y fun h => hy (hKO h), sub_self]
    have hshell := integral_eq_sub_of_shell oM (a := r / 8) (a' := r / 4) (b' := 3 * r / 4) (b := r)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun z hz => hRt (closedBall_subset_closedBall (by linarith) hz)) hα hη
      (fun z hz => by
        show extDeriv (𝓡∂ (n + 1)) η _ - χ' _ = _
        rw [hχ0 z (mem_closedBall.2 hz.2), sub_zero])
      (fun y hy => by
        by_cases hyO : y ∈ O
        · have hyb : dist (e y) c₀ < r / 4 := by
            by_contra hnlt
            exact hy (e y) ⟨le_of_not_gt hnlt, (mem_ball.1 hyO.2).le⟩ (e.left_inv hyO.1).symm
          have hev : ∀ᶠ w in 𝓝 y, η w =
              (0 : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin n]→L[ℝ] ℝ) w := by
            filter_upwards [((continuousOn_extChartAt x).isOpen_inter_preimage
              (isOpen_extChartAt_source x) (isOpen_ball (x := c₀) (ε := r / 4))).mem_nhds
                ⟨hyO.1, mem_ball.2 hyb⟩] with w hw
            exact (hη0 w).resolve_right fun h => h.1 ⟨e w, ball_subset_closedBall hw.2,
              e.left_inv hw.1⟩
          show extDeriv (𝓡∂ (n + 1)) η y - χ' y = 0
          rw [extDeriv_congr_of_eventuallyEq hev, LocalCohomology.extDeriv_zero_apply,
            ← e.left_inv hyO.1, hχ0 (e y) (mem_closedBall.2 (by linarith)), sub_zero]
        · exact (hout y hyO).2)
    -- the spheres
    have hsph : ∀ t, 0 < t → t ≤ r → ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + t • (u : EuclideanSpace ℝ (Fin (n + 1))))) := fun t ht htr => by
      refine (contMDiffOn_extChartAt_symm x).comp_contMDiff
        (contMDiff_const.add ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => t).smul contMDiff_coe_sphere))
            fun u => hrt ?_
      simp [norm_smul, abs_of_pos ht, htr]
    have hga : pullback (𝓡 n) (𝓡∂ (n + 1))
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + (r / 8) • (u : EuclideanSpace ℝ (Fin (n + 1))))) η = 0 := by
      funext u
      ext v
      rw [pullback_apply, (hη0 _).resolve_right fun h => h.1 ⟨_, ?_, rfl⟩]
      · rfl
      · simp [norm_smul, abs_of_pos hr]
        linarith
    have hgb : integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) (𝓡∂ (n + 1))
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) η) = gθ r - gβ r := by
      set f := fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))
      have hsum : pullback (𝓡 n) (𝓡∂ (n + 1)) f θ =
          fun u => pullback (𝓡 n) (𝓡∂ (n + 1)) f η u + pullback (𝓡 n) (𝓡∂ (n + 1)) f β u := by
        funext u
        ext v
        have hu : f u ∉ O := fun h => by
          have hmem : c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall c₀ r := by
            simp [norm_smul, abs_of_pos hr]
          have h2 : e (f u) ∈ ball c₀ (3 * r / 4) := h.2
          rw [show e (f u) = c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))) from
            e.right_inv (hrt hmem)] at h2
          simp [norm_smul, abs_of_pos hr] at h2
          linarith
        rw [ContinuousAlternatingMap.add_apply, pullback_apply, pullback_apply, pullback_apply,
          (hout _ hu).1, hθ'def]
        exact (sub_add_cancel _ _).symm
      show _ = integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) (𝓡∂ (n + 1)) f θ) - _
      rw [hsum, integral_add_of_continuousInCharts (𝓡 n) _
        ((hη.pullback (hsph r hr le_rfl)).continuousInCharts (𝓡 n))
        ((hβ.pullback (hsph r hr le_rfl)).continuousInCharts (𝓡 n))
        finrank_euclideanSpace_fin.symm]
      exact (add_sub_cancel_right _ _).symm
    rw [hga, integral_eq_zero (α := (0 : (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) u [⋀^Fin n]→L[ℝ] ℝ)) _ (fun _ => rfl), sub_zero, hgb] at hshell
    -- the boundary
    have hjsum : pullback (𝓡 n) (𝓡∂ (n + 1)) j θ =
        fun z => pullback (𝓡 n) (𝓡∂ (n + 1)) j η z + pullback (𝓡 n) (𝓡∂ (n + 1)) j β z := by
      have h := hN r (by linarith) η θ' (fun z hz hzt => (hout _ fun h => hz (by
        have h2 : e (e.symm z) ∈ ball c₀ (3 * r / 4) := h.2
        rw [e.right_inv hzt] at h2
        exact ball_subset_closedBall (ball_subset_ball (by linarith) h2))).1)
        (fun y hy => (hout y fun h => hy h.1).1)
      funext z
      ext v
      rw [ContinuousAlternatingMap.add_apply, congrFun h z, pullback_apply, pullback_apply,
        pullback_apply, hθ'def]
      exact (sub_add_cancel _ _).symm
    have hdim : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      finrank_euclideanSpace_fin.symm
    have hηsum : extDeriv (𝓡∂ (n + 1)) η = fun y => α y + χ' y :=
      funext fun y => (sub_add_cancel (extDeriv (𝓡∂ (n + 1)) η y) (χ' y)).symm
    have hχsum : χ = fun y => χ' y + extDeriv (𝓡∂ (n + 1)) β y :=
      funext fun y => (sub_add_cancel (χ y) (extDeriv (𝓡∂ (n + 1)) β y)).symm
    rw [hjsum, integral_add_of_continuousInCharts (𝓡 n) _
      ((hη.pullback hj).continuousInCharts (𝓡 n)) ((hβ.pullback hj).continuousInCharts (𝓡 n))
      finrank_euclideanSpace_fin.symm, ← hb.integral_extDeriv_eq hj hη,
      ← hb.integral_extDeriv_eq hj hβ, hηsum,
      integral_add_of_continuousInCharts (𝓡∂ (n + 1)) _ (hα.continuousInCharts _)
        (hχ'.continuousInCharts _) hdim]
    conv_rhs => rw [hχsum, integral_add_of_continuousInCharts (𝓡∂ (n + 1)) _
      (hχ'.continuousInCharts _) (hβ.extDeriv.continuousInCharts _) hdim]
    rw [hshell]
    ring
  have hlim : Tendsto (fun r => integral (𝓡∂ (n + 1)) oM χ + (s * gθ r - s * gβ r)) (𝓝[>] 0)
      (𝓝 (integral (𝓡∂ (n + 1)) oM χ + (L - s * 0))) :=
    tendsto_const_nhds.add (hL.sub ((tendsto_integral_sphere hR hRt hβ).const_mul s))
  rw [mul_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr using key r hr.1 hr.2

end Manifold.BoundaryKernel
