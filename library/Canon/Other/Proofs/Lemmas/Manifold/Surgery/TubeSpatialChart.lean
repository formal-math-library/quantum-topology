import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A tube of a surgery seen from space

A tube in a surgery, a topological one, has points near its core that come from space. Near such a
point the coordinates of the tube, read in space, preserve orientation, with the angle of the tube
as the middle coordinate.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_tubeSpatialChart`
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The cyclic permutation of the coordinates of space. -/
private def cycleCoord : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 1, v 2, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

private theorem det_cycleCoord : LinearMap.det cycleCoord.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [cycleCoord, LinearMap.toMatrix_apply]

private theorem bijective_cycleCoord : Function.Bijective cycleCoord := by
  refine ⟨fun v w h => ?_, fun v => ⟨!₂[v 2, v 0, v 1], ?_⟩⟩
  · have h0 := congrArg (fun p : V3 => p 0) h
    have h1 := congrArg (fun p : V3 => p 1) h
    have h2 := congrArg (fun p : V3 => p 2) h
    simp [cycleCoord] at h0 h1 h2
    ext i
    fin_cases i <;> assumption
  · ext i
    fin_cases i <;> simp [cycleCoord]

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Near some point of the tube close to the core, which comes from space, the coordinates of an
orientation-preserving tube give a map into the link complement in space that preserves
orientation. -/
theorem IsSurgeryGluing.exists_tubeSpatialChart [IsManifold (𝓡 3) 1 M]
    (g : L.IsSurgeryGluing o τ ψ σ) {T : Circle × ℂ → M} (hT : IsOpenEmbedding T)
    (hTo : IsTopologicallyOrientationPreserving (standardOrientation 3) o (T ∘ solidTorusCoord))
    [Nonempty ↥L.complement] :
    ∃ (a : ℝ) (w₁ : ℂ) (ρ : ℝ) (F : V3 → V3), ‖w₁‖ < 1 / 4 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ Continuous F ∧
      InjOn F (closedBall 0 ρ) ∧ IsOrientationPreservingAt F 0 ∧
      ∀ v, ∃ h : F v ∈ L.complement, v ∈ closedBall 0 ρ →
        g.spatial ⟨F v, h⟩ = T (Circle.exp (a + v 1), w₁ + ⟨v 2, v 0⟩) := by
  have hj := g.isOpenEmbedding_spatial
  -- a point of the tube that comes from space
  obtain ⟨⟨z₁, w₁⟩, hw₁, hpt⟩ : ∃ p : Circle × ℂ, ‖p.2‖ < 1 / 4 ∧ T p ∈ range g.spatial := by
    have hB : IsOpen (T '' (((fun t : ℝ => Circle.exp t) '' Ioo (-1) 1) ×ˢ ball (0 : ℂ) (1 / 4))) :=
      hT.isOpenMap _ ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).prod isOpen_ball)
    have hc : IsPreconnected
        (T '' (((fun t : ℝ => Circle.exp t) '' Ioo (-1) 1) ×ˢ ball (0 : ℂ) (1 / 4))) :=
      ((isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod
        (convex_ball _ _).isPreconnected).image _ hT.continuous.continuousOn
    obtain ⟨-, ⟨p, hp, rfl⟩, hpr⟩ := (g.isPathConnected_inter_spatial hB hc
      (((nonempty_Ioo.2 (by norm_num)).image _).prod (nonempty_ball.2 (by norm_num)) |>.image _)
        ).nonempty
    exact ⟨p, mem_ball_zero_iff.1 hp.2, hpr⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, Circle.exp a = z₁ := ⟨_, Circle.exp_arg _⟩
  let π : M → ↥L.complement := (hj.toOpenPartialHomeomorph g.spatial).symm
  have hπc : ContinuousOn π (range g.spatial) := by
    simpa [π] using (hj.toOpenPartialHomeomorph g.spatial).symm.continuousOn
  have hπ : ∀ p ∈ range g.spatial, g.spatial (π p) = p := fun p hp =>
    (hj.toOpenPartialHomeomorph g.spatial).right_inv (by simpa using hp)
  let A : V3 → V3 := fun v => !₂[a, w₁.re, w₁.im] + cycleCoord v
  have hA : ∀ v, T (solidTorusCoord (A v)) = T (Circle.exp (a + v 1), w₁ + ⟨v 2, v 0⟩) :=
    fun v => congrArg T (Prod.ext (by simp [A, cycleCoord, solidTorusCoord])
      (Complex.ext (by simp [A, cycleCoord, solidTorusCoord])
        (by simp [A, cycleCoord, solidTorusCoord])))
  have hsc : Continuous solidTorusCoord := circlePlane.continuous
  have hAc : Continuous A := continuous_const.add cycleCoord.continuous
  have hTA : Continuous fun v => T (solidTorusCoord (A v)) := hT.continuous.comp (hsc.comp hAc)
  have h0 : T (solidTorusCoord (A 0)) = T (Circle.exp a, w₁) := by
    rw [hA]; simp [show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from rfl]
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hball⟩ : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧
      ∀ v ∈ closedBall (0 : V3) ρ, T (solidTorusCoord (A v)) ∈ range g.spatial := by
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hTA.continuousAt.preimage_mem_nhds
      (hj.isOpen_range.mem_nhds (h0 ▸ hpt : T (solidTorusCoord (A 0)) ∈ range g.spatial)))
    exact ⟨min ρ 1, ⟨lt_min hρ one_pos, min_le_right _ _⟩,
      fun v hv => h (closedBall_subset_closedBall (min_le_left _ _) hv)⟩
  let retr : V3 → V3 := fun v => (ρ / max ρ ‖v‖) • v
  have hretr : Continuous retr :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun v => (hρ.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hretrm : ∀ v, retr v ∈ closedBall (0 : V3) ρ := fun v => by
    have hm := hρ.trans_le (le_max_left ρ ‖v‖)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hm.le),
      div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  have hretr1 : ∀ v ∈ closedBall (0 : V3) ρ, retr v = v := fun v hv => by
    simp only [retr, max_eq_left (mem_closedBall_zero_iff.1 hv), div_self hρ.ne', one_smul]
  let F : V3 → V3 := fun v => (π (T (solidTorusCoord (A (retr v))))).1
  have hFc : Continuous F := continuous_subtype_val.comp
    (hπc.comp_continuous (hTA.comp hretr) fun v => hball _ (hretrm v))
  have hFspec : ∀ v ∈ closedBall (0 : V3) ρ, ∀ h : F v ∈ L.complement,
      g.spatial ⟨F v, h⟩ = T (solidTorusCoord (A v)) := fun v hv h => by
    refine (hπ _ (hball _ (hretrm v))).trans ?_
    rw [hretr1 v hv]
  have hFi : InjOn F (closedBall 0 ρ) := fun v hv v' hv' e => by
    have e' : T (solidTorusCoord (A v)) = T (solidTorusCoord (A v')) := by
      rw [← hFspec v hv (π _).2, ← hFspec v' hv' (π _).2]
      exact congrArg g.spatial (Subtype.ext e)
    have hnorm : ∀ u ∈ closedBall (0 : V3) ρ, A u ∈ ball (A 0) Real.pi := fun u hu => by
      have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.1 hu).trans hρ1
      have : ‖cycleCoord u‖ = ‖u‖ := by
        simp [cycleCoord, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        ring_nf
      rw [mem_ball, dist_eq_norm]
      simp only [A, map_zero, add_zero, add_sub_cancel_left, this]
      linarith [Real.two_le_pi]
    exact bijective_cycleCoord.injective (add_left_cancel
      (injOn_circlePlane (A 0) (hnorm v hv) (hnorm v' hv') (hT.injective e')))
  refine ⟨a, w₁, ρ, F, hw₁, hρ, hρ1, hFc, hFi, ?_,
    fun v => ⟨(π _).2, fun hv => (hFspec v hv (π _).2).trans (hA v)⟩⟩
  -- the orientation
  have h0ρ : (0 : V3) ∈ closedBall (0 : V3) ρ := mem_closedBall_self hρ.le
  let f : V3 → M := fun x => ψ (toSphereThree x)
  have hf : ∀ v ∈ closedBall (0 : V3) ρ, f (F v) = T (solidTorusCoord (A v)) := fun v hv =>
    hFspec v hv (π _).2
  obtain ⟨Lc, hLc, hdeg⟩ := hTo.2 (A 0) BoundarylessManifold.isInteriorPoint
  have hF0 : F 0 ∉ L.image := (π _).2
  have hq' : toSphereThree (F 0) ∉ L.sphereImage := fun h =>
    hF0 (toSphereThree_injective.mem_set_image.1 h)
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (toSphereThree (F 0)) :=
    (g.exterior_localDiffeomorph _ hq').contMDiffAt.mdifferentiableAt (by simp)
  have hSd : MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree (F 0) :=
    contMDiff_toSphereThree.mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f (F 0) := hψd.comp (F 0) hSd
  have hfp : PreservesOrientationAt (standardOrientation 3) o f (F 0) :=
    (g.preservesOrientationAt_exterior hq' L.isClosed_sphereImage).comp
      (preservesOrientationAt_toSphereThree _) hψd hSd
  let φ : V3 → V3 := fun x => Lc.symm (extChartAt (𝓡 3) (f (F 0)) (f x))
  let φ₀ : V3 → V3 := fun v => Lc.symm (extChartAt (𝓡 3) (f (F 0)) (T (solidTorusCoord v)))
  have hφ₀ : IsOrientationPreservingAt φ₀ (A 0) := by
    convert hdeg using 1
    · funext v
      simp [φ₀, hf 0 h0ρ, chartAt_self_eq]
    · simp [chartAt_self_eq]
  have hφ₀c : ∀ᶠ y in 𝓝 (A 0), ContinuousAt φ₀ y := by
    have := eventually_continuousAt_chartExpression (f := T ∘ solidTorusCoord)
      (hT.continuous.comp hsc) Lc (A 0)
    simpa [φ₀, hf 0 h0ρ, chartAt_self_eq] using this
  have hφc : ∀ᶠ y in 𝓝 (F 0), ContinuousAt φ y := by
    filter_upwards [L.isClosed_sphereImage.isOpen_compl.mem_nhds hq' |>
      continuous_toSphereThree.continuousAt.preimage_mem_nhds,
      hfd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3)
        (f (F 0)))] with y hy hy'
    refine Lc.symm.continuous.continuousAt.comp ((continuousAt_extChartAt' (I := 𝓡 3) hy').comp ?_)
    exact (g.exterior_localDiffeomorph _ hy).contMDiffAt.continuousAt.comp
      continuous_toSphereThree.continuousAt
  have hinj : ∀ (q : M) {e : V3 → M} {p : V3}, (∀ᶠ y in 𝓝[≠] p, e y ≠ e p) →
      ContinuousAt e p → e p = q → ∀ᶠ y in 𝓝[≠] p,
        Lc.symm (extChartAt (𝓡 3) q (e y)) ≠ Lc.symm (extChartAt (𝓡 3) q (e p)) := by
    intro q e p he hc hp
    subst hp
    filter_upwards [he, mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) (e p)))] with y hy hy' h
    exact hy ((extChartAt (𝓡 3) (e p)).injOn hy' (mem_extChartAt_source (e p))
      (Lc.symm.injective h))
  have hφne : ∀ᶠ y in 𝓝[≠] (F 0), φ y ≠ φ (F 0) := by
    refine hinj _ (e := f) ?_ hfd.continuousAt rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_toSphereThree.continuousAt
      |>.preimage_mem_nhds (L.isClosed_sphereImage.isOpen_compl.mem_nhds hq')),
      self_mem_nhdsWithin] with y hy hne h
    exact hne (toSphereThree_injective (g.exterior_injective hy hq' h))
  have hφ : IsOrientationPreservingAt φ (F 0) := by
    let D := differential (𝓡 3) (𝓡 3) f (F 0)
    let K : V3 ≃L[ℝ] V3 := ((LinearEquiv.ofBijective D.toLinearMap
      (PreservesOrientation.bijective hfp)).toContinuousLinearEquiv).trans Lc.symm
    have hK : HasFDerivAt φ (K : V3 →L[ℝ] V3) (F 0) := by
      have := hasFDerivAt_chartExpression (f := f) hfd Lc
      have : HasFDerivAt φ ((Lc.symm : V3 →L[ℝ] V3).comp D) (F 0) := by
        simpa [φ, chartAt_self_eq] using this
      exact this
    refine (isOrientationPreservingAt_iff_det_pos hK hφc).2
      ((preservesOrientation_self_iff_det_pos (o := (standardOrientation 3).orient (F 0)) _).1 ?_)
    have hLc' : PreservesOrientation Lc.toLinearEquiv.toLinearMap
        ((standardOrientation 3).orient (F 0)) (o.orient (f (F 0))) := by
      rw [hf 0 h0ρ]
      exact hLc
    exact PreservesOrientation.comp hfp (hLc'.symm fun y => Lc.apply_symm_apply y)
  have hφ' : IsOrientationPreservingAt (φ₀ ∘ A) 0 := by
    refine hφ₀.comp ?_ hAc.continuousAt hφ₀c ?_
    · have hd : HasFDerivAt A cycleCoord 0 :=
        (cycleCoord.hasFDerivAt).const_add !₂[a, w₁.re, w₁.im]
      let C : V3 ≃L[ℝ] V3 := (LinearEquiv.ofBijective cycleCoord.toLinearMap
        bijective_cycleCoord).toContinuousLinearEquiv
      refine (isOrientationPreservingAt_iff_det_pos (L := C) hd
        (Eventually.of_forall fun v => hAc.continuousAt)).2 ?_
      show 0 < LinearMap.det cycleCoord.toLinearMap
      rw [det_cycleCoord]
      exact one_pos
    · refine hinj _ (e := fun v => T (solidTorusCoord v)) ?_
        (hT.continuous.comp hsc).continuousAt (hf 0 h0ρ).symm
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (A 0) Real.pi_pos),
        self_mem_nhdsWithin] with y hy hne h
      exact hne (injOn_circlePlane (A 0) hy (mem_ball_self Real.pi_pos) (hT.injective h))
  obtain ⟨β, hβ⟩ := exists_hasLocalClass hFc.continuousOn hFi (closedBall_mem_nhds 0 hρ)
  refine hβ.of_homotopic
    (homotopic_sphereToPunctured_of_comp hφ hφ' hβ hFc.continuousAt hφc hφne ?_)
  filter_upwards [closedBall_mem_nhds (0 : V3) hρ] with v hv
  simp [φ, φ₀, hf v hv]

end Link

end Canon
