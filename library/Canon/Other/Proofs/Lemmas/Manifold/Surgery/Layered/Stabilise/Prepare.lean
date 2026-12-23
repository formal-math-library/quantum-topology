import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Frame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A stabilisation as a bend over a plane

The chart of a stabilisation, read with its zeroth coordinate vertical, is a copy of `ℝ² × ℝ` in
which the stabilised set is bent over a plane of the surface, and the two discs are discs of
`ℝ² × ℝ` on the two sides of the bent plane.

## Main definitions

* `planeLineCoord`: space as the plane of the last two coordinates and the vertical zeroth one;
* `BoundsPlaneDiscIn W S`: discs in `ℝ² × ℝ`.

## Main results

* `IsStabilisationSet.exists_bentOver`;
* `BoundsPlaneDiscIn.image`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- Space read as a plane and the vertical line of its zeroth coordinate. -/
def planeLineCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] PlaneLine :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 1, x 2], x 0)
      invFun := fun z => !₂[z.2, z.1 0, z.1 1]
      map_add' := fun x y => by ext i <;> [fin_cases i <;> simp; simp]
      map_smul' := fun c x => by ext i <;> [fin_cases i <;> simp; simp]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext i <;> [fin_cases i <;> simp; simp] }

/-- The coordinates keep the distance from the origin. -/
theorem planeLineSq_coord (x : EuclideanSpace ℝ (Fin 3)) :
    planeLineSq (planeLineCoord x) = ‖x‖ ^ 2 := by
  simp [planeLineSq, planeLineCoord, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  ring

/-- The set is the rim of a smooth disc of `ℝ² × ℝ`, embedded up to the rim, with inside in `W`. -/
def BoundsPlaneDiscIn (W S : Set PlaneLine) : Prop :=
  ∃ d : ℂ → PlaneLine, ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
    InjOn d (Metric.closedBall 0 1) ∧ d '' Metric.sphere 0 1 = S ∧ d '' Metric.ball 0 1 ⊆ W

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- Discs of `ℝ² × ℝ` are carried into copies of it. -/
theorem BoundsPlaneDiscIn.image {W S : Set PlaneLine} (hd : BoundsPlaneDiscIn W S)
    {e : PlaneLine → X} (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e) (hi : Injective e)
    {U : Set X} (hU : ∀ z ∈ W, e z ∈ U) : BoundsSmoothDiscIn U (e '' S) := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := hd
  refine ⟨e ∘ d, he.contMDiff.comp hd.contMDiff, fun z hz => ?_, hi.comp_injOn hinj,
    by rw [image_comp, hrim], ?_⟩
  · have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneLine) d z (fderiv ℝ d z) :=
      (hd.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt
    rw [show differential 𝓘(ℝ, ℂ) (𝓡 3) (e ∘ d) z = _ from
      (((he _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h2).mfderiv]
    exact (bijective_differential (he (d z)) (by simp)).1.comp (himm z hz)
  · rw [image_comp]
    rintro _ ⟨w, hw, rfl⟩
    exact hU w (hin hw)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [Nonempty F] {C : F × ℝ → X} {U V : Set X}

/-- A stabilisation bends the side over a plane of its surface, with a lower and an upper disc
whose rims meet once on the bent plane. -/
theorem IsStabilisationSet.exists_bentOver [IsManifold (𝓡 3) ∞ X] (hst : IsStabilisationSet U V) (hC : IsSideCollar C U) :
    ∃ (π : EuclideanSpace ℝ (Fin 2) → F) (e : PlaneLine → X) (h : PlaneLine → ℝ) (B : ℝ)
      (a b : SimpleClosedCurve (𝓡 3) X), IsBentOver C U V π e h B ∧ 0 < B ∧ IsOpen V ∧
      a.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} ∧
      b.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} ∧
      (∃ s t, a s = b t ∧ a.range ∩ b.range = {a s} ∧
        LinearIndependent ℝ ![a.velocity s, b.velocity t]) ∧
      BoundsPlaneDiscIn {z | h z < 0 ∧ planeLineSq z < B} (e ⁻¹' a.range) ∧
      BoundsPlaneDiscIn {z | 0 < h z ∧ planeLineSq z < B} (e ⁻¹' b.range) := by
  obtain ⟨φ, f, R, a, b, hφ, htgt, hR, hf, hreg, rfl, hU, hout, ha, hb, hfa, hfb, hmeet, hda,
    hdb, -⟩ := hst
  set κ := planeLineCoord
  set e : PlaneLine → X := fun z => φ.symm (κ.symm z)
  have hes : ∀ z, e z ∈ φ.source := fun z => φ.map_target (htgt.ge (mem_univ _))
  have hφe : ∀ z, φ (e z) = κ.symm z := fun z => φ.right_inv (htgt.ge (mem_univ _))
  have heφ : ∀ x ∈ φ.source, e (κ (φ x)) = x := fun x hx => by
    show φ.symm (κ.symm (κ (φ x))) = x
    rw [κ.symm_apply_apply, φ.left_inv hx]
  have he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e := fun z =>
    (κ.symm.toDiffeomorph.isLocalDiffeomorph z).comp _ _
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ (htgt.ge (mem_univ _)))
  have hei : Injective e := fun z w h => by
    have := congrArg φ h
    rw [hφe, hφe] at this
    exact κ.symm.injective this
  have h0 : ∀ z, (κ.symm z) 0 = z.2 := fun z => by
    conv_rhs => rw [← κ.apply_symm_apply z]
    rfl
  have hmem : ∀ z, e z ∈ U ↔ z.2 < 0 := fun z => by rw [hU _ (hes z), hφe, h0]
  have hsq : ∀ z, planeLineSq z = ‖κ.symm z‖ ^ 2 := fun z => by
    conv_lhs => rw [← κ.apply_symm_apply z]
    exact planeLineSq_coord _
  have hdesc : ∀ u, ∃ p, C (p, 0) = e (u, 0) := fun u => by
    have hcl : e (u, 0) ∈ closure U := by
      have ht : Tendsto (fun t : ℝ => e (u, -t)) (𝓝[>] 0) (𝓝 (e (u, 0))) :=
        ((he.contMDiff.continuous.comp (continuous_const.prodMk continuous_neg)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht =>
        (hmem _).2 (show -t < 0 from neg_lt_zero.2 ht))
    have hfr : e (u, 0) ∈ frontier U := by
      rw [hC.isOpen.frontier_eq]
      exact ⟨hcl, fun h => lt_irrefl (0 : ℝ) ((hmem _).1 h)⟩
    rw [hC.frontier_eq] at hfr
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := hfr
    exact ⟨p, hp⟩
  let π : EuclideanSpace ℝ (Fin 2) → F := fun u => (invFun C (e (u, 0))).1
  have hπC : ∀ u, C (π u, 0) = e (u, 0) := fun u => by
    obtain ⟨p, hp⟩ := hdesc u
    simp only [π, ← hp, leftInverse_invFun hC.injective (p, (0 : ℝ))]
  have hline : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : EuclideanSpace ℝ (Fin 2) => e (u, 0) :=
    he.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hπs : ContMDiff (𝓡 2) (𝓡 2) ∞ π := fun u => by
    obtain ⟨p, hp⟩ := hdesc u
    have hinv : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C) (e (u, 0)) :=
      (hC.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
        hC.injective).contMDiffOn_invFun.contMDiffAt
          (hC.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(p, 0), hp⟩)
    exact contMDiffAt_fst.comp u (hinv.comp u hline.contMDiffAt)
  have hπi : Injective π := fun u v h => by
    have := hπC u
    rw [h, hπC v] at this
    exact (Prod.ext_iff.1 (hei this)).1.symm
  have hπl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π := fun u => by
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hπs.contMDiffOn hπi.injOn (fun v _ => ?_)
      (mem_univ u)
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) π v
    have h1 := ((hC.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt.comp v
      (((hπs.mdifferentiableAt (by simp)).hasMFDerivAt (x := v)).prodMk
        (hasMFDerivAt_const (0 : ℝ) v))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (hπC w).symm)
    have h2 := ((he _).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      ((hasFDerivAt_id v).prodMk (hasFDerivAt_const (0 : ℝ) v)).hasMFDerivAt
    have hinjD : Injective D := fun x y hxy => by
      have hd := hasMFDerivAt_unique h2 h1
      have e1 := ContinuousLinearMap.ext_iff.1 hd x
      have e2 := ContinuousLinearMap.ext_iff.1 hd y
      refine (Prod.ext_iff.1 ((bijective_differential (he (v, 0)) (by simp)).1
        (e1.trans (Eq.trans ?_ e2.symm)))).1
      exact congrArg (fun w => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (π v, 0)
        ((w : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))) hxy
    exact ⟨hinjD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) rfl).1 hinjD⟩
  set h : PlaneLine → ℝ := fun z => f (e z)
  have hbent : IsBentPlane h (R ^ 2) := by
    refine ⟨(hf.comp he.contMDiff).contDiff, fun z hz h0' => hreg _ hz ⟨hf.mdifferentiableAt (by simp), ?_⟩,
      fun z hz => ?_⟩
    · have hc := mfderiv_comp z (hf.mdifferentiableAt (by simp) (x := e z))
        ((he z).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, show fderiv ℝ (f ∘ e) z = 0 from h0'] at hc
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (bijective_differential (he z) (by simp)).2 w
      exact (ContinuousLinearMap.ext_iff.1 hc v).symm
    · rw [← hmem]
      refine hout (e z) (.inr ?_)
      rw [hφe]
      rw [hsq] at hz
      exact (sq_le_sq₀ hR.le (norm_nonneg _)).1 hz
  have hball : ∀ z, e z ∈ centredChartBall φ R ↔ planeLineSq z < R ^ 2 := fun z => by
    simp only [centredChartBall, mem_inter_iff, hes, true_and, mem_preimage, hφe,
      mem_ball_zero_iff, hsq]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).symm
  have H : IsBentOver C U {x | f x < 0} π e h (R ^ 2) := by
    refine ⟨hπl, hπi, he, hei, fun u => (hπC u).symm, hbent, hmem, fun z => Iff.rfl, fun x hx => ?_⟩
    by_cases hxs : x ∈ φ.source
    · refine hout x (.inr (le_of_lt ?_))
      have hlt := not_le.1 fun hle => hx (κ (φ x)) hle (heφ x hxs).symm
      rw [hsq, κ.symm_apply_apply] at hlt
      exact (sq_lt_sq₀ hR.le (norm_nonneg _)).1 hlt
    · exact hout x (.inl hxs)
  have hlevel : ∀ c : SimpleClosedCurve (𝓡 3) X, c.range ⊆ centredChartBall φ R → (∀ t, f (c t) = 0) →
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < R ^ 2} := by
    rintro c hc hc0 _ ⟨t, rfl⟩
    have hs := (hc (mem_range_self t)).1
    refine ⟨κ (φ (c.toFun t)), ⟨?_, ?_⟩, heφ _ hs⟩
    · show f (e _) = 0
      rw [heφ _ hs]
      exact hc0 t
    · rw [← hball, heφ _ hs]
      exact hc (mem_range_self t)
  have hdisc : ∀ (c : SimpleClosedCurve (𝓡 3) X) (W : Set X), c.BoundsSmoothDiscIn (W ∩ centredChartBall φ R) →
      c.range ⊆ centredChartBall φ R →
      BoundsPlaneDiscIn {z | e z ∈ W ∧ planeLineSq z < R ^ 2} (e ⁻¹' c.range) := by
    rintro c W ⟨d, hd, himm, hinj, hrim, hin⟩ hcr
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ d ⁻¹' φ.source := fun z hz => by
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact (hin ⟨z, mem_ball_zero_iff.2 h, rfl⟩).2.1
      · exact (hcr (hrim ▸ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩)).1
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (φ.open_source.preimage hd.continuous) hsub
    rw [thickening_closedBall hδ zero_le_one] at hδs
    let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 3, 1 + δ / 2, by positivity, by linarith⟩
    let ρ : ℂ → ℂ := fun z => χ z • z
    have hρ : ∀ z, d (ρ z) ∈ φ.source := fun z => by
      refine hδs (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      by_cases hz : χ.rOut ≤ ‖z‖
      · rw [χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
        positivity
      · have : ‖z‖ < 1 + δ / 2 := not_le.1 hz
        nlinarith [χ.le_one (x := z), norm_nonneg z, χ.nonneg (x := z)]
    have hρs : ContDiff ℝ ∞ ρ := (χ.contDiff (n := ⊤)).smul contDiff_id
    have hρev : ∀ z : ℂ, ‖z‖ ≤ 1 → ρ =ᶠ[𝓝 z] id := fun z hz => by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := z)
        (mem_ball_zero_iff.2 (show ‖z‖ < 1 + δ / 3 by linarith))] with w hw
      simp [ρ, hw]
    have hs : ContDiff ℝ ∞ fun z => κ (φ (d (ρ z))) := by
      refine κ.contDiff.comp (contMDiff_iff_contDiff.1 fun z => ?_)
      exact ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds (hρ z))).comp z
        (hd.comp hρs.contMDiff z)
    have hval : ∀ z : ℂ, ‖z‖ ≤ 1 → e (κ (φ (d (ρ z)))) = d z := fun z hz => by
      rw [heφ _ (hρ z), (hρev z hz).self_of_nhds]; rfl
    refine ⟨_, hs, fun z hz => ?_, fun x hx y hy hxy => ?_, ?_, ?_⟩
    · have heq : d =ᶠ[𝓝 z] e ∘ fun z => κ (φ (d (ρ z))) := by
        filter_upwards [hρev z hz] with w hw
        show d w = e (κ (φ (d (ρ w))))
        rw [heφ _ (hρ w), hw]; rfl
      have h1 := himm z hz
      rw [heq.mfderiv_eq, mfderiv_comp z ((he _).mdifferentiableAt (by simp))
        (hs.differentiable (by simp) z).mdifferentiableAt, mfderiv_eq_fderiv] at h1
      exact Injective.of_comp h1
    · refine hinj hx hy ?_
      rw [← hval x (mem_closedBall_zero_iff.1 hx), ← hval y (mem_closedBall_zero_iff.1 hy)]
      exact congrArg e hxy
    · ext w
      rw [mem_preimage, ← hrim]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hval z (mem_sphere_zero_iff_norm.1 hz).le).symm⟩
      · rintro ⟨z, hz, hzw⟩
        exact ⟨z, hz, hei ((hval z (mem_sphere_zero_iff_norm.1 hz).le).trans hzw)⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := hin ⟨z, hz, rfl⟩
      rw [← hval z (mem_ball_zero_iff.1 hz).le] at h1 h2
      exact ⟨h1, (hball _).1 h2⟩
  refine ⟨π, e, h, R ^ 2, a, b, H, by positivity, isOpen_lt hf.continuous continuous_const,
    hlevel a ha hfa, hlevel b hb hfb, hmeet, hdisc a _ hda ha, ?_⟩
  have := hdisc b _ hdb hb
  simpa only [mem_compl_iff, H.mem_closure_iff, not_le] using this

end Canon
