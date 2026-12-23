/-
The sense of the lifts of charts to the hyperbolic plane.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Lemmas.Topology.LocalTurning

/-!
# The sense of a uniformisation

A coordinate of the surface is positive for the immersion `j` and the field `N` when the images
of its two directions and `N` form a positive triple.  A uniformisation is positive when the
lifts of positive coordinates turn forwards.  The sense is the same at all points, as it does not
change along continuous paths in the hyperbolic plane.

## Main definitions and results

* `Skein.RogerYang.Classical.IsLocalLift`, `IsPositiveUniformization`.
* `Skein.RogerYang.Classical.IsLocalLift.turning_eq`: two lifts through a point turn alike.
* `Skein.RogerYang.Classical.exists_turning_eq`: there is one sense.
* `Skein.RogerYang.Classical.isPositiveUniformization_neg`: the sense after a change of the
  field.
-/

open scoped Manifold ContDiff MatrixGroups Topology
open UpperHalfPlane Set Filter Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S}

/-- The triple product of the images of the two directions of a coordinate and of the field. -/
def chartTriple (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (y : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (ζ : ℂ) : ℝ :=
  WithLp.ofLp (fderiv ℝ (fun w => j (chartPoint y κ w)) ζ 1) ⬝ᵥ
    crossProduct (WithLp.ofLp (fderiv ℝ (fun w => j (chartPoint y κ w)) ζ Complex.I))
      (WithLp.ofLp (N (chartPoint y κ ζ)))

/-- The map `L` lifts to the hyperbolic plane a closed disc of a positive coordinate. -/
structure IsLocalLift (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → S)
    (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℂ) (ρ : ℝ) (L : ℂ → ℍ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- The disc lies in the chart. -/
  mem_target : ∀ ζ ∈ Metric.closedBall c ρ,
    chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ ζ ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) y).target
  /-- The coordinate is positive on the disc. -/
  pos : ∀ ζ ∈ Metric.closedBall c ρ, 0 < chartTriple j N y κ ζ
  /-- The lift is continuous. -/
  continuousOn : ContinuousOn L (Metric.closedBall c ρ)
  /-- The lift lies over the disc. -/
  proj : ∀ ζ ∈ Metric.closedBall c ρ, ι (p (L ζ)) = chartPoint y κ ζ

/-- The lifts of positive coordinates turn forwards. -/
def IsPositiveUniformization (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3))
    (p : ℍ → S) : Prop :=
  ∀ y κ c ρ L, IsLocalLift ι j N p y κ c ρ L →
    Complex.HasTurning (fun ζ => (L ζ : ℂ)) c (2 * Real.pi * Complex.I)

omit [TopologicalSpace S] in
/-- A lift of a disc is injective. -/
theorem IsLocalLift.injOn {y : Sbar} {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℂ} {ρ : ℝ}
    {L : ℂ → ℍ} (hL : IsLocalLift ι j N p y κ c ρ L) : InjOn L (Metric.closedBall c ρ) :=
  fun a ha b hb e => by
    have h : chartPoint y κ a = chartPoint y κ b := by rw [← hL.proj a ha, ← hL.proj b hb, e]
    exact κ.injective (add_left_cancel ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm.injOn
      (hL.mem_target a ha) (hL.mem_target b hb) h))

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- The chart composed with the immersion is smooth. -/
theorem contDiffOn_comp_chartPoint (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (fun w => j (chartPoint y κ w))
      {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} := by
  have h : ContDiffOn ℝ ∞ (fun u => j ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm u))
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target :=
    contMDiffOn_iff_contDiffOn.1 (hj.comp_contMDiffOn contMDiffOn_chart_symm)
  exact h.comp (contDiff_const.add κ.toContinuousLinearEquiv.contDiff).contDiffOn fun _ hw => hw

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The points of a chart disc. -/
theorem isOpen_chartDomain (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsOpen {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) y).open_target.preimage
    (continuous_const.add κ.continuous)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The coordinate is continuous on its domain. -/
theorem continuousOn_chartPoint (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (chartPoint y κ) {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) y).continuousOn_symm.comp
    (continuous_const.add κ.continuous).continuousOn fun w hw => hw

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The origin of the coordinate is the point. -/
theorem chartPoint_zero (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    chartPoint y κ 0 = y := by
  rw [chartPoint, map_zero, add_zero,
    (chartAt (EuclideanSpace ℝ (Fin 2)) y).left_inv (mem_chart_source _ y)]

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- At the origin the triple product is that of the differential of the immersion. -/
theorem chartTriple_zero (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (y : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    chartTriple j N y κ 0 = immersionDeriv (𝓡 2) j y (κ 1) ⬝ᵥ
      crossProduct (immersionDeriv (𝓡 2) j y (κ Complex.I)) (WithLp.ofLp (N y)) := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y :=
    (hj y).mdifferentiableAt (by simp)
  have e : fderiv ℝ (fun w => j (chartPoint y κ w)) 0 =
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y).comp
        (κ.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    have h1 : HasFDerivAt (fun u => j ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm u))
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y)
        (chartAt (EuclideanSpace ℝ (Fin 2)) y y) := by
      have := hd.hasMFDerivAt.2
      exact hasFDerivWithinAt_univ.1
        (by simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using this)
    have h2 : HasFDerivAt (fun w : ℂ => chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w)
        (κ.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      κ.toContinuousLinearEquiv.hasFDerivAt.const_add _
    exact (HasFDerivAt.comp (𝕜 := ℝ) (0 : ℂ) (by rw [map_zero, add_zero]; exact h1) h2).fderiv
  simp only [chartTriple, e, chartPoint_zero]
  rfl

/-- The triple product is continuous in the point of the disc. -/
theorem continuousOn_chartTriple (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hN : Continuous N) (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (chartTriple j N y κ)
      {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} := by
  have hd := (contDiffOn_comp_chartPoint hj y κ).continuousOn_fderiv_of_isOpen
    (isOpen_chartDomain y κ) (by simp)
  have hv : ∀ v : ℂ, ContinuousOn
      (fun w => WithLp.ofLp (fderiv ℝ (fun w => j (chartPoint y κ w)) w v))
      {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} :=
    fun v => (PiLp.continuous_ofLp 2 _).comp_continuousOn (hd.clm_apply continuousOn_const)
  have h3 := (PiLp.continuous_ofLp 2 _).comp_continuousOn
    (hN.comp_continuousOn (continuousOn_chartPoint y κ))
  unfold chartTriple
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc : ∀ (v : ℂ) (i : Fin 3), ContinuousOn
      (fun w => WithLp.ofLp (fderiv ℝ (fun w => j (chartPoint y κ w)) w v) i) _ :=
    fun v i => (continuous_apply i).comp_continuousOn (hv v)
  have hn : ∀ i : Fin 3, ContinuousOn (fun w => WithLp.ofLp (N (chartPoint y κ w)) i) _ :=
    fun i => (continuous_apply i).comp_continuousOn h3
  exact (((hc 1 0).mul (((hc _ 1).mul (hn 2)).sub ((hc _ 2).mul (hn 1)))).add
    ((hc 1 1).mul (((hc _ 2).mul (hn 0)).sub ((hc _ 0).mul (hn 2))))).add
      ((hc 1 2).mul (((hc _ 0).mul (hn 1)).sub ((hc _ 1).mul (hn 0))))

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] in
/-- The triple product after a linear change of the two directions. -/
theorem triple_comp (B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (A : ℂ →L[ℝ] ℂ) (n : Fin 3 → ℝ) :
    WithLp.ofLp (B (A 1)) ⬝ᵥ crossProduct (WithLp.ofLp (B (A Complex.I))) n =
      LinearMap.det A.toLinearMap *
        (WithLp.ofLp (B 1) ⬝ᵥ crossProduct (WithLp.ofLp (B Complex.I)) n) := by
  have hB : ∀ v : ℂ, B v = v.re • B 1 + v.im • B Complex.I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  rw [hB (A 1), hB (A Complex.I), ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, cross_apply,
    dotProduct, Fin.sum_univ_three]
  ring

/-- **Lifts through one point turn alike.** -/
theorem IsLocalLift.turning_eq (hι : Function.Injective ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hp : IsLocalHomeomorph p)
    {y y' : Sbar} {κ κ' : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {c c' : ℂ} {ρ ρ' : ℝ}
    {L L' : ℂ → ℍ} (hL : IsLocalLift ι j N p y κ c ρ L) (hL' : IsLocalLift ι j N p y' κ' c' ρ' L')
    {ζ ζ' : ℂ} (hζ : ‖ζ - c‖ < ρ) (hζ' : ‖ζ' - c'‖ < ρ') (he : L ζ = L' ζ') {d d' : ℂ}
    (hd : Complex.HasTurning (fun w => (L w : ℂ)) ζ d)
    (hd' : Complex.HasTurning (fun w => (L' w : ℂ)) ζ' d') : d = d' := by
  classical
  have hmem : ζ ∈ Metric.closedBall c ρ := mem_closedBall_iff_norm.2 hζ.le
  have hmem' : ζ' ∈ Metric.closedBall c' ρ' := mem_closedBall_iff_norm.2 hζ'.le
  set ch := chartAt (EuclideanSpace ℝ (Fin 2)) y
  set ch' := chartAt (EuclideanSpace ℝ (Fin 2)) y'
  have hpt : chartPoint y κ ζ = chartPoint y' κ' ζ' := by
    rw [← hL.proj ζ hmem, ← hL'.proj ζ' hmem', he]
  let ψ : ℂ → ℂ := fun w => κ'.symm (ch' (chartPoint y κ w) - ch' y')
  have hψζ : ψ ζ = ζ' := by
    simp only [ψ, hpt]
    rw [show ch' (chartPoint y' κ' ζ') = ch' y' + κ' ζ' from
        ch'.right_inv (hL'.mem_target ζ' hmem'),
      add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  let W : Set ℂ := {w | ch y + κ w ∈ ch.target} ∩ chartPoint y κ ⁻¹' ch'.source
  have hWo : IsOpen W := (continuousOn_chartPoint y κ).isOpen_inter_preimage
    (isOpen_chartDomain y κ) ch'.open_source
  have hW : W ∈ 𝓝 ζ := hWo.mem_nhds ⟨hL.mem_target ζ hmem, by
    show chartPoint y κ ζ ∈ ch'.source
    rw [hpt]
    exact ch'.map_target (hL'.mem_target ζ' hmem')⟩
  have hψs : ContDiffOn ℝ ∞ ψ W := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (ch' ∘ ch.symm) (ch.target ∩ ch.symm ⁻¹' ch'.source) :=
      contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun u hu => hu.2
    exact κ'.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (((contMDiffOn_iff_contDiffOn.1 h1).comp
        (contDiff_const.add κ.toContinuousLinearEquiv.contDiff).contDiffOn fun _ hw => hw).sub
          contDiffOn_const)
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ ζ) ζ :=
    ((hψs.differentiableOn (by simp)).differentiableAt hW).hasFDerivAt
  have hback : ∀ w ∈ W, ch' y' + κ' (ψ w) ∈ ch'.target ∧
      chartPoint y' κ' (ψ w) = chartPoint y κ w := fun w hw => by
    have e : ch' y' + κ' (ψ w) = ch' (chartPoint y κ w) := by simp [ψ]
    refine ⟨e ▸ ch'.map_source hw.2, ?_⟩
    show ch'.symm (ch' y' + κ' (ψ w)) = _
    rw [e, ch'.left_inv hw.2]
  -- the derivative of the change of coordinates has positive determinant
  have hdet : 0 < LinearMap.det (fderiv ℝ ψ ζ).toLinearMap := by
    have hJ' : DifferentiableAt ℝ (fun w => j (chartPoint y' κ' w)) (ψ ζ) :=
      ((contDiffOn_comp_chartPoint hj y' κ').differentiableOn (by simp)).differentiableAt
        ((isOpen_chartDomain y' κ').mem_nhds (by rw [hψζ]; exact hL'.mem_target ζ' hmem'))
    have e : fderiv ℝ (fun w => j (chartPoint y κ w)) ζ =
        (fderiv ℝ (fun w => j (chartPoint y' κ' w)) (ψ ζ)).comp (fderiv ℝ ψ ζ) := by
      refine HasFDerivAt.fderiv ((hJ'.hasFDerivAt.comp ζ hψd).congr_of_eventuallyEq ?_)
      filter_upwards [hW] with w hw
      exact congrArg j (hback w hw).2.symm
    have h1 := hL.pos ζ hmem
    rw [chartTriple, e, hpt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      triple_comp, hψζ] at h1
    exact pos_of_mul_pos_left h1 (hL'.pos ζ' hmem').le
  -- near `ζ` the two lifts are related by the change of coordinates
  obtain ⟨V, hV, hxV, hinj⟩ := hp.isLocallyInjective (L ζ)
  have hcont : ContinuousAt L ζ :=
    hL.continuousOn.continuousAt (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hζ)) Metric.ball_subset_closedBall)
  have hball' : Metric.ball c' ρ' ∈ 𝓝 (ψ ζ) := by
    rw [hψζ]
    exact Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hζ')
  have hcont' : ContinuousAt (fun w => L' (ψ w)) ζ :=
    ((hL'.continuousOn.mono Metric.ball_subset_closedBall).continuousAt hball').comp
      hψd.continuousAt
  have hev : (fun w => (L' (ψ w) : ℂ)) =ᶠ[𝓝 ζ] fun w => (L w : ℂ) := by
    filter_upwards [hW, hcont.preimage_mem_nhds (hV.mem_nhds hxV),
      hcont'.preimage_mem_nhds (hV.mem_nhds (by rw [hψζ, ← he]; exact hxV)),
      hψd.continuousAt.preimage_mem_nhds hball', Metric.isOpen_ball.mem_nhds
        (mem_ball_iff_norm.2 hζ)] with w hw hwV hwV' hw' hwc
    refine congrArg _ (hinj hwV' hwV (hι ?_))
    rw [hL'.proj _ (Metric.ball_subset_closedBall hw'),
      hL.proj _ (Metric.ball_subset_closedBall hwc), (hback w hw).2]
  obtain ⟨r, hr, hsub⟩ : ∃ r > 0, Metric.closedBall ζ' r ⊆ Metric.closedBall c' ρ' :=
    ⟨ρ' - ‖ζ' - c'‖, sub_pos.2 hζ', fun w hw => by
      rw [mem_closedBall_iff_norm] at hw ⊢
      calc ‖w - c'‖ = ‖(w - ζ') + (ζ' - c')‖ := by rw [sub_add_sub_cancel]
        _ ≤ ρ' := (norm_add_le _ _).trans (by linarith)⟩
  refine hd.unique ((Complex.HasTurning.comp_right (L := fun w => (L' w : ℂ)) (by rwa [hψζ]) hr
    ?_ ?_ hψd hdet hW hψs.continuousOn).congr hev)
  · rw [hψζ]
    exact UpperHalfPlane.continuous_coe.comp_continuousOn (hL'.continuousOn.mono hsub)
  · rw [hψζ]
    exact fun a ha b hb e => hL'.injOn (hsub ha) (hsub hb) (UpperHalfPlane.ext e)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A coordinate that is positive at its origin. -/
theorem exists_chartTriple_pos (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) (y : Sbar) :
    ∃ κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), 0 < chartTriple j N y κ 0 := by
  let κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let κ' : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.conjLIE.trans κ
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 3 → ℝ) := immersionDeriv (𝓡 2) j y
  have hD : ∀ κ₀ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), chartTriple j N y κ₀ 0 =
      D (κ₀ 1) ⬝ᵥ crossProduct (D (κ₀ Complex.I)) (WithLp.ofLp (N y)) := fun κ₀ =>
    chartTriple_zero hj y κ₀
  have e : chartTriple j N y κ' 0 = -chartTriple j N y κ 0 := by
    rw [hD, hD]
    simp [κ', map_neg]
    rw [← dotProduct_neg, cross_anticomm]
  have hne : chartTriple j N y κ 0 ≠ 0 := by
    rw [hD, triple_product_eq_det]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have hw : D (v 0 • κ 1 + v 1 • κ Complex.I) =
        -v 2 • WithLp.ofLp (N y) := by
      rw [map_add, map_smul, map_smul]
      funext i
      have := congrFun hv i
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
      simp
      linarith
    have hv2 : v 2 = 0 := by
      by_contra h2
      refine notMem_range_immersionDeriv (htr y) ⟨(-v 2)⁻¹ • (v 0 • κ 1 + v 1 • κ Complex.I), ?_⟩
      show D _ = _
      rw [map_smul, hw, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 h2), one_smul]
    rw [hv2, neg_zero, zero_smul, ← map_zero D] at hw
    have h01 : (v 0 : ℂ) + (v 1 : ℂ) * Complex.I = 0 := by
      apply κ.injective
      rw [map_zero, ← (injective_immersionDeriv (hinj y) hw : _ = (0 : EuclideanSpace ℝ (Fin 2))),
        ← map_smul, ← map_smul, ← map_add]
      simp [Complex.real_smul]
    refine hv0 (funext fun i => ?_)
    fin_cases i
    · simpa using congrArg Complex.re h01
    · simpa using congrArg Complex.im h01
    · simpa using hv2
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨κ', by rw [e]; linarith⟩
  · exact ⟨κ, h⟩

/-- **A lift of a disc at every point.** -/
theorem exists_isLocalLift (hι : Topology.IsOpenEmbedding ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hp : IsLocalHomeomorph p) (x : ℍ) {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hκ : 0 < chartTriple j N (ι (p x)) κ 0) :
    ∃ ρ L, IsLocalLift ι j N p (ι (p x)) κ 0 ρ L ∧ L 0 = x := by
  set y := ι (p x)
  obtain ⟨e, hxe, he⟩ := hp x
  have : Nonempty S := ⟨p x⟩
  let f := hι.toOpenPartialHomeomorph ι
  let L : ℂ → ℍ := fun ζ => e.symm (f.symm (chartPoint y κ ζ))
  have h0 : (0 : ℂ) ∈ {w | chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ w ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target} := by simp
  have hyf : y ∈ f.target := by simp [f, y]
  have hfy : f.symm y = p x := hι.toOpenPartialHomeomorph_left_inv
  have hxt : p x ∈ e.target := by
    rw [he]
    exact e.map_source hxe
  let G := f.symm.trans e.symm
  have hyG : y ∈ G.source := by simp [G, hyf, hfy, hxt]
  have hA : ∀ᶠ ζ in 𝓝 (0 : ℂ), chartAt (EuclideanSpace ℝ (Fin 2)) y y + κ ζ ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target ∧ 0 < chartTriple j N y κ ζ ∧
        chartPoint y κ ζ ∈ G.source := by
    have ho := (isOpen_chartDomain y κ).mem_nhds h0
    refine Filter.Eventually.and ho (Filter.Eventually.and ?_ ?_)
    · exact ((continuousOn_chartTriple hj hN y κ).continuousAt ho).eventually (lt_mem_nhds hκ)
    · refine ((continuousOn_chartPoint y κ).continuousAt ho).eventually
        (G.open_source.mem_nhds ?_)
      rwa [chartPoint_zero]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hA
  have hsub : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (r / 2), dist ζ 0 < r := fun ζ hζ =>
    lt_of_le_of_lt hζ (by linarith)
  refine ⟨r / 2, L, ⟨by linarith, fun ζ hζ => (hball (hsub ζ hζ)).1,
    fun ζ hζ => (hball (hsub ζ hζ)).2.1, ?_, fun ζ hζ => ?_⟩, ?_⟩
  · exact (G.continuousOn.comp ((continuousOn_chartPoint y κ).mono fun ζ hζ =>
      (hball (hsub ζ hζ)).1) fun ζ hζ => (hball (hsub ζ hζ)).2.2)
  · obtain ⟨h1, h2⟩ := (hball (hsub ζ hζ)).2.2
    show ι (p (e.symm (f.symm (chartPoint y κ ζ)))) = _
    rw [he]
    exact (congrArg ι (e.right_inv h2)).trans (f.right_inv h1)
  · show e.symm (f.symm (chartPoint y κ 0)) = x
    rw [chartPoint_zero, hfy, he, e.left_inv hxe]

/-- **There is one sense.**  All lifts of positive coordinates turn alike. -/
theorem exists_turning_eq (hι : Topology.IsOpenEmbedding ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hp : IsLocalHomeomorph p) :
    ∃ d, ∀ y κ c ρ L, IsLocalLift ι j N p y κ c ρ L → ∀ ζ, ‖ζ - c‖ < ρ →
      Complex.HasTurning (fun w => (L w : ℂ)) ζ d := by
  have hturn : ∀ {y κ c ρ L}, IsLocalLift ι j N p y κ c ρ L → ∃ d, ∀ ζ, ‖ζ - c‖ < ρ →
      Complex.HasTurning (fun w => (L w : ℂ)) ζ d := fun hL =>
    Complex.exists_hasTurning hL.radius_pos
      (UpperHalfPlane.continuous_coe.comp_continuousOn hL.continuousOn)
      fun a ha b hb e => hL.injOn ha hb (UpperHalfPlane.ext e)
  choose κ hκ using exists_chartTriple_pos hj hinj htr
  choose ρ L hL hL0 using fun x => exists_isLocalLift hι hj hN hp x (hκ (ι (p x)))
  choose D hD using fun x => hturn (hL x)
  -- the sense is locally constant
  have hloc : IsLocallyConstant D := by
    refine (IsLocallyConstant.iff_eventually_eq D).2 fun x => ?_
    have hopen : L x '' Metric.ball 0 (ρ x) ∈ 𝓝 x := by
      obtain ⟨V, hV, hxV, hVinj⟩ := hp.isLocallyInjective x
      let ch := chartAt (EuclideanSpace ℝ (Fin 2)) (ι (p x))
      let T : Set Sbar := ch.source ∩
        ch ⁻¹' ((fun w => ch (ι (p x)) + κ (ι (p x)) w) '' (Metric.ball 0 (ρ x) ∩ L x ⁻¹' V))
      have hbo : IsOpen (Metric.ball 0 (ρ x) ∩ L x ⁻¹' V) :=
        ((hL x).continuousOn.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
          Metric.isOpen_ball hV
      have hT : IsOpen T := ch.continuousOn.isOpen_inter_preimage ch.open_source
        (((κ (ι (p x))).toHomeomorph.trans (Homeomorph.addLeft (ch (ι (p x))))).isOpenMap _ hbo)
      have hxT : ι (p x) ∈ T := ⟨mem_chart_source _ _,
        0, ⟨Metric.mem_ball_self (hL x).radius_pos, by rw [mem_preimage, hL0]; exact hxV⟩, by simp⟩
      refine Filter.mem_of_superset ((hV.inter
        (hT.preimage (hι.continuous.comp hp.continuous))).mem_nhds ⟨hxV, hxT⟩) ?_
      rintro u ⟨huV, hus, w, ⟨hw, hwV⟩, e⟩
      refine ⟨w, hw, hVinj hwV huV (hι.injective ?_)⟩
      rw [(hL x).proj w (Metric.ball_subset_closedBall hw)]
      show ch.symm (ch (ι (p x)) + κ (ι (p x)) w) = _
      exact (congrArg ch.symm e).trans (ch.left_inv hus)
    filter_upwards [hopen] with x' ⟨w, hw, hwx⟩
    refine (hL x').turning_eq hι.injective hj hp (hL x) (ζ := 0) (ζ' := w)
      (by simpa using (hL x').radius_pos) (by simpa using hw) ?_ (hD x' 0 ?_) (hD x w ?_)
    · rw [hL0, hwx]
    · simpa using (hL x').radius_pos
    · simpa using hw
  refine ⟨D UpperHalfPlane.I, fun y κ' c ρ' L' hL' ζ hζ => ?_⟩
  obtain ⟨d', hd'⟩ := hturn hL'
  have h0 : ‖(0 : ℂ) - 0‖ < ρ (L' ζ) := by simpa using (hL (L' ζ)).radius_pos
  rw [hloc.apply_eq_of_preconnectedSpace UpperHalfPlane.I (L' ζ),
    ← hL'.turning_eq hι.injective hj hp (hL (L' ζ)) hζ h0 (hL0 _).symm (hd' ζ hζ) (hD _ 0 h0)]
  exact hd' ζ hζ

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- A change of sign of the field turns positive coordinates into mirrored ones. -/
theorem chartTriple_conj (y : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (ζ : ℂ) :
    chartTriple j N y (Complex.conjLIE.trans κ) ζ =
      chartTriple j (fun x => -N x) y κ (starRingEnd ℂ ζ) := by
  have e : (fun w => j (chartPoint y (Complex.conjLIE.trans κ) w)) =
      (fun w => j (chartPoint y κ w)) ∘ Complex.conjCLE := rfl
  unfold chartTriple
  rw [e, ContinuousLinearEquiv.comp_right_fderiv]
  simp [chartPoint]

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- **Reversing the field reverses the sense.** -/
theorem isPositiveUniformization_neg {d : ℂ}
    (h : ∀ y κ c ρ L, IsLocalLift ι j N p y κ c ρ L → ∀ ζ, ‖ζ - c‖ < ρ →
      Complex.HasTurning (fun w => (L w : ℂ)) ζ d)
    (hd : d = -(2 * Real.pi * Complex.I)) :
    IsPositiveUniformization ι j (fun x => -N x) p := by
  intro y κ c ρ L hL
  have hmem : ∀ ζ ∈ Metric.closedBall (starRingEnd ℂ c) ρ,
      starRingEnd ℂ ζ ∈ Metric.closedBall c ρ := fun ζ hζ => by
    rw [mem_closedBall_iff_norm, ← Complex.norm_conj, map_sub, Complex.conj_conj,
      ← mem_closedBall_iff_norm]
    exact hζ
  have hL' : IsLocalLift ι j N p y (Complex.conjLIE.trans κ) (starRingEnd ℂ c) ρ
      (fun w => L (starRingEnd ℂ w)) :=
    ⟨hL.radius_pos, fun ζ hζ => hL.mem_target _ (hmem ζ hζ),
      fun ζ hζ => by rw [chartTriple_conj]; exact hL.pos _ (hmem ζ hζ),
      hL.continuousOn.comp Complex.continuous_conj.continuousOn hmem,
      fun ζ hζ => hL.proj _ (hmem ζ hζ)⟩
  have hu := h _ _ _ _ _ hL' (starRingEnd ℂ c) (by simpa using hL.radius_pos)
  have := hu.of_comp_conj (F := fun w => (L w : ℂ)) hL.radius_pos
    (UpperHalfPlane.continuous_coe.comp_continuousOn hL.continuousOn)
    fun a ha b hb e => hL.injOn ha hb (UpperHalfPlane.ext e)
  rwa [hd, neg_neg] at this

end Skein.RogerYang.Classical
