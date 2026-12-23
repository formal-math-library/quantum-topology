/-
Charts of a surface with boundary changed by diffeomorphisms of the plane.
-/
import Canon.Lemmas.RiemannSurface.BranchedAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes of coordinates of the half-plane

A diffeomorphism between open sets of the plane that respects the closed upper half-plane restricts
to a diffeomorphism of the model half-plane, so a chart followed by it is again a chart of the
smooth structure.  A smooth map of the plane with invertible derivative at a real point, real on
the real line and pointing upwards there, is such a diffeomorphism near the point.

## Main definitions

* `EuclideanHalfSpace.restrictPlane`: the restriction to the model half-plane.

## Main results

* `EuclideanHalfSpace.restrictPlane_mem_contDiffGroupoid`.
* `EuclideanHalfSpace.trans_restrictPlane_mem_maximalAtlas`.
* `Complex.exists_openPartialHomeomorph_of_injective_fderiv`,
  `Complex.exists_openPartialHomeomorph_halfPlane`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EuclideanHalfSpace

variable (Θ : OpenPartialHomeomorph ℂ ℂ) (h : ∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im)

include h in
/-- The inverse respects the half-plane too. -/
theorem im_symm_nonneg {w : ℂ} (hw : w ∈ Θ.target) (hi : 0 ≤ w.im) : 0 ≤ (Θ.symm w).im := by
  rw [← h _ (Θ.map_target hw), Θ.right_inv hw]
  exact hi

/-- The restriction to the model half-plane of a change of coordinates of the plane that respects
it. -/
def restrictPlane :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  toFun v := ofComplex (Θ (toComplex v))
  invFun v := ofComplex (Θ.symm (toComplex v))
  source := toComplex ⁻¹' Θ.source
  target := toComplex ⁻¹' Θ.target
  map_source' v hv := by
    show toComplex (ofComplex _) ∈ Θ.target
    rw [toComplex_ofComplex ((h _ hv).2 v.2)]
    exact Θ.map_source hv
  map_target' v hv := by
    show toComplex (ofComplex _) ∈ Θ.source
    rw [toComplex_ofComplex (im_symm_nonneg Θ h hv v.2)]
    exact Θ.map_target hv
  left_inv' v hv := by
    rw [toComplex_ofComplex ((h _ hv).2 v.2), Θ.left_inv hv, ofComplex_toComplex]
  right_inv' v hv := by
    rw [toComplex_ofComplex (im_symm_nonneg Θ h hv v.2), Θ.right_inv hv, ofComplex_toComplex]
  open_source := Θ.open_source.preimage continuous_toComplex
  open_target := Θ.open_target.preimage continuous_toComplex
  continuousOn_toFun := continuous_ofComplex.comp_continuousOn
    (Θ.continuousOn.comp continuous_toComplex.continuousOn fun _ hv => hv)
  continuousOn_invFun := continuous_ofComplex.comp_continuousOn
    (Θ.continuousOn_symm.comp continuous_toComplex.continuousOn fun _ hv => hv)

/-- In the complex coordinate the restriction is the map of the plane. -/
theorem toComplex_restrictPlane {v : EuclideanHalfSpace 2} (hv : toComplex v ∈ Θ.source) :
    toComplex (restrictPlane Θ h v) = Θ (toComplex v) :=
  toComplex_ofComplex ((h _ hv).2 v.2)

/-- A smooth map of the plane that respects the half-plane is smooth on the model half-plane. -/
theorem contDiffOn_ofComplex_comp {F : ℂ → ℂ} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U)
    (hU : ∀ z ∈ U, 0 ≤ z.im → 0 ≤ (F z).im) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (fun v => ofComplex (F (toComplex v))) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (toComplex ⁻¹' U) ∩ range (𝓡∂ 2)) := by
  have hval : ∀ u ∈ range (𝓡∂ 2), toComplex ((𝓡∂ 2).symm u) = (⟨u 1, u 0⟩ : ℂ) := fun u hu => by
    have h1 := (𝓡∂ 2).right_inv hu
    simp only [modelWithCornersEuclideanHalfSpace_toFun] at h1
    rw [toComplex, h1]
  refine ContDiffOn.congr (f := fun u : EuclideanSpace ℝ (Fin 2) => (WithLp.toLp 2
      ![(F ⟨u 1, u 0⟩).im, (F ⟨u 1, u 0⟩).re] : EuclideanSpace ℝ (Fin 2)))
    (DiscBranchedCover.contDiff_toModel.comp_contDiffOn
      (hF.comp DiscBranchedCover.contDiff_fromModel.contDiffOn fun u hu => ?_)) fun u hu => ?_
  · rw [← hval u hu.2]
    exact hu.1
  · have h0 : 0 ≤ (F ⟨u 1, u 0⟩).im := by
      rw [← hval u hu.2]
      exact hU _ hu.1 ((𝓡∂ 2).symm u).2
    show (ofComplex (F (toComplex ((𝓡∂ 2).symm u)))).val = _
    rw [hval u hu.2]
    exact PiLp.ext <| Fin.forall_fin_two.2
      ⟨by simpa using (ofComplex_val h0).1, by simpa using (ofComplex_val h0).2⟩

/-- A diffeomorphism of the plane that respects the half-plane restricts to one of the model. -/
theorem restrictPlane_mem_contDiffGroupoid (hΘ : ContDiffOn ℝ ∞ Θ Θ.source)
    (hΘ' : ContDiffOn ℝ ∞ Θ.symm Θ.target) :
    restrictPlane Θ h ∈ contDiffGroupoid ∞ (𝓡∂ 2) :=
  mem_groupoid_of_pregroupoid.2
    ⟨contDiffOn_ofComplex_comp hΘ fun z hz => (h z hz).2,
      contDiffOn_ofComplex_comp hΘ' fun _ hw => im_symm_nonneg Θ h hw⟩

/-- A chart followed by such a diffeomorphism is a chart of the same smooth structure. -/
theorem trans_restrictPlane_mem_maximalAtlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) (hΘ : ContDiffOn ℝ ∞ Θ Θ.source)
    (hΘ' : ContDiffOn ℝ ∞ Θ.symm Θ.target) :
    e ≫ₕ restrictPlane Θ h ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M := fun e' he' => by
  have hG := restrictPlane_mem_contDiffGroupoid Θ h hΘ hΘ'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡∂ 2)).trans ((contDiffGroupoid ∞ (𝓡∂ 2)).symm hG) (he e' he').1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡∂ 2)).trans (he e' he').2 hG

end EuclideanHalfSpace

namespace Complex

/-- A smooth map of the plane with injective derivative at a point is a diffeomorphism near it. -/
theorem exists_openPartialHomeomorph_of_injective_fderiv {F : ℂ → ℂ} {U : Set ℂ} {x : ℂ}
    (hU : IsOpen U) (hx : x ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hd : Function.Injective (fderiv ℝ F x)) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ, x ∈ Θ.source ∧ Θ.source ⊆ U ∧ EqOn Θ F Θ.source ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  set G : Set ℂ := U ∩ fderiv ℝ F ⁻¹' range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
  have hGo : IsOpen G := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ) (F := ℂ))
  have hxG : x ∈ G := ⟨hx, (LinearEquiv.ofInjectiveEndo _ hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨L, hL⟩ := hxG.2
  have hst : HasStrictFDerivAt F (L : ℂ →L[ℝ] ℂ) x :=
    hL ▸ (hF.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt (by simp)
  refine ⟨(hst.toOpenPartialHomeomorph F).restrOpen G hGo, ⟨hst.mem_toOpenPartialHomeomorph_source,
    hxG⟩, fun z hz => hz.2.1, fun z _ => by simp, ?_, fun w hw => ?_⟩
  · exact (hF.mono fun z hz => hz.2.1).congr fun z _ => by simp
  · set Θ := (hst.toOpenPartialHomeomorph F).restrOpen G hGo
    have hz := Θ.map_target hw
    obtain ⟨L', hL'⟩ := hz.2.2
    have hc := hF.contDiffAt (hU.mem_nhds hz.2.1)
    refine (Θ.contDiffAt_symm (f₀' := L') hw ?_ ?_).contDiffWithinAt
    · rw [hL', show (Θ : ℂ → ℂ) = F from funext fun z => by simp [Θ]]
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    · rw [show (Θ : ℂ → ℂ) = F from funext fun z => by simp [Θ]]
      exact hc

/-- Near a real point, a smooth map real on the real line whose derivative there is injective and
points upwards is a diffeomorphism respecting the upper half-plane. -/
theorem exists_openPartialHomeomorph_halfPlane {F : ℂ → ℂ} {U : Set ℂ} {x : ℂ}
    (hU : IsOpen U) (hx : x ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hd : Function.Injective (fderiv ℝ F x)) (hreal : ∀ z ∈ U, z.im = 0 → (F z).im = 0)
    (hx0 : x.im = 0) (hup : 0 < (fderiv ℝ F x I).im) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ, x ∈ Θ.source ∧ Θ.source ⊆ U ∧ EqOn Θ F Θ.source ∧
      (∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im) ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  obtain ⟨Θ, hxΘ, hΘU, hΘF, hc, hc'⟩ := exists_openPartialHomeomorph_of_injective_fderiv hU hx hF hd
  have hev : ∀ᶠ z in 𝓝 x, z ∈ Θ.source ∧ 0 < (fderiv ℝ F z I).im :=
    inter_mem (Θ.open_source.mem_nhds hxΘ) ((continuous_im.continuousAt.comp
      (((hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)).clm_apply
        continuousAt_const)).eventually_const_lt hup)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨Θ.restrOpen (ball x δ) isOpen_ball, ⟨hxΘ, mem_ball_self hδ⟩, fun z hz => hΘU hz.1,
    fun z hz => hΘF hz.1, fun z hz => ?_, hc.mono fun z hz => hz.1,
    hc'.mono inter_subset_left⟩
  -- on a vertical segment the imaginary part of the value increases
  set g : ℝ → ℝ := fun y => (F ⟨z.re, y⟩).im
  set J : Set ℝ := (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) ⁻¹' ball x δ
  have hline : ∀ y : ℝ, (⟨z.re, y⟩ : ℂ) = (z.re : ℂ) + y • I := fun y => by
    apply Complex.ext <;> simp
  have hJ : Convex ℝ J := by
    have : J = (fun y : ℝ => y • I) ⁻¹' ((fun w : ℂ => (z.re : ℂ) + w) ⁻¹' ball x δ) := by
      ext y
      simp only [J, mem_preimage, hline]
    rw [this]
    exact ((convex_ball x δ).translate_preimage_right _).linear_preimage
      (LinearMap.toSpanSingleton ℝ ℂ I)
  have hd' : ∀ y ∈ J, HasDerivAt g (fderiv ℝ F ⟨z.re, y⟩ I).im y := fun y hy => by
    have h1 : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) I y := by
      simpa [hline] using ((hasDerivAt_id y).smul_const I).const_add (z.re : ℂ)
    exact (imCLM.hasFDerivAt.comp_hasDerivAt y (((hF.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hΘU (hball _ hy).1))).hasFDerivAt.comp_hasDerivAt y h1))
  have hmono : StrictMonoOn g J := strictMonoOn_of_deriv_pos hJ
    (fun y hy => (hd' y hy).continuousAt.continuousWithinAt) fun y hy => by
      have hy' : y ∈ J := interior_subset hy
      rw [(hd' y hy').deriv]
      exact (hball _ hy').2
  have h0 : (0 : ℝ) ∈ J := by
    show (⟨z.re, 0⟩ : ℂ) ∈ ball x δ
    have hz' : ‖z - x‖ < δ := mem_ball_iff_norm.1 hz.2
    rw [mem_ball_iff_norm, show (⟨z.re, 0⟩ : ℂ) - x = ((z - x).re : ℂ) from
      Complex.ext (by simp) (by simp [hx0]), norm_real, Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans_lt hz'
  have hzJ : z.im ∈ J := hz.2
  have hg0 : g 0 = 0 := hreal _ (hΘU (hball _ h0).1) rfl
  have hgz : g z.im = (Θ z).im := by rw [hΘF hz.1]
  show 0 ≤ (Θ z).im ↔ 0 ≤ z.im
  have h1 := hmono.le_iff_le h0 hzJ
  rw [hg0] at h1
  rwa [← hgz]

end Complex
