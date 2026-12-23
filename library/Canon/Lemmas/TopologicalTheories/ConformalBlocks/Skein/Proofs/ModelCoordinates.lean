/-
The model of a standard sphere read in the chart opposite its first point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.MotionCriterion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.SphereModel

/-!
# The model in the chart opposite the first point

Left of `2 m` the model of the sphere with `m + 1` points is the composite of the coordinate of
the middle chart and a real Möbius map into the chart opposite the first point, whose derivative
is a positive multiple of the square of the inverse of a number with positive real part.  So a
motion of the model supported left of the last point is a motion of that chart whose frames are
read off by the chain rule.

## Main definitions and results

* `FarTopology.ConformalBlocks.Skein.modelCoord f`, `modelPlace m f`: the coordinates.
* `FarTopology.ConformalBlocks.Skein.exists_modelFamily`: motions of the model in the chart.
* `FarTopology.ConformalBlocks.Skein.exists_pos_fderiv_modelFamily`: their frames.
-/

open Set Filter Function BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks.PlanarMotion
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The coordinate of the middle chart at a point of the model. -/
def modelCoord (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I

/-- The derivative of the coordinate of the middle chart. -/
def modelCoordDeriv (f : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  -((Complex.ofRealCLM.comp (deriv f z.re • Complex.reCLM)) +
    ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
      (Complex.ofRealCLM.comp Complex.imCLM))

/-- The coefficient of the change to the chart opposite the first point. -/
def modelShift (m : ℕ) : ℝ :=
  Real.tan (-(Real.pi / (2 * ((m : ℝ) + 1))))

/-- The place in the chart opposite the first point of a point of the model. -/
def modelPlace (m : ℕ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  equatorMobius (modelShift m) (modelCoord f z)

/-- The stretching of the change of chart at a point of the model. -/
def modelSlope (m : ℕ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  (1 + (modelShift m : ℂ) ^ 2) / (1 - modelShift m * modelCoord f z) ^ 2

variable {m : ℕ} {f : ℝ → ℝ}

/-- The coordinate is differentiable with its derivative. -/
theorem hasFDerivAt_modelCoord (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    HasFDerivAt (modelCoord f) (modelCoordDeriv f z) z := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
    (((hf.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  have h2 := (((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
    (Complex.ofRealCLM.comp Complex.imCLM)).hasFDerivAt (x := z)
  refine (h1.add h2).neg.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [modelCoord]
  ring

/-- The derivative takes downward to upward. -/
theorem modelCoordDeriv_neg_I (f : ℝ → ℝ) (z : ℂ) :
    modelCoordDeriv f z (-Complex.I) = Complex.I := by
  simp [modelCoordDeriv]

/-- The change of chart is positive at the real part of the points left of `2 m`. -/
theorem re_one_sub_modelShift_mul_pos (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) : 0 < (1 - (modelShift m : ℂ) * modelCoord f z).re := by
  have hre : (1 - (modelShift m : ℂ) * modelCoord f z).re =
      1 - Real.tan (Real.pi / (2 * ((m : ℝ) + 1))) * f z.re := by
    rw [modelShift, Real.tan_neg]
    generalize Real.tan (Real.pi / (2 * ((m : ℝ) + 1))) = t
    simp [modelCoord, sub_eq_add_neg]
  rw [hre, sub_pos]
  have hlast := hfk (Fin.last m)
  rw [Fin.val_last, halfCoord, Fin.val_last] at hlast
  have hπ := Real.pi_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlt : f z.re < Real.tan (Real.pi / 2 - Real.pi / (2 * ((m : ℝ) + 1))) := by
    refine lt_of_lt_of_eq (strictMono_of_deriv_pos hfd hz) (hlast.trans (congrArg Real.tan ?_))
    push_cast
    field_simp
    ring
  rw [Real.tan_pi_div_two_sub] at hlt
  have hpos : 0 < Real.tan (Real.pi / (2 * ((m : ℝ) + 1))) := by
    refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
    rw [div_lt_div_iff_of_pos_left hπ (by positivity) two_pos]
    linarith
  calc _ < Real.tan (Real.pi / (2 * ((m : ℝ) + 1))) *
        (Real.tan (Real.pi / (2 * ((m : ℝ) + 1))))⁻¹ := mul_lt_mul_of_pos_left hlt hpos
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- Left of `2 m` the change of chart has no pole. -/
theorem one_sub_modelShift_mul_ne (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) : 1 - (modelShift m : ℂ) * modelCoord f z ≠ 0 := fun h => by
  have := re_one_sub_modelShift_mul_pos hm hfd hfk hz
  simp [h] at this

/-- The stretching is off the negative axis. -/
theorem modelSlope_mem_slitPlane (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) : modelSlope m f z ∈ Complex.slitPlane := by
  have h := inv_sq_mem_slitPlane (re_one_sub_modelShift_mul_pos hm hfd hfk hz)
  have hc : (0 : ℝ) < 1 + modelShift m ^ 2 := by positivity
  rw [modelSlope, div_eq_mul_inv, ← inv_pow,
    show (1 : ℂ) + (modelShift m : ℂ) ^ 2 = ((1 + modelShift m ^ 2 : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact h.imp (mul_pos hc) (mul_ne_zero hc.ne')

/-- On the real axis left of `2 m` the stretching is a positive number. -/
theorem exists_modelSlope_eq (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) (hi : z.im = 0) : ∃ r : ℝ, 0 < r ∧ modelSlope m f z = r := by
  refine ⟨(1 + modelShift m ^ 2) / (1 - modelShift m * -f z.re) ^ 2, ?_, ?_⟩
  · refine div_pos (by positivity) (pow_pos ?_ 2)
    simpa [modelCoord] using re_one_sub_modelShift_mul_pos hm hfd hfk hz
  · simp [modelSlope, modelCoord, hi]

/-- The place is differentiable left of `2 m`. -/
theorem hasFDerivAt_modelPlace (hm : 1 ≤ m) (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) : HasFDerivAt (modelPlace m f)
      ((ContinuousLinearMap.mul ℝ ℂ (modelSlope m f z)).comp (modelCoordDeriv f z)) z := by
  have h := hasDerivAt_equatorMobius (one_sub_modelShift_mul_ne hm hfd hfk hz)
  refine HasFDerivAt.comp z (g := equatorMobius (modelShift m))
    ((h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_) (hasFDerivAt_modelCoord hf z)
  ext w
  simp [modelSlope, mul_comm]

/-- The middle chart read in the chart opposite the first point. -/
theorem equatorChart_modelPlace (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) :
    equatorChart Real.pi (modelPlace m f z) =
      equatorChart (middleAngle (m + 1)) (modelCoord f z) := by
  have hπ := Real.pi_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := -(Real.pi / ((m : ℝ) + 1)) with hδ
  have h2 : δ / 2 = -(Real.pi / (2 * ((m : ℝ) + 1))) := by
    rw [hδ]
    field_simp
  have hs : Real.tan (δ / 2) = modelShift m := by rw [modelShift, h2]
  have hmid : middleAngle (m + 1) = Real.pi + δ := by
    rw [middleAngle, hδ]
    push_cast
    field_simp
    ring
  have hcos : Real.cos (δ / 2) ≠ 0 := by
    rw [h2, Real.cos_neg]
    have h0 : 0 < Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
    refine (Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩).ne'
    rw [div_lt_div_iff_of_pos_left hπ (by positivity) two_pos]
    linarith
  refine Subtype.ext ?_
  show chartVec Real.pi _ = chartVec _ _
  rw [hmid, equatorChart_add Real.pi hcos
    (hs ▸ one_sub_modelShift_mul_ne hm hfd hfk hz), hs]
  rfl

/-- The imaginary part of a place has the sign opposite to that of the point. -/
theorem sign_im_modelPlace (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) :
    SignType.sign (modelPlace m f z).im = SignType.sign (-z.im) := by
  have hn : 0 < Complex.normSq (1 - (modelShift m : ℂ) * modelCoord f z) :=
    Complex.normSq_pos.2 (one_sub_modelShift_mul_ne hm hfd hfk hz)
  have him : (modelPlace m f z).im = -z.im * ((1 + modelShift m ^ 2) /
      Complex.normSq (1 - (modelShift m : ℂ) * modelCoord f z)) := by
    rw [modelPlace, equatorMobius, Complex.div_im]
    simp [modelCoord]
    field_simp
    ring
  rw [him, sign_mul, sign_pos (div_pos (by positivity) hn), mul_one]

variable {Φ : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier}
  (hΦ : ∀ z : ℂ, Φ (z : OnePoint ℂ) = equatorChart (middleAngle (m + 1)) (modelCoord f z))

include hΦ

/-- A point of the model left of `2 m` in the chart opposite the first point. -/
theorem equatorChart_modelPlace_eq (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {z : ℂ}
    (hz : z.re < 2 * m) : equatorChart Real.pi (modelPlace m f z) = Φ (z : OnePoint ℂ) :=
  (equatorChart_modelPlace hm hfd hfk hz).trans (hΦ z).symm

/-- The points `2 k` of the model are the standard points. -/
theorem model_two_mul (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k)
    (k : Fin (m + 1)) :
    Φ ((2 * (k : ℕ) : ℂ) : OnePoint ℂ) = standardPoint (m + 1) k.rev := by
  rw [hΦ, ← equatorChart_halfCoord k]
  congr 1
  simp [modelCoord, hfk k]

/-- The places of the points `2 k` are the marks. -/
theorem modelPlace_two_mul (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {k : Fin (m + 1)}
    {l : Fin m} (h : k.rev = l.succ) :
    modelPlace m f (2 * (k : ℕ)) = markPoint m l := by
  refine injective_equatorChart Real.pi ?_
  rw [equatorChart_modelPlace_eq hΦ hm hfd hfk, model_two_mul hΦ hfk, equatorChart_markPoint, h]
  have hk : (k : ℕ) < m := by
    have := congrArg Fin.val h
    simp [Fin.val_rev] at this
    omega
  rw [show (2 * ((k : ℕ) : ℂ)).re = 2 * ((k : ℕ) : ℝ) by simp]
  have : ((k : ℕ) : ℝ) < m := by exact_mod_cast hk
  linarith

/-- **A motion of the model supported left of the last point**, on the sphere and in the chart
opposite the first point. -/
theorem exists_modelFamily (hm : 1 ≤ m) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k)
    (hΦl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => Φ (z : OnePoint ℂ)))
    {R : ℝ → ℂ → ℂ} (hR : IsPlaneFamily R)
    (hfix : ∀ τ z, 2 * (m : ℝ) - 1 / 2 ≤ z.re → R τ z = z) :
    ∃ (Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier) (F : ℝ → ℂ → ℂ),
      IsPlaneFamily F ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ψ q.1 q.2) ∧
      (∀ τ (z : ℂ), Ψ τ (Φ (z : OnePoint ℂ)) = Φ ((R τ z : ℂ) : OnePoint ℂ)) ∧
      (∀ τ, Ψ τ (Φ OnePoint.infty) = Φ OnePoint.infty) ∧
      (∀ τ, ∀ᶠ p in 𝓝 (standardPoint (m + 1) 0), Ψ τ p = p) ∧
      (∀ τ z, Ψ τ (equatorChart Real.pi z) = equatorChart Real.pi (F τ z)) ∧
      (∀ τ (z : ℂ), z.re < 2 * m →
        (R τ z).re < 2 * m ∧ F τ (modelPlace m f z) = modelPlace m f (R τ z)) ∧
      ∀ τ, (∀ z, R τ z = z) → (∀ z, F τ z = z) ∧ Ψ τ = Diffeomorph.refl (𝓡 2) _ ∞ := by
  obtain ⟨S, hS, hl, hr⟩ := hR.exists_symm
  obtain ⟨a, ha⟩ := hR.exists_radius
  obtain ⟨b, hb⟩ := hS.exists_radius
  set e : ℂ → (ClosedOrientedManifold.sphere 2).carrier := fun z => Φ (z : OnePoint ℂ)
  have hemb : Topology.IsOpenEmbedding e :=
    Φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z =>
    (hΦl z).mfderivToContinuousLinearEquiv (by simp) |>.bijective
  have hout : ∀ (G : ℝ → ℂ → ℂ) (c : ℝ), (∀ τ z, c ≤ ‖z‖ → G τ z = z) →
      ∀ τ z, z ∉ Metric.closedBall (0 : ℂ) c → G τ z = z := fun G c hG τ z hz =>
    hG τ z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hsR := Port.contMDiff_extendById hΦl.contMDiff hemb hbij hR.contDiff
    (isCompact_closedBall 0 a) (hout R a ha)
  have hsS := Port.contMDiff_extendById hΦl.contMDiff hemb hbij hS.contDiff
    (isCompact_closedBall 0 b) (hout S b hb)
  have hinf : OnePoint.infty ∉ range ((↑) : ℂ → OnePoint ℂ) := OnePoint.infty_notMem_range_coe
  have hinv : ∀ (g g' : ℂ → ℂ), (∀ z, g' (g z) = z) → ∀ p,
      Port.extendById e g' (Port.extendById e g p) = p := fun g g' hg p => by
    obtain ⟨q, rfl⟩ := Φ.surjective p
    induction q using OnePoint.rec with
    | infty =>
      have h : ∀ k : ℂ → ℂ, Port.extendById e k (Φ OnePoint.infty) = Φ OnePoint.infty := fun k =>
        Function.extend_apply' _ _ _ (by rintro ⟨z, hz⟩; exact hinf ⟨z, Φ.injective hz⟩)
      rw [h, h]
    | coe z =>
      show Port.extendById e g' (Port.extendById e g (e z)) = e z
      rw [Port.extendById_apply hemb.injective, Port.extendById_apply hemb.injective, hg]
  let Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := fun τ =>
    { toFun := Port.extendById e (R τ)
      invFun := Port.extendById e (S τ)
      left_inv := hinv _ _ (hl τ)
      right_inv := hinv _ _ (hr τ)
      contMDiff_toFun := hsR.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsS.comp (contMDiff_const.prodMk contMDiff_id) }
  have hΨe : ∀ τ z, Ψ τ (e z) = e (R τ z) := fun τ z => Port.extendById_apply hemb.injective _ z
  -- the half plane right of the last point is fixed, so the first standard point is
  have hlast : e (2 * (m : ℂ)) = standardPoint (m + 1) 0 := by
    simpa [e, Fin.rev_last] using model_two_mul hΦ hfk (Fin.last m)
  set V : Set (ClosedOrientedManifold.sphere 2).carrier :=
    e '' {z : ℂ | 2 * (m : ℝ) - 1 / 2 < z.re}
  have hV : V ∈ 𝓝 (standardPoint (m + 1) 0) := by
    rw [← hlast]
    refine hemb.isOpenMap.image_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re
      ).mem_nhds ?_)
    simp
  have hVfix : ∀ τ, ∀ p ∈ V, Ψ τ p = p := by
    rintro τ _ ⟨z, hz, rfl⟩
    rw [hΨe, hfix τ z (le_of_lt hz)]
  obtain ⟨F, hF, hΨF⟩ := exists_planeFamily Ψ hsR hV hVfix
  refine ⟨Ψ, F, hF, hsR, hΨe, fun τ => Function.extend_apply' _ _ _ (by
    rintro ⟨z, hz⟩; exact hinf ⟨z, Φ.injective hz⟩),
    fun τ => mem_of_superset hV (hVfix τ), hΨF, fun τ z hz => ?_, fun τ h => ?_⟩
  · have hstay : (R τ z).re < 2 * m := by
      by_contra hge
      have := hR.injective τ (hfix τ (R τ z) (by linarith [not_lt.1 hge]))
      rw [this] at hge
      exact hge hz
    refine ⟨hstay, injective_equatorChart Real.pi ?_⟩
    rw [← hΨF, equatorChart_modelPlace_eq hΦ hm hfd hfk hz,
      equatorChart_modelPlace_eq hΦ hm hfd hfk hstay]
    exact hΨe τ z
  · have hid : Ψ τ = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext fun p => by
      show Port.extendById e (R τ) p = p
      rw [funext h]
      by_cases hp : ∃ z, e z = p
      · obtain ⟨z, rfl⟩ := hp
        exact Port.extendById_apply hemb.injective _ z
      · exact Function.extend_apply' _ _ _ hp
    refine ⟨fun z => injective_equatorChart Real.pi ?_, hid⟩
    rw [← hΨF, hid]
    rfl

omit hΦ in
/-- **The frames of a motion of the model in the chart**: at the place of a real point upward goes
to the image of downward in the model, stretched. -/
theorem exists_pos_fderiv_modelFamily (hm : 1 ≤ m) (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k) {F R : ℂ → ℂ} {z : ℂ}
    {L : ℂ →L[ℝ] ℂ} (hF : DifferentiableAt ℝ F (modelPlace m f z))
    (hrel : ∀ y : ℂ, y.re < 2 * m →
      (R y).re < 2 * m ∧ F (modelPlace m f y) = modelPlace m f (R y))
    (hz : z.re < 2 * m) (hi : z.im = 0) (hR : HasFDerivAt R L z) :
    ∃ r : ℝ, 0 < r ∧ fderiv ℝ F (modelPlace m f z) Complex.I * -Complex.I =
      r * (modelSlope m f (R z) *
        (modelCoordDeriv f (R z) (L (-Complex.I)) * -Complex.I)) := by
  obtain ⟨r, hr, hsl⟩ := exists_modelSlope_eq hm hfd hfk hz hi
  have h1 := hF.hasFDerivAt.comp z (hasFDerivAt_modelPlace hm hf hfd hfk hz)
  have h2 := (hasFDerivAt_modelPlace hm hf hfd hfk (hrel z hz).1).comp z hR
  have hev : F ∘ modelPlace m f =ᶠ[𝓝 z] modelPlace m f ∘ R :=
    mem_of_superset ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz)
      fun y hy => (hrel y hy).2
  have h := congrArg (fun A : ℂ →L[ℝ] ℂ => A (-Complex.I))
    ((h1.congr_of_eventuallyEq hev.symm).unique h2)
  simp only [ContinuousLinearMap.comp_apply, modelCoordDeriv_neg_I,
    ContinuousLinearMap.mul_apply', hsl] at h
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  rw [show ((r : ℂ) * Complex.I) = r • Complex.I from (Complex.real_smul).symm, map_smul,
    Complex.real_smul] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [← mul_assoc (modelSlope m f (R z)), ← h]
  field_simp

end FarTopology.ConformalBlocks.Skein

end
