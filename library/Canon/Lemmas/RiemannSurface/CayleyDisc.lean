/-
The closed unit disc as a compact Riemann surface with boundary, by two Cayley transforms.
-/
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The closed unit disc

For `a = 1` and `a = -1` the Cayley transform `z ↦ i (a + z) / (a - z)` takes the closed unit
disc without `a` onto the closed upper half-plane.  These two charts make the disc a compact
connected Riemann surface with boundary the unit circle.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Models.CayleyDisc

open EuclideanHalfSpace BorderedRiemannSurface

/-- The closed unit disc. -/
def Surface : Type := Metric.closedBall (0 : ℂ) 1

instance : TopologicalSpace Surface :=
  inferInstanceAs (TopologicalSpace (Metric.closedBall (0 : ℂ) 1))

instance : T2Space Surface := inferInstanceAs (T2Space (Metric.closedBall (0 : ℂ) 1))

instance : CompactSpace Surface :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)

instance : ConnectedSpace Surface :=
  isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

/-- The point of the plane. -/
def val (z : Surface) : ℂ := Subtype.val (p := (· ∈ Metric.closedBall (0 : ℂ) 1)) z

theorem continuous_val : Continuous val := continuous_subtype_val

theorem val_injective : Function.Injective val := Subtype.val_injective

theorem norm_val_le (z : Surface) : ‖val z‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (Subtype.property (p := (· ∈ Metric.closedBall (0 : ℂ) 1)) z)

/-- The two centres of the Cayley transforms. -/
def centre (b : Bool) : ℂ := if b then 1 else -1

theorem centre_ne_zero (b : Bool) : centre b ≠ 0 := by cases b <;> simp [centre]

theorem norm_centre (b : Bool) : ‖centre b‖ = 1 := by cases b <;> simp [centre]

/-- The centre of a transform as a point of the disc. -/
def pole (b : Bool) : Surface := ⟨centre b, mem_closedBall_zero_iff.2 (norm_centre b).le⟩

theorem val_pole (b : Bool) : val (pole b) = centre b := rfl

/-- The Cayley transform. -/
def cayley (b : Bool) (z : ℂ) : ℂ := Complex.I * (centre b + z) / (centre b - z)

/-- The inverse of the Cayley transform. -/
def invCayley (b : Bool) (w : ℂ) : ℂ := centre b * (w - Complex.I) / (w + Complex.I)

theorem add_I_ne_zero {w : ℂ} (hw : 0 ≤ w.im) : w + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem invCayley_cayley {b : Bool} {z : ℂ} (hz : z ≠ centre b) :
    invCayley b (cayley b z) = z := by
  have h0 : centre b - z ≠ 0 := sub_ne_zero.2 fun h => hz h.symm
  have h1 : cayley b z + Complex.I = Complex.I * (2 * centre b) / (centre b - z) := by
    rw [cayley, eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]; ring
  have h2 : cayley b z - Complex.I = Complex.I * (2 * z) / (centre b - z) := by
    rw [cayley, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]; ring
  rw [invCayley, h1, h2]
  have := centre_ne_zero b
  field_simp

theorem cayley_invCayley {b : Bool} {w : ℂ} (hw : w + Complex.I ≠ 0) :
    invCayley b w ≠ centre b ∧ cayley b (invCayley b w) = w := by
  have hc := centre_ne_zero b
  have h1 : centre b - invCayley b w = centre b * (2 * Complex.I) / (w + Complex.I) := by
    rw [invCayley, eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw]; ring
  have h2 : centre b + invCayley b w = centre b * (2 * w) / (w + Complex.I) := by
    rw [invCayley, eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw]; ring
  have h3 : centre b - invCayley b w ≠ 0 := by
    rw [h1]
    simp [hc, hw, Complex.I_ne_zero]
  refine ⟨fun h => h3 (by rw [h, sub_self]), ?_⟩
  rw [cayley, h1, h2]
  field_simp

theorem im_cayley (b : Bool) (z : ℂ) :
    (cayley b z).im = (1 - ‖z‖ ^ 2) / ‖centre b - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, cayley, Complex.div_im, ← sub_div]
  cases b <;> simp [centre, Complex.normSq_apply] <;> ring

theorem norm_invCayley (b : Bool) (w : ℂ) :
    ‖invCayley b w‖ = ‖w - Complex.I‖ / ‖w + Complex.I‖ := by
  rw [invCayley, norm_div, norm_mul, norm_centre, one_mul]

theorem norm_invCayley_le (b : Bool) {w : ℂ} (hw : 0 ≤ w.im) : ‖invCayley b w‖ ≤ 1 := by
  rw [norm_invCayley, div_le_one (norm_pos_iff.2 (add_I_ne_zero hw))]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith

theorem im_cayley_nonneg (b : Bool) (z : Surface) : 0 ≤ (cayley b (val z)).im := by
  rw [im_cayley]
  have := norm_val_le z
  exact div_nonneg (by nlinarith [norm_nonneg (val z)]) (sq_nonneg _)

theorem continuous_toComplex : Continuous toComplex := by
  have : toComplex = fun v : EuclideanHalfSpace 2 =>
      ((v.val 1 : ℝ) : ℂ) + ((v.val 0 : ℝ) : ℂ) * Complex.I :=
    funext fun v => Complex.ext (by simp [toComplex]) (by simp [toComplex])
  rw [this]
  fun_prop

/-- The chart of the disc without the centre `b`. -/
def chart (b : Bool) : OpenPartialHomeomorph Surface (EuclideanHalfSpace 2) where
  toFun z := ofComplex (cayley b (val z))
  invFun v := ⟨invCayley b (toComplex v),
    mem_closedBall_zero_iff.2 (norm_invCayley_le b v.2)⟩
  source := {z | val z ≠ centre b}
  target := univ
  map_source' _ _ := trivial
  map_target' v _ := (cayley_invCayley (add_I_ne_zero v.2)).1
  left_inv' z hz := val_injective <| by
    show invCayley b (toComplex (ofComplex (cayley b (val z)))) = val z
    rw [toComplex_ofComplex (im_cayley_nonneg b z), invCayley_cayley hz]
  right_inv' v _ := by
    show ofComplex (cayley b (invCayley b (toComplex v))) = v
    rw [(cayley_invCayley (add_I_ne_zero v.2)).2, ofComplex_toComplex]
  open_source := isOpen_ne.preimage continuous_val
  open_target := isOpen_univ
  continuousOn_toFun := fun z hz => by
    have h0 : centre b - val z ≠ 0 := sub_ne_zero.2 fun h => hz h.symm
    exact (continuous_ofComplex.continuousAt.comp (ContinuousAt.div
      (continuous_const.mul (continuous_const.add continuous_val)).continuousAt
      (continuous_const.sub continuous_val).continuousAt h0)).continuousWithinAt
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact Continuous.div (continuous_const.mul (continuous_toComplex.sub continuous_const))
      (continuous_toComplex.add continuous_const) fun v => add_I_ne_zero v.2

theorem chart_source (b : Bool) : (chart b).source = {z | val z ≠ centre b} := rfl

theorem chart_target (b : Bool) : (chart b).target = univ := rfl

theorem toComplex_chart (b : Bool) (z : Surface) :
    toComplex (chart b z) = cayley b (val z) :=
  toComplex_ofComplex (im_cayley_nonneg b z)

theorem val_chart_symm (b : Bool) (v : EuclideanHalfSpace 2) :
    val ((chart b).symm v) = invCayley b (toComplex v) := rfl

open Classical in
instance : ChartedSpace (EuclideanHalfSpace 2) Surface where
  atlas := range chart
  chartAt z := chart (decide (val z ≠ 1))
  mem_chart_source z := by
    by_cases h : val z = 1 <;> simp [h, chart_source, centre]
    norm_num
  chart_mem_atlas z := ⟨_, rfl⟩

/-- The domain of a change of chart in the plane. -/
def transDomain (b c : Bool) : Set ℂ := {w | w + Complex.I ≠ 0 ∧ invCayley b w ≠ centre c}

theorem isOpen_transDomain (b c : Bool) : IsOpen (transDomain b c) := by
  have h : IsOpen {w : ℂ | w + Complex.I ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  refine ContinuousOn.isOpen_inter_preimage (t := {z | z ≠ centre c}) ?_ h isOpen_ne
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hw

theorem differentiableOn_trans (b c : Bool) :
    DifferentiableOn ℂ (fun w => cayley c (invCayley b w)) (transDomain b c) := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  have h3 : centre c - centre b * (w - Complex.I) / (w + Complex.I) ≠ 0 :=
    sub_ne_zero.2 fun h => h2 h.symm
  have h : DifferentiableAt ℂ (invCayley b) w :=
    ((differentiableAt_id.sub_const Complex.I).const_mul (centre b)).div
      (differentiableAt_id.add_const Complex.I) h1
  exact ((h.const_add (centre c)).const_mul Complex.I).div (h.const_sub (centre c)) h3
    |>.differentiableWithinAt

theorem trans_spec {b c : Bool} {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((chart b).symm ≫ₕ chart c).source) :
    toComplex v ∈ transDomain b c ∧
      toComplex (chart c ((chart b).symm v)) = cayley c (invCayley b (toComplex v)) :=
  ⟨⟨add_I_ne_zero v.2, hv.2⟩, toComplex_chart c _⟩

/-- The complex coordinate of the model plane, as a linear map. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight Complex.I

theorem planeCoord_apply (w : EuclideanSpace ℝ (Fin 2)) : planeCoord w = ⟨w 1, w 0⟩ := by
  apply Complex.ext <;> simp [planeCoord]

instance : IsManifold (𝓡∂ 2) ∞ Surface := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
  let g := fun w : EuclideanSpace ℝ (Fin 2) =>
    (WithLp.toLp 2 ![(cayley c (invCayley b (planeCoord w))).im,
      (cayley c (invCayley b (planeCoord w))).re] : EuclideanSpace ℝ (Fin 2))
  have hg : ContDiffOn ℝ ∞ g (planeCoord ⁻¹' transDomain b c) := by
    have h : ContDiffOn ℝ ∞ (fun w => cayley c (invCayley b (planeCoord w)))
        (planeCoord ⁻¹' transDomain b c) :=
      ((((differentiableOn_trans b c).contDiffOn (isOpen_transDomain b c))).restrict_scalars ℝ).comp
        planeCoord.contDiff.contDiffOn fun _ h => h
    exact (contDiffOn_piLp 2).2 <| Fin.forall_fin_two.2
      ⟨by simpa [g, Function.comp_def] using! (Complex.imCLM.contDiff.comp_contDiffOn h),
        by simpa [g, Function.comp_def] using! (Complex.reCLM.contDiff.comp_contDiffOn h)⟩
  have key : ∀ u ∈ (𝓡∂ 2).symm ⁻¹' ((chart b).symm ≫ₕ chart c).source ∩ range (𝓡∂ 2),
      planeCoord u ∈ transDomain b c ∧
        ((𝓡∂ 2) ∘ ((chart b).symm ≫ₕ chart c) ∘ (𝓡∂ 2).symm) u = g u := by
    rintro u ⟨hu, hur⟩
    obtain ⟨h1, h2⟩ := trans_spec hu
    have hv : toComplex ((𝓡∂ 2).symm u) = planeCoord u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [planeCoord_apply, toComplex, h]
    rw [hv] at h1 h2
    refine ⟨h1, ?_⟩
    show (chart c ((chart b).symm ((𝓡∂ 2).symm u))).val = _
    exact PiLp.ext <| Fin.forall_fin_two.2
      ⟨by simpa [g, toComplex] using congrArg Complex.im h2,
        by simpa [g, toComplex] using congrArg Complex.re h2⟩
  intro w hw
  exact (hg w (key w hw).1).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (((isOpen_transDomain b c).preimage planeCoord.continuous).mem_nhds (key w hw).1))
    |>.congr (fun u hu => (key u hu).2) (key w hw).2

instance : BorderedRiemannSurface Surface where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs =>
      ⟨fun w => cayley c (invCayley b w), ?_, ?_⟩
    · have h := (trans_spec hs).1
      rw [toComplex_ofComplex hz.le] at h
      exact (differentiableOn_trans b c).differentiableAt ((isOpen_transDomain b c).mem_nhds h)
    · filter_upwards [continuous_ofComplex.continuousAt.eventually
        (((chart b).symm ≫ₕ chart c).open_source.mem_nhds hs),
        Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu hu0
      show toComplex (chart c ((chart b).symm (ofComplex u))) = _
      rw [(trans_spec hu).2, toComplex_ofComplex hu0.le]

/-- The boundary of the disc is the unit circle. -/
theorem mem_boundary_iff (z : Surface) : z ∈ (𝓡∂ 2).boundary Surface ↔ ‖val z‖ = 1 := by
  classical
  have hs : val z ≠ centre (decide (val z ≠ 1)) := mem_chart_source (EuclideanHalfSpace 2) z
  show (𝓡∂ 2).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  have e : (extChartAt (𝓡∂ 2) z z) 0 = (cayley (decide (val z ≠ 1)) (val z)).im := by
    show (chart _ z).val 0 = _
    exact congrArg Complex.im (toComplex_chart _ z)
  rw [mem_ofPred_eq, e, eq_comm, im_cayley, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hs.symm)))]
  constructor
  · intro h
    nlinarith [norm_nonneg (val z), norm_val_le z]
  · intro h
    rw [h, one_pow, sub_self]

end Canon.Models.CayleyDisc
