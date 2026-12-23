/-
The metric of cone angle π of a tube.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Exists

/-!
# The cone form of a tube has cone angle `π`

In a tube chart `(q, z)` the pullback of the cone term by `z = w²` is `|2 dw + i α w|²`, where
`α` is the connection form of the frame, so it extends smoothly over `w = 0` and with the inner
product gives a metric there.

## Main results

* `Manifold.ConeTube.isConeAnglePiMetric_coneForm`: the cone form has cone angle `π` along the
  set.
-/

open Bundle Metric Filter Set Module
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p : E} {k : ℕ} {ε : ℝ}

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth family of forms on an open set of a Euclidean space is a smooth section there. -/
theorem contMDiffOn_form {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (h : ContDiffOn ℝ ∞ G U) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : E => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : E => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (G x))
      U := by
  intro x₀ hx₀
  rw [contMDiffWithinAt_section]
  have : (fun x => (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : E => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, G x⟩).2) = G := by
    funext x
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this]
  exact (h x₀ hx₀).contMDiffWithinAt

/-- The cone form is symmetric. -/
theorem coneForm_symm (x v w : E) : coneForm S ε x v w = coneForm S ε x w v := by
  simp [coneForm, coneTerm, dotForm_apply, real_inner_comm]

/-- The cone form is positive. -/
theorem coneForm_pos (x : E) {v : E} (hv : v ≠ 0) : 0 < coneForm S ε x v v := by
  have h : 0 ≤ tubeWeight ε (infDist x S) / infDist x S *
      ⟪normalProj S (nearest S x) v, normalProj S (nearest S x) v⟫_ℝ :=
    mul_nonneg (div_nonneg (Real.smoothTransition.nonneg _) infDist_nonneg)
      real_inner_self_nonneg
  have hp : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
  simp only [coneForm, coneTerm, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, dotForm_apply]
  linarith

/-- The normal projection at the points of a chart, in the frame. -/
theorem TubeChart.normalProj_eq (c : TubeChart k S p) {q : EuclideanSpace ℝ (Fin k)}
    (hq : q ∈ ball 0 c.radius) :
    normalProj S (c.base q) = (innerSL ℝ (c.frame q 1)).smulRight (c.frame q 1) +
      (innerSL ℝ (c.frame q Complex.I)).smulRight (c.frame q Complex.I) := by
  have hq0 : ((q, 0) : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 c.radius := by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hq
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (c.bijective _ hq0).2 v
  rw [show (fun u : EuclideanSpace ℝ (Fin k) × ℂ => c.base u.1 + c.frame u.1 u.2) = c.map from rfl,
    c.fderiv_map hq0, map_zero, zero_add, c.normalProj_map hq]
  conv_lhs => rw [← Complex.re_add_im b, show (b.re : ℂ) = b.re • (1 : ℂ) by simp,
    show (b.im : ℂ) * Complex.I = b.im • Complex.I by simp, map_add, map_smul, map_smul]
  simp [inner_add_right, c.inner_frame q hq, c.inner_frame_base q hq, Complex.inner]

/-- Off the set the cone form is smooth. -/
theorem contDiffOn_coneForm (hk : finrank ℝ E = k + 2) (hS : IsRegularZeroSet S)
    (hc : IsClosed S) (h : HasTube S ε) : ContDiffOn ℝ ∞ (coneForm S ε) Sᶜ := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hzero : (∀ᶠ u in 𝓝 x, coneTerm S ε u = 0) → ContDiffAt ℝ ∞ (coneForm S ε) x := fun hz =>
    (contDiffAt_const (c := dotForm E)).congr_of_eventuallyEq
      (hz.mono fun u hu => by rw [coneForm, hu]; ext v w; simp)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact hzero (.of_forall fun u => by ext v w; simp [coneTerm])
  by_cases hxε : infDist x S < ε
  swap
  · refine hzero ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_infDist_pt S).continuousAt
      (show 3 * ε / 4 < infDist x S by linarith [h.1, not_lt.1 hxε])] with u hu
    exact coneTerm_eq_zero h.1 hu.le
  have hN := (h.2 x hxε).2
  set y := nearest S x
  obtain ⟨c⟩ := nonempty_tubeChart hS hk (nearest_spec hc hne x).1
  have h0 : (0 : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 c.radius := mem_ball_self c.radius_pos
  have hy : c.map 0 = y := by simp [TubeChart.map, c.base_zero, y]
  obtain ⟨G, hG0, hG, hev⟩ := c.exists_inverse h0
  rw [hy] at hG0 hG hev
  let M₁ : E → E := fun u => c.frame (G (nearest S u)).1 1
  let M₂ : E → E := fun u => c.frame (G (nearest S u)).1 Complex.I
  have hev' : ∀ᶠ u in 𝓝 x, normalProj S (nearest S u) =
      (innerSL ℝ (M₁ u)).smulRight (M₁ u) + (innerSL ℝ (M₂ u)).smulRight (M₂ u) := by
    filter_upwards [hN.continuousAt.eventually hev] with u hu
    have hz := (c.map_mem_iff hc hu.1).1 (by rw [hu.2]; exact (nearest_spec hc hne u).1)
    rw [show nearest S u = c.base (G (nearest S u)).1 by
      conv_lhs => rw [← hu.2]
      simp [TubeChart.map, hz]]
    rw [c.normalProj_eq (c.fst_mem hu.1)]
  have hM : ∀ z, ContDiffAt ℝ ∞ (fun u => c.frame (G (nearest S u)).1 z) x := fun z =>
    (((c.contDiffOn_frame.contDiffAt (isOpen_ball.mem_nhds (by
      show (G y).1 ∈ ball 0 c.radius
      rw [hG0]; exact mem_ball_self c.radius_pos))).comp x ((hG.comp x hN).fst))).clm_apply
        contDiffAt_const
  have hP : ContDiffAt ℝ ∞ (fun u => normalProj S (nearest S u)) x :=
    ((((innerSL ℝ).contDiff.contDiffAt.comp x (hM 1)).smulRight (hM 1)).add
      (((innerSL ℝ).contDiff.contDiffAt.comp x (hM Complex.I)).smulRight (hM Complex.I))
      ).congr_of_eventuallyEq hev'
  have hd : ContDiffAt ℝ ∞ (fun u => infDist u S) x := by
    refine ((contDiffAt_id.sub hN).norm ℝ ?_).congr_of_eventuallyEq (.of_forall fun u => ?_)
    · exact sub_ne_zero.2 fun (he : x = nearest S x) => hx (he.symm ▸ (nearest_spec hc hne x).1)
    · exact ((nearest_spec hc hne u).2.symm.trans (dist_eq_norm _ _))
  have : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  refine contDiffAt_const.add (ContDiffAt.smul
    (((contDiff_tubeWeight ε).contDiffAt.comp x hd).div hd
      ((hc.notMem_iff_infDist_pos hne).1 hx).ne') ?_)
  refine ((((ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp x hP)).clm_comp
    ((contDiffAt_const (c := dotForm E)).clm_comp hP)).congr_of_eventuallyEq
    (.of_forall fun u => by ext v w; simp)

/-- The connection form of the frame of a chart. -/
def TubeChart.connection (c : TubeChart k S p) (q v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪c.frame q Complex.I, fderiv ℝ c.frame q v 1⟫_ℝ

omit [FiniteDimensional ℝ E] in
/-- The frame turns with the connection form. -/
theorem TubeChart.inner_fderiv_frame (c : TubeChart k S p) {q : EuclideanSpace ℝ (Fin k)}
    (hq : q ∈ ball 0 c.radius) (v : EuclideanSpace ℝ (Fin k)) (z z' : ℂ) :
    ⟪c.frame q z', fderiv ℝ c.frame q v z⟫_ℝ = ⟪z', Complex.I * c.connection q v * z⟫_ℝ := by
  have hd := ((c.contDiffOn_frame.contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hskew : ∀ a b, ⟪c.frame q a, fderiv ℝ c.frame q v b⟫_ℝ +
      ⟪fderiv ℝ c.frame q v a, c.frame q b⟫_ℝ = 0 := fun a b => by
    have h1 := (hd.clm_apply (hasFDerivAt_const a q)).inner ℝ
      (hd.clm_apply (hasFDerivAt_const b q))
    have h2 := ((hasFDerivAt_const ⟪a, b⟫_ℝ q).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_ball.mem_nhds hq) fun u hu => c.inner_frame u hu a b)).unique h1
    have h3 := congrArg (fun L : _ →L[ℝ] ℝ => L v) h2
    simpa using h3.symm
  have e11 := hskew 1 1
  have e22 := hskew Complex.I Complex.I
  have e12 := hskew 1 Complex.I
  rw [real_inner_comm (c.frame q 1)] at e11
  rw [real_inner_comm (c.frame q Complex.I)] at e22
  rw [real_inner_comm (c.frame q Complex.I)] at e12
  have d1 : ⟪c.frame q 1, fderiv ℝ c.frame q v 1⟫_ℝ = 0 := by linarith
  have d2 : ⟪c.frame q Complex.I, fderiv ℝ c.frame q v Complex.I⟫_ℝ = 0 := by linarith
  have d12 : ⟪c.frame q 1, fderiv ℝ c.frame q v Complex.I⟫_ℝ = -c.connection q v := by
    unfold connection; linarith
  rw [← Complex.re_add_im z, ← Complex.re_add_im z']
  simp only [show ∀ r : ℝ, (r : ℂ) = r • (1 : ℂ) from fun r => by simp,
    show ∀ r : ℝ, r • (1 : ℂ) * Complex.I = r • Complex.I from fun r => by simp, map_add,
    map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, d1, d2, d12,
    show ⟪c.frame q Complex.I, fderiv ℝ c.frame q v 1⟫_ℝ = c.connection q v from rfl]
  simp [Complex.inner]
  ring

/-- The second coordinate of the pullback by the square, read in the frame. -/
def TubeChart.liftSnd (c : TubeChart k S p) (q : EuclideanSpace ℝ (Fin k) × ℂ) :
    (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] ℂ :=
  (2 : ℝ) • ContinuousLinearMap.snd ℝ _ ℂ +
    ((innerSL ℝ (c.frame q.1 Complex.I)).comp
      (((fderiv ℝ c.frame q.1).flip 1).comp (ContinuousLinearMap.fst ℝ _ ℂ))).smulRight
        (Complex.I * q.2)

omit [FiniteDimensional ℝ E] in
/-- The lift of the second coordinate on a vector. -/
theorem TubeChart.liftSnd_apply (c : TubeChart k S p) (q v : EuclideanSpace ℝ (Fin k) × ℂ) :
    c.liftSnd q v = 2 * v.2 + Complex.I * c.connection q.1 v.1 * q.2 := by
  simp [liftSnd, connection]
  ring

/-- The derivative of the chart after the square. -/
theorem TubeChart.fderiv_branched (c : TubeChart k S p) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : branchedSquare k q ∈ ball 0 c.radius) (v : EuclideanSpace ℝ (Fin k) × ℂ) :
    fderiv ℝ (c.map ∘ branchedSquare k) q v = fderiv ℝ c.base q.1 v.1 +
      (fderiv ℝ c.frame q.1 v.1 (q.2 ^ 2) + c.frame q.1 (2 * q.2 * v.2)) := by
  have hb : HasFDerivAt (branchedSquare k)
      ((ContinuousLinearMap.fst ℝ _ ℂ).prod (((2 : ℕ) • q.2 ^ 1) • ContinuousLinearMap.snd ℝ _ ℂ))
      q := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.pow 2)
  rw [((c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt.comp q hb |>.fderiv, ContinuousLinearMap.comp_apply, c.fderiv_map hq]
  simp [branchedSquare]

/-- The normal projection of the derivative after the square. -/
theorem TubeChart.normalProj_fderiv_branched (c : TubeChart k S p)
    {q : EuclideanSpace ℝ (Fin k) × ℂ} (hq : branchedSquare k q ∈ ball 0 c.radius)
    (v : EuclideanSpace ℝ (Fin k) × ℂ) :
    normalProj S (c.base q.1) (fderiv ℝ (c.map ∘ branchedSquare k) q v) =
      c.frame q.1 (q.2 * c.liftSnd q v) := by
  have h1 : q.1 ∈ ball 0 c.radius := c.fst_mem (q := branchedSquare k q) hq
  have hPd : normalProj S (c.base q.1) (fderiv ℝ c.frame q.1 v.1 (q.2 ^ 2)) =
      c.frame q.1 (Complex.I * c.connection q.1 v.1 * q.2 ^ 2) := by
    rw [c.normalProj_eq h1]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      c.inner_fderiv_frame h1]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp [Complex.inner]
  rw [c.fderiv_branched hq, map_add, map_add, hPd]
  have hA := c.normalProj_map h1 v.1 0
  have hM := c.normalProj_map h1 0 (2 * q.2 * v.2)
  simp only [map_zero, add_zero, zero_add] at hA hM
  rw [hA, hM, zero_add, ← map_add, c.liftSnd_apply]
  congr 1
  ring

/-- The square is smooth. -/
theorem contDiff_branchedSquare : ContDiff ℝ ∞ (branchedSquare k) :=
  contDiff_fst.prodMk (contDiff_snd.pow 2)

/-- The extension of the pullback of the cone form by a chart after the square. -/
def TubeChart.branchedForm (c : TubeChart k S p) (q : EuclideanSpace ℝ (Fin k) × ℂ) :
    (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] ℝ :=
  (dotForm E).bilinearComp (fderiv ℝ (c.map ∘ branchedSquare k) q)
      (fderiv ℝ (c.map ∘ branchedSquare k) q) +
    (dotForm ℂ).bilinearComp (c.liftSnd q) (c.liftSnd q)

/-- The extended pullback is smooth. -/
theorem TubeChart.contDiffOn_branchedForm (c : TubeChart k S p) :
    ContDiffOn ℝ ∞ c.branchedForm (branchedSquare k ⁻¹' ball 0 c.radius) := by
  have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (c.map ∘ branchedSquare k) q)
      (branchedSquare k ⁻¹' ball 0 c.radius) :=
    (c.contDiffOn_map.comp contDiff_branchedSquare.contDiffOn
      (mapsTo_preimage _ _)).fderiv_of_isOpen
      (isOpen_ball.preimage contDiff_branchedSquare.continuous) (by simp)
  have h1 : ContDiffOn ℝ ∞ c.liftSnd (branchedSquare k ⁻¹' ball 0 c.radius) := by
    refine contDiffOn_clm_apply.2 fun v => ContDiffOn.congr ?_ fun q _ => c.liftSnd_apply q v
    have hf : MapsTo Prod.fst (branchedSquare k ⁻¹' ball 0 c.radius) (ball 0 c.radius) :=
      fun q hq => c.fst_mem (q := branchedSquare k q) hq
    have hconn : ContDiffOn ℝ ∞ (fun q => c.connection q.1 v.1)
        (branchedSquare k ⁻¹' ball 0 c.radius) :=
      ((c.contDiffOn_frame.clm_apply contDiffOn_const).comp contDiff_fst.contDiffOn hf).inner ℝ
        ((((c.contDiffOn_frame.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
          contDiffOn_const).clm_apply contDiffOn_const).comp contDiff_fst.contDiffOn hf)
    exact contDiffOn_const.add ((contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hconn)).mul contDiff_snd.contDiffOn)
  exact (contDiffOn_innerPullback hD).add (contDiffOn_innerPullback h1)

omit [FiniteDimensional ℝ E] in
/-- The extended pullback is symmetric. -/
theorem TubeChart.branchedForm_symm (c : TubeChart k S p)
    (q v w : EuclideanSpace ℝ (Fin k) × ℂ) : c.branchedForm q v w = c.branchedForm q w v := by
  simp [branchedForm, dotForm_apply, real_inner_comm]

/-- The extended pullback is positive, on the branch locus too. -/
theorem TubeChart.branchedForm_pos (c : TubeChart k S p) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : branchedSquare k q ∈ ball 0 c.radius) {v : EuclideanSpace ℝ (Fin k) × ℂ} (hv : v ≠ 0) :
    0 < c.branchedForm q v v := by
  have hnn := real_inner_self_nonneg (x := c.liftSnd q v)
  simp only [branchedForm, add_apply, ContinuousLinearMap.bilinearComp_apply, dotForm_apply]
  by_cases hD : fderiv ℝ (c.map ∘ branchedSquare k) q v = 0
  swap
  · have := real_inner_self_pos.2 hD
    linarith
  rw [hD, inner_zero_left, zero_add]
  refine real_inner_self_pos.2 fun hl => hv ?_
  rw [c.liftSnd_apply] at hl
  have hd : fderiv ℝ c.map (branchedSquare k q) (v.1, 2 * q.2 * v.2) = 0 := by
    rw [c.fderiv_map hq]
    exact (c.fderiv_branched hq v).symm.trans hD
  have hz := (c.bijective _ hq).1 (hd.trans (map_zero _).symm)
  have hv1 : v.1 = 0 := congrArg Prod.fst hz
  have hconn : c.connection q.1 v.1 = 0 := by simp [TubeChart.connection, hv1]
  rw [hconn] at hl
  simp at hl
  exact Prod.ext hv1 hl

/-- Off the branch locus the extended pullback is the pullback, as far as the weight is `1`. -/
theorem TubeChart.branchedForm_eq_pullback (c : TubeChart k S p) (hc : IsClosed S) (hε : 0 < ε)
    {q : EuclideanSpace ℝ (Fin k) × ℂ} (hq : branchedSquare k q ∈ ball 0 c.radius)
    (hle : ‖q.2‖ ^ 2 ≤ ε / 2) (hq0 : q.2 ≠ 0) (v w : EuclideanSpace ℝ (Fin k) × ℂ) :
    c.branchedForm q v w = coneForm S ε (c.map (branchedSquare k q))
      (fderiv ℝ (c.map ∘ branchedSquare k) q v) (fderiv ℝ (c.map ∘ branchedSquare k) q w) := by
  obtain ⟨hd, hn⟩ := c.nearest_map hc hq
  have hd' : infDist (c.map (branchedSquare k q)) S = ‖q.2‖ ^ 2 := by
    rw [hd]
    simp [branchedSquare]
  simp only [branchedForm, coneForm, coneTerm, add_apply,
    ContinuousLinearMap.bilinearComp_apply, dotForm_apply, hd', hn,
    tubeWeight_eq_one hε hle]
  set D := fderiv ℝ (c.map ∘ branchedSquare k) q with hD
  show _ = ⟪D v, D w⟫_ℝ + 1 / ‖q.2‖ ^ 2 * ⟪normalProj S (c.base q.1) (D v),
    normalProj S (c.base q.1) (D w)⟫_ℝ
  congr 1
  rw [hD, c.normalProj_fderiv_branched hq, c.normalProj_fderiv_branched hq,
    c.inner_frame q.1 (c.fst_mem (q := branchedSquare k q) hq)]
  have h0 : ‖q.2‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hq0)
  have hmul : ∀ a b : ℂ, ⟪q.2 * a, q.2 * b⟫_ℝ = ‖q.2‖ ^ 2 * ⟪a, b⟫_ℝ := fun a b => by
    rw [Complex.inner, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hmul, ← mul_assoc, one_div, inv_mul_cancel₀ h0, one_mul]

/-- The cone form of a tube is a metric with cone angle `π` along the set. -/
theorem isConeAnglePiMetric_coneForm (hk : finrank ℝ E = k + 2) (hS : IsRegularZeroSet S)
    (hc : IsClosed S) (h : HasTube S ε) :
    IsConeAnglePiMetric k 𝓘(ℝ, E) S (coneForm S ε) := by
  refine ⟨?_, fun x _ => coneForm_symm x, fun x _ v hv => coneForm_pos x hv, fun p hp => ?_⟩
  · rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    exact contMDiffOn_form (contDiffOn_coneForm hk hS hc h)
  obtain ⟨c⟩ := nonempty_tubeChart hS hk hp.2
  set V : Set (EuclideanSpace ℝ (Fin k) × ℂ) := ball 0 (min c.radius (ε / 2))
  have hVb : V ⊆ ball 0 c.radius := ball_subset_ball (min_le_left _ _)
  refine ⟨V, c.map, c.branchedForm, isOpen_ball, mem_ball_self (lt_min c.radius_pos (half_pos h.1)),
    by simp [TubeChart.map, c.base_zero], by
      rw [ModelWithCorners.interior_eq_univ]; exact mapsTo_univ _ _,
    c.isOpen_image isOpen_ball hVb, c.injOn.mono hVb, (c.contDiffOn_map.mono hVb).contMDiffOn,
    fun q hq => by rw [mfderiv_eq_fderiv]; exact c.bijective q (hVb hq),
    fun q hq => c.map_mem_iff hc (hVb hq), c.contDiffOn_branchedForm.mono (preimage_mono hVb),
    fun q hq => ⟨c.branchedForm_symm q, fun v hv => c.branchedForm_pos (hVb hq) hv⟩,
    fun q hq hq0 v w => ?_⟩
  rw [mfderiv_eq_fderiv]
  have hq' : branchedSquare k q ∈ V := hq
  refine c.branchedForm_eq_pullback hc h.1 (hVb hq') ?_ hq0 v w
  have hlt := ((norm_snd_le _).trans (mem_ball_zero_iff.1 hq').le).trans (min_le_right _ _)
  simpa [branchedSquare] using hlt

end Manifold.ConeTube
