/-
The first stage of the resolution: the central sphere alone.
-/
import Canon.Lemmas.Manifold3.EightResolution.Stage
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# The first stage of the resolution

The first stage is the total space of `O(-2)` over the Riemann sphere with its three marked
fibres over `t = 0`, `t = 1` and `t = ∞`.  In the coordinates (fibre `s`, base `t`) the map to
`ℂ³` is `x = s¹⁵ t⁸ (t - 1)¹⁰`, `y = s¹⁰ t⁵ (t - 1)⁷`, `z = s⁶ t³ (t - 1)⁴`, and the flow
multiplies `s`.

## Main definition

* `Manifold3.EightResolution.baseStage`: the first stage.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The affine map `(a, b) ↦ (b, a + c)` of the plane. -/
def swapShift (c : ℂ) : Plane ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Plane where
  toFun x := Plane.mk ((Plane.coe x).2, (Plane.coe x).1 + c)
  invFun x := Plane.mk ((Plane.coe x).2 - c, (Plane.coe x).1)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun x := Plane.contMDiffAt_of_contDiffAt
    (f := fun p => (p.2, p.1 + c)) (contDiffAt_snd.prodMk (contDiffAt_fst.add contDiffAt_const))
  contMDiff_invFun x := Plane.contMDiffAt_of_contDiffAt
    (f := fun p => (p.2 - c, p.1)) ((contDiffAt_snd.sub contDiffAt_const).prodMk contDiffAt_fst)

/-- The affine map preserves the complex orientation. -/
theorem preserves_swapShift (c : ℂ) :
    Plane.orientation.Preserves Plane.orientation (swapShift c) := fun x => by
  have h : HasFDerivAt (fun p : ℂ × ℂ => (p.2, p.1 + c))
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) (Plane.coe x) :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_fst.add_const c)
  refine Plane.preservesAt_of_det_pos (f := fun p => (p.2, p.1 + c))
    (contDiffAt_snd.prodMk (contDiffAt_fst.add contDiffAt_const)) ?_
  rw [(h.restrictScalars ℝ).fderiv]
  refine det_restrictScalars_pos _ ?_
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

namespace Ruled

/-- The total space is connected. -/
instance : PreconnectedSpace Ruled :=
  ruledGluing.preconnectedSpace (x := Plane.mk (1, 0)) (by simp [mem_ruledGluing_U])

/-- The flow multiplying the fibre coordinate. -/
def fibreFlow (u : ℝ) : Ruled → Ruled :=
  ruledGluing.desc (fun x => inl (scale 0 1 u (Plane.coe x)))
    (fun x => inr (scale 1 0 u (Plane.coe x)))

/-- The two descriptions of the flow agree. -/
theorem fibreFlow_compat (u : ℝ) (x : Plane) (hx : x ∈ ruledGluing.U) :
    inl (scale 0 1 u (Plane.coe x)) = inr (scale 1 0 u (Plane.coe (ruledGluing.σ x))) := by
  rw [mem_ruledGluing_U] at hx
  refine inl_eq_inr_iff.2 ⟨by simpa [scale] using hx, ?_⟩
  simp [blowup, scale, ruledGluing]
  ring

/-- The flow on the plane at infinity. -/
@[simp]
theorem fibreFlow_inl (u : ℝ) (p : ℂ × ℂ) : fibreFlow u (inl p) = inl (scale 0 1 u p) := rfl

/-- The flow on the plane at zero. -/
@[simp]
theorem fibreFlow_inr (u : ℝ) (p : ℂ × ℂ) : fibreFlow u (inr p) = inr (scale 1 0 u p) :=
  ruledGluing.desc_inr (fibreFlow_compat u) _

/-- The flow is smooth. -/
theorem contMDiff_fibreFlow : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
    (fun p : ℝ × Ruled => fibreFlow p.1 p.2) := by
  have hs : ∀ k l : ℤ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
      fun q : ℝ × Plane => Plane.mk (scale k l q.1 (Plane.coe q.2)) := by
    intro k l
    have h : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => scale k l q.1 q.2 := by
      have he : ∀ r : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => ((Real.exp (r * q.1) : ℝ) : ℂ) :=
        fun r => Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).exp
      exact ((he k).mul contDiff_snd.fst).prodMk ((he l).mul contDiff_snd.snd)
    exact Plane.contMDiff_mk.comp
      (h.contMDiff.comp (contMDiff_fst.prodMk_space (Plane.contMDiff_coe.comp contMDiff_snd)))
  refine Manifold.OpenGluing.contMDiff_uncurry isSmooth_ruledGluing ?_ ?_
  · exact (Manifold.OpenGluing.contMDiff_inl isSmooth_ruledGluing).comp (hs 0 1)
  · refine ((Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing).comp (hs 1 0)).congr ?_
    intro q
    exact ruledGluing.desc_inr (fibreFlow_compat q.1) q.2

/-- The map to `ℂ³`. -/
def coordinate (j : Fin 3) : Ruled → ℂ :=
  ruledGluing.desc
    (fun x => (Plane.coe x).1 ^ order 2 j * (Plane.coe x).2 ^ weight j * unit 2 j (Plane.coe x).1)
    (fun x => (Plane.coe x).1 ^ weight j * (Plane.coe x).2 ^ order 0 j *
      ((Plane.coe x).2 - 1) ^ order 1 j)

/-- The two descriptions of the map to `ℂ³` agree. -/
theorem coordinate_compat (j : Fin 3) (x : Plane) (hx : x ∈ ruledGluing.U) :
    (Plane.coe x).1 ^ order 2 j * (Plane.coe x).2 ^ weight j * unit 2 j (Plane.coe x).1 =
      (Plane.coe (ruledGluing.σ x)).1 ^ weight j *
        (Plane.coe (ruledGluing.σ x)).2 ^ order 0 j *
          ((Plane.coe (ruledGluing.σ x)).2 - 1) ^ order 1 j := by
  rw [mem_ruledGluing_U] at hx
  simp only [ruledGluing, Plane.coe_mk, blowup]
  fin_cases j <;> simp [unit, order, weight] <;> field_simp

/-- The map to `ℂ³` on the plane at infinity. -/
theorem coordinate_inl (j : Fin 3) (p : ℂ × ℂ) :
    coordinate j (inl p) = p.1 ^ order 2 j * p.2 ^ weight j * unit 2 j p.1 := rfl

/-- The map to `ℂ³` on the plane at zero. -/
theorem coordinate_inr (j : Fin 3) (p : ℂ × ℂ) :
    coordinate j (inr p) = p.1 ^ weight j * p.2 ^ order 0 j * (p.2 - 1) ^ order 1 j :=
  ruledGluing.desc_inr (coordinate_compat j) _

/-- The map to `ℂ³` is smooth. -/
theorem contMDiff_coordinate (j : Fin 3) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (coordinate j) := by
  refine Manifold.OpenGluing.contMDiff_desc isSmooth_ruledGluing (coordinate_compat j) ?_ ?_
  · refine ContDiff.contMDiff (f := fun p : ℂ × ℂ =>
      p.1 ^ order 2 j * p.2 ^ weight j * unit 2 j p.1) ?_ |>.comp Plane.contMDiff_coe
    exact ((contDiff_fst.pow _).mul (contDiff_snd.pow _)).mul
      ((contDiff_const.sub contDiff_fst).pow _)
  · refine ContDiff.contMDiff (f := fun p : ℂ × ℂ =>
      p.1 ^ weight j * p.2 ^ order 0 j * (p.2 - 1) ^ order 1 j) ?_ |>.comp Plane.contMDiff_coe
    exact ((contDiff_fst.pow _).mul (contDiff_snd.pow _)).mul
      ((contDiff_snd.sub contDiff_const).pow _)

/-- The planes at the three marked fibres. -/
def markedPlane (i : Fin 3) : ℂ × ℂ → Ruled :=
  ![fun p => inr (p.2, p.1 + 0), fun p => inr (p.2, p.1 + 1), inl] i

/-- A point of either plane at a finite marked fibre is `inr` of the base point. -/
theorem markedPlane_eq {i : Fin 3} {p : ℂ × ℂ} (h : i = 2 → p.1 ≠ 0) :
    markedPlane i p = inr (basePoint i p) := by
  fin_cases i
  · simp [markedPlane, basePoint]
  · simp [markedPlane, basePoint]
  · exact inl_eq_inr_iff.2 ⟨h rfl, rfl⟩

end Ruled

open Ruled in
/-- The first stage: the central sphere. -/
def baseStage : Stage where
  carrier := Ruled
  orientation := Ruled.orientation
  isInteriorPoint x := by
    refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_
    have h' : x ∈ (𝓡∂ 4).boundary Ruled := h
    rw [Manifold.OpenGluing.boundary_eq isSmooth_ruledGluing (by simp)] at h'
    simp [Plane.boundary_eq] at h'
  m := fun _ => 0
  m_le _ := Nat.zero_le _
  sphere _ := id
  arm := markedPlane
  flow := fibreFlow
  val x j := coordinate j x
  contMDiff_flow := contMDiff_fibreFlow
  flow_zero x := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x <;> simp [scale]
  flow_add u v x := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x <;>
      simp [scale, Real.exp_add, mul_assoc]
  flow_arm i u p := by
    fin_cases i <;> simp [markedPlane, scale]
  flow_free u p := fibreFlow_inr u p
  contMDiff_val := contMDiff_coordinate
  val_flow u x j := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · rw [fibreFlow_inl, coordinate_inl, coordinate_inl]
      simp only [scale, Int.cast_zero, Int.cast_one, zero_mul, one_mul, Real.exp_zero,
        Complex.ofReal_one, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      ring
    · rw [fibreFlow_inr, coordinate_inr, coordinate_inr]
      simp only [scale, Int.cast_zero, Int.cast_one, zero_mul, one_mul, Real.exp_zero,
        Complex.ofReal_one, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      ring
  val_free p j := coordinate_inr j p
  val_arm i p j := by
    have hf : fstExp i 0 j = order i j := by simp [fstExp]
    have hs : sndExp i 0 j = weight j := by simp [sndExp]
    rw [hf, hs]
    fin_cases i
    · simp only [markedPlane, unit, transverse, Fin.zero_eta, Matrix.cons_val, coordinate_inr,
        add_zero, zero_add, pow_one, pow_zero, mul_one]
      ring
    · simp [markedPlane, coordinate_inr, unit, transverse]
      ring
    · simp [markedPlane, coordinate_inl, unit, transverse]
  val_sphere _ _ x hx j := by
    have hw : weight j ≠ 0 := by fin_cases j <;> simp [weight]
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · rw [inl_mem_zeroSection] at hx
      simp [coordinate_inl, hx, hw]
    · rw [inr_mem_zeroSection] at hx
      simp [coordinate_inr, hx, hw]
  isLocalDiffeomorph_arm i := by
    have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ruledGluing.inl :=
      fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl isSmooth_ruledGluing x
    have hr : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ruledGluing.inr :=
      fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inr isSmooth_ruledGluing x
    fin_cases i
    · exact fun x => IsLocalDiffeomorphAt.comp _ _ ((swapShift 0).isLocalDiffeomorph x) (hr _)
    · exact fun x => IsLocalDiffeomorphAt.comp _ _ ((swapShift 1).isLocalDiffeomorph x) (hr _)
    · exact hl
  preserves_arm i := by
    have hr : ∀ c : ℂ, Plane.orientation.Preserves Ruled.orientation
        (ruledGluing.inr ∘ swapShift c) := fun c x =>
      Manifold.Orientation.PreservesAt.comp (Ruled.preserves_inr _) (preserves_swapShift c x)
        (((Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing) _).mdifferentiableAt (by simp))
        (((swapShift c).contMDiff _).mdifferentiableAt (by simp))
    fin_cases i
    · exact hr 0
    · exact hr 1
    · exact Ruled.preserves_inl
  injective_arm i := by
    fin_cases i
    · intro p q h
      have := isOpenEmbedding_inr.injective h
      ext <;> simp_all
    · intro p q h
      have := isOpenEmbedding_inr.injective h
      ext <;> simp_all
    · exact isOpenEmbedding_inl.injective
  isLocalDiffeomorph_sphere _ := (Diffeomorph.refl (𝓡∂ 4) Ruled ∞).isLocalDiffeomorph
  preserves_sphere _ x := Manifold.Orientation.preservesAt_id _ x
  injective_sphere _ := Function.injective_id
  escape i x := by
    obtain ⟨q, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · refine ⟨inl '' (Metric.ball 0 (‖q.1‖ + 1) ×ˢ Metric.ball 0 (‖q.2‖ + 1)),
        (isOpenEmbedding_inl.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
          ⟨q, ⟨by simp, by simp⟩, rfl⟩,
        (‖q.2‖ + 1) * ((‖q.1‖ + 1) ^ 2 + 1), fun p hp hR => ?_⟩
      rintro ⟨r, ⟨hr1, hr2⟩, hr⟩
      rw [mem_ball_zero_iff] at hr1 hr2
      have hC : (‖r.2‖ : ℝ) * (‖r.1‖ ^ 2 + 1) < (‖q.2‖ + 1) * ((‖q.1‖ + 1) ^ 2 + 1) :=
        mul_lt_mul'' hr2 (by gcongr) (by positivity) (by positivity)
      fin_cases i
      · obtain ⟨_, h⟩ := inl_eq_inr_iff.1 hr
        have h' : ‖p.2‖ = ‖r.2‖ * ‖r.1‖ ^ 2 := by
          simpa [blowup] using (congrArg (fun z : ℂ × ℂ => ‖z.1‖) h).symm
        nlinarith [norm_nonneg r.2]
      · obtain ⟨_, h⟩ := inl_eq_inr_iff.1 hr
        have h' : ‖p.2‖ = ‖r.2‖ * ‖r.1‖ ^ 2 := by
          simpa [blowup] using (congrArg (fun z : ℂ × ℂ => ‖z.1‖) h).symm
        nlinarith [norm_nonneg r.2]
      · have h := isOpenEmbedding_inl.injective hr
        subst h
        nlinarith [norm_nonneg r.2]
    · refine ⟨inr '' (Metric.ball 0 (‖q.1‖ + 1) ×ˢ Metric.ball 0 (‖q.2‖ + 1)),
        (isOpenEmbedding_inr.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
          ⟨q, ⟨by simp, by simp⟩, rfl⟩,
        (‖q.1‖ + 1) * ((‖q.2‖ + 1) ^ 2 + 1), fun p hp hR => ?_⟩
      rintro ⟨r, ⟨hr1, hr2⟩, hr⟩
      rw [mem_ball_zero_iff] at hr1 hr2
      have hC : (‖r.1‖ : ℝ) * (‖r.2‖ ^ 2 + 1) < (‖q.1‖ + 1) * ((‖q.2‖ + 1) ^ 2 + 1) :=
        mul_lt_mul'' hr1 (by gcongr) (by positivity) (by positivity)
      fin_cases i
      · have h := congrArg Prod.fst (isOpenEmbedding_inr.injective hr)
        simp only at h
        rw [h] at hC
        nlinarith [norm_nonneg p.2]
      · have h := congrArg Prod.fst (isOpenEmbedding_inr.injective hr)
        simp only at h
        rw [h] at hC
        nlinarith [norm_nonneg p.2]
      · obtain ⟨hp0, h⟩ := inl_eq_inr_iff.1 hr.symm
        have h1 : ‖r.1‖ = ‖p.2‖ * ‖p.1‖ ^ 2 := by
          simp [← h, blowup]
        have h2 : ‖r.2‖ = ‖p.1‖⁻¹ := by
          simp [← h, blowup]
        have h3 : ‖r.1‖ * ‖r.2‖ ^ 2 = ‖p.2‖ := by
          rw [h1, h2]
          field_simp [norm_ne_zero_iff.2 hp0]
        nlinarith [norm_nonneg r.1]
  eq_of_arm_eq_arm := by
    have key : ∀ (c : ℂ) (p p' : ℂ × ℂ), ‖c‖ ≤ 1 → ‖p.1‖ ≤ 1 / 4 → ‖p'.1‖ ≤ 1 / 4 →
        inr (p.2, p.1 + c) ≠ inl p' := by
      intro c p p' hc hp hp' h
      obtain ⟨hne, h'⟩ := inl_eq_inr_iff.1 h.symm
      have h2 : ‖p.1 + c‖ * ‖p'.1‖ = 1 := by
        have h3 := congrArg Prod.snd h'
        simp only [blowup] at h3
        rw [← h3, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
      have h4 := norm_add_le p.1 c
      nlinarith [norm_nonneg p'.1]
    have key' : ∀ p p' : ℂ × ℂ, ‖p.1‖ ≤ 1 / 4 → ‖p'.1‖ ≤ 1 / 4 →
        inr (p.2, p.1 + 0) ≠ inr (p'.2, p'.1 + 1) := by
      intro p p' hp hp' h
      have h' := congrArg Prod.snd (isOpenEmbedding_inr.injective h)
      simp only [add_zero] at h'
      have h1 := norm_sub_le p.1 p'.1
      rw [h', add_sub_cancel_left, norm_one] at h1
      rw [h'] at hp
      linarith
    intro i i' p p' hp hp' h
    simp only [transverse, zero_add, pow_one, pow_zero, mul_one] at hp hp'
    fin_cases i <;> fin_cases i' <;> first
      | rfl
      | exact absurd h (key' p p' hp hp')
      | exact absurd h.symm (key' p' p hp' hp)
      | exact absurd h (key 0 p p' (by simp) hp hp')
      | exact absurd h (key 1 p p' (by simp) hp hp')
      | exact absurd h.symm (key 0 p' p (by simp) hp' hp)
      | exact absurd h.symm (key 1 p' p (by simp) hp' hp)
  arm_eq i a b ha hb := by
    rw [markedPlane_eq (fun _ => ha)]
    simp [transverse]
  arm_zero i a := by
    fin_cases i <;> simp [markedPlane, crossing]
  arm_axis i b n hn h := by
    rw [image_id] at h
    rcases n with _ | ⟨i', k⟩
    · refine ⟨?_, rfl⟩
      fin_cases i
      · simpa [markedPlane, inr_mem_zeroSection] using h
      · simpa [markedPlane, inr_mem_zeroSection] using h
      · simpa [markedPlane, inl_mem_zeroSection] using h
    · exact absurd hn (Nat.not_lt_zero k)
  axis_notMem_free i b p hp h := by
    fin_cases i
    · have h' := congrArg Prod.snd (isOpenEmbedding_inr.injective h)
      exact hp.2.1 (by simpa using h'.symm)
    · have h' := congrArg Prod.snd (isOpenEmbedding_inr.injective h)
      exact hp.2.2 (by simpa using h'.symm)
    · exact (inl_eq_inr_iff.1 h).1 rfl
  sphere_notMem_free _ _ x hx p hp h := by
    rw [show x = inr p from h, inr_mem_zeroSection] at hx
    exact hp.1 hx
  sphere_crossing i k a hk := absurd hk (Nat.not_lt_zero k)
  inter_spheres n n' hn hn' hne := by
    rcases n with _ | ⟨i, k⟩ <;> rcases n' with _ | ⟨i', k'⟩
    · exact absurd rfl hne
    · exact absurd hn' (Nat.not_lt_zero k')
    · exact absurd hn (Nat.not_lt_zero k)
    · exact absurd hn (Nat.not_lt_zero k)
  cover x := by
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · by_cases h2 : p.2 = 0
      · exact Or.inl ⟨none, trivial, inl p, inl_mem_zeroSection.2 h2, rfl⟩
      by_cases h1 : p.1 = 0
      · exact Or.inr (Or.inr ⟨2, p.2, h2, congrArg inl (Prod.ext h1 rfl)⟩)
      have e : inl p = inr (blowup p) := inl_eq_inr_iff.2 ⟨h1, rfl⟩
      by_cases h3 : (blowup p).2 = 1
      · refine Or.inr (Or.inr ⟨1, (blowup p).1, mul_ne_zero h2 (pow_ne_zero 2 h1), ?_⟩)
        rw [e]
        exact congrArg inr (Prod.ext rfl (by simpa using h3))
      · exact Or.inr (Or.inl ⟨blowup p, ⟨mul_ne_zero h2 (pow_ne_zero 2 h1), inv_ne_zero h1, h3⟩, e⟩)
    · by_cases h1 : p.1 = 0
      · exact Or.inl ⟨none, trivial, inr p, inr_mem_zeroSection.2 h1, rfl⟩
      by_cases h2 : p.2 = 0
      · exact Or.inr (Or.inr ⟨0, p.1, h1, congrArg inr (Prod.ext rfl (by simpa using h2))⟩)
      by_cases h3 : p.2 = 1
      · exact Or.inr (Or.inr ⟨1, p.1, h1, congrArg inr (Prod.ext rfl (by simpa using h3))⟩)
      · exact Or.inr (Or.inl ⟨p, ⟨h1, h2, h3⟩, rfl⟩)
  exists_isCompact := by
    refine ⟨inr '' (Metric.closedBall 0 16 ×ˢ Metric.closedBall 0 4) ∪
        inl '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1),
      (((isCompact_closedBall 0 16).prod (isCompact_closedBall 0 4)).image
        isOpenEmbedding_inr.continuous).union
      (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image
        isOpenEmbedding_inl.continuous), fun x hx => ?_⟩
    have far : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 / 4 →
        inl p ∈ inl '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∨
          ∃ q : ℂ × ℂ, ‖transverse 0 q‖ ≤ 1 / 4 ∧ 1 ≤ ‖q.2‖ ∧ inl p = markedPlane 2 q := by
      intro p hp
      rcases le_total ‖p.2‖ 1 with h | h
      · exact Or.inl ⟨p, ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; linarith,
          by simpa using h⟩, rfl⟩
      · exact Or.inr ⟨p, by simpa [transverse] using hp, h, rfl⟩
    have far' : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 / 4 →
        inl p ∈ inr '' (Metric.closedBall (0 : ℂ) 16 ×ˢ Metric.closedBall (0 : ℂ) 4) ∪
          inl '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∨
          ∃ i q, ‖transverse 0 q‖ ≤ 1 / 4 ∧ 1 ≤ ‖q.2‖ ∧ inl p = markedPlane i q := fun p hp =>
      (far p hp).imp Or.inr fun ⟨q, hq⟩ => ⟨2, q, hq⟩
    have near : ∀ p : ℂ × ℂ, ‖p.2‖ ≤ 4 →
        ‖p.1 ^ weight 2 * p.2 ^ order 0 2 * (p.2 - 1) ^ order 1 2‖ ≤ 1 →
        inr p ∈ inr '' (Metric.closedBall (0 : ℂ) 16 ×ˢ Metric.closedBall (0 : ℂ) 4) ∪
          inl '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∨
          ∃ i q, ‖transverse 0 q‖ ≤ 1 / 4 ∧ 1 ≤ ‖q.2‖ ∧ inr p = markedPlane i q := by
      intro p hp hz
      by_cases hs : ‖p.1‖ ≤ 16
      · exact Or.inl (Or.inl ⟨p, ⟨by simpa using hs, by simpa using hp⟩, rfl⟩)
      have h1 : 1 ≤ ‖p.1‖ := by linarith [not_le.1 hs]
      by_cases h0 : ‖p.2‖ ≤ 1 / 4
      · exact Or.inr ⟨0, (p.2, p.1), by simpa [transverse] using h0, h1,
          congrArg inr (Prod.ext rfl (by simp))⟩
      by_cases h2 : ‖p.2 - 1‖ ≤ 1 / 4
      · exact Or.inr ⟨1, (p.2 - 1, p.1), by simpa [transverse] using h2, h1,
          congrArg inr (Prod.ext rfl (by simp))⟩
      exfalso
      simp only [norm_mul, norm_pow, weight, order, Matrix.cons_val] at hz
      have h3 : (16 : ℝ) ^ 6 * (1 / 4) ^ 3 * (1 / 4) ^ 4 ≤
          ‖p.1‖ ^ 6 * ‖p.2‖ ^ 3 * ‖p.2 - 1‖ ^ 4 := by
        gcongr <;> linarith [not_le.1 hs, not_le.1 h0, not_le.1 h2]
      norm_num at h3
      linarith
    have hz : ‖coordinate 2 x‖ ≤ 1 := by
      by_contra h
      have h10 : 1 < ‖coordinate 2 x‖ ^ 10 := one_lt_pow₀ (not_le.1 h) (by norm_num)
      nlinarith [pow_nonneg (norm_nonneg (coordinate 0 x)) 4,
        pow_nonneg (norm_nonneg (coordinate 1 x)) 6]
    obtain ⟨p, rfl | rfl⟩ := exists_eq_inl_or_inr x
    · by_cases hp : ‖p.1‖ ≤ 1 / 4
      · exact far' p hp
      · have h0 : p.1 ≠ 0 := fun h => hp (by simp [h])
        have e : inl p = inr (blowup p) := inl_eq_inr_iff.2 ⟨h0, rfl⟩
        rw [e] at hz ⊢
        rw [coordinate_inr] at hz
        refine near _ ?_ hz
        simp only [blowup, norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [not_le.1 hp])
    · by_cases hp : ‖p.2‖ ≤ 4
      · rw [coordinate_inr] at hz
        exact near p hp hz
      · have h0 : p.2 ≠ 0 := fun h => hp (by simp [h])
        have e : inl (blowdown p) = inr p :=
          inl_eq_inr_iff.2 ⟨blowdown_fst_ne_zero h0, blowup_blowdown h0⟩
        rw [← e]
        refine far' _ ?_
        simp only [blowdown, norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [not_le.1 hp])

end EightResolution

end Manifold3
