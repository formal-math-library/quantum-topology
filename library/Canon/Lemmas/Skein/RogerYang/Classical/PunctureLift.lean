/-
The lift of the disc of a puncture ball and the logarithm along a turning ribbon.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcEnds
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureFrames

/-!
# The lift of the disc of a puncture ball

The horizontal disc of a puncture ball, read with the orientation of the model of the end, lifts
through the exponential to a map of the plane on which one turn acts by the turn of the model, and
the two strands lift to the two horizontal rays of angles `0` and `π`, which follow the model with
angles that differ by `π`.

## Main definitions

* `Skein.RogerYang.Classical.ballPoint σ`: the horizontal plane of a ball, on the side `σ`.
* `Skein.RogerYang.Classical.turnLog η`: the logarithm along the turning ribbon on the side `η`.

## Main statements

* `Skein.RogerYang.Classical.EndModel.exists_punctureLift`: the lift.
* `Skein.RogerYang.Classical.EndModel.mobVec_turn_inv`: the backward turn along the vector.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

/-! ### The horizontal plane -/

/-- The point of the horizontal plane with the complex coordinate `z`, read on the side `σ`. -/
def ballPoint (σ : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.re, σ * z.im, 0]

theorem contDiff_ballPoint (σ : ℝ) : ContDiff ℝ ∞ (ballPoint σ) :=
  (contDiff_piLp (p := 2)).2 fun k => by
    fin_cases k
    · simp only [ballPoint]
      exact Complex.reCLM.contDiff
    · simp only [ballPoint]
      exact contDiff_const.mul Complex.imCLM.contDiff
    · simpa [ballPoint] using contDiff_const

/-- Small points of the plane are in the standard ball. -/
theorem ballPoint_mem_standardBall {σ : ℝ} (hσ : |σ| = 1) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    ballPoint σ z ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [ballPoint] using (Complex.abs_re_le_norm z).trans hz
  · simpa [ballPoint, abs_mul, hσ] using (Complex.abs_im_le_norm z).trans hz
  · simp [ballPoint]

/-! ### The logarithm along a turning ribbon -/

/-- The logarithm of the point `x + η * hill x * I` of the turning ribbon on the side `η`, with
an angle between `0` and `η * π`. -/
def turnLog (η x : ℝ) : ℂ :=
  Complex.log ⟨hill x, -(η * x)⟩ + ((η * (Real.pi / 2) : ℝ) : ℂ) * Complex.I

/-- The point whose logarithm is taken lies off the negative real half axis. -/
theorem turnLog_mem_slitPlane {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    (⟨hill x, -(η * x)⟩ : ℂ) ∈ Complex.slitPlane := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl (by simp [hill_zero])
  · exact Or.inr (by simp [hη, hx])

theorem continuous_turnLog {η : ℝ} (hη : η ≠ 0) : Continuous (turnLog η) := by
  refine (Continuous.clog ?_ (turnLog_mem_slitPlane hη)).add continuous_const
  have h : Continuous hill := contDiff_hill.continuous
  rw [show (fun x : ℝ => (⟨hill x, -(η * x)⟩ : ℂ)) =
    fun x => (hill x : ℂ) + ((-(η * x) : ℝ) : ℂ) * Complex.I from
      funext fun x => Complex.ext (by simp) (by simp)]
  fun_prop

/-- The exponential of the logarithm is the point of the ribbon. -/
theorem exp_turnLog {η : ℝ} (hη : η = 1 ∨ η = -1) (x : ℝ) :
    Complex.exp (turnLog η x) = ⟨x, η * hill x⟩ := by
  rw [turnLog, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero
    (turnLog_mem_slitPlane (by rcases hη with rfl | rfl <;> norm_num) x))]
  rcases hη with rfl | rfl
  · simp only [one_mul]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    apply Complex.ext <;> simp
  · rw [show (((-1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    apply Complex.ext <;> simp

/-- Beyond the distance `1` on the positive side the angle is `0`. -/
theorem turnLog_of_one_le {η : ℝ} (hη : η = 1 ∨ η = -1) {x : ℝ} (hx : 1 ≤ x) :
    turnLog η x = (Real.log x : ℂ) := by
  have h0 : 0 < x := by linarith
  have e : (⟨hill x, -(η * x)⟩ : ℂ) = (x : ℂ) * (-(η : ℂ) * Complex.I) := by
    rw [hill_eq_zero_iff.2 (show 1 ≤ |x| by rwa [abs_of_pos h0])]
    apply Complex.ext <;> simp [mul_comm]
  rcases hη with rfl | rfl
  · rw [turnLog, e, Complex.log_ofReal_mul h0 (by simp), Complex.ofReal_one, neg_one_mul,
      Complex.log_neg_I]
    push_cast
    ring
  · rw [turnLog, e, Complex.log_ofReal_mul h0 (by simp)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, Complex.log_I]
    push_cast
    ring

/-- Beyond the distance `1` on the negative side the angle is `η * π`. -/
theorem turnLog_of_le {η : ℝ} (hη : η = 1 ∨ η = -1) {x : ℝ} (hx : x ≤ -1) :
    turnLog η x = (Real.log (-x) : ℂ) + ((η * Real.pi : ℝ) : ℂ) * Complex.I := by
  have h0 : 0 < -x := by linarith
  have e : (⟨hill x, -(η * x)⟩ : ℂ) = ((-x : ℝ) : ℂ) * ((η : ℂ) * Complex.I) := by
    rw [hill_eq_zero_iff.2 (show 1 ≤ |x| by rw [abs_of_neg (by linarith)]; linarith)]
    apply Complex.ext <;> simp [mul_comm]
  rcases hη with rfl | rfl
  · rw [turnLog, e, Complex.log_ofReal_mul h0 (by simp), Complex.ofReal_one, one_mul,
      Complex.log_I]
    push_cast
    ring
  · rw [turnLog, e, Complex.log_ofReal_mul h0 (by simp)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.log_neg_I]
    push_cast
    ring

/-- Up to the distance `5 / 2` the ribbon is nearer than `3`. -/
theorem re_turnLog_le {η : ℝ} (hη : η = 1 ∨ η = -1) {x : ℝ} (hx : |x| ≤ 5 / 2) :
    (turnLog η x).re ≤ Real.log 3 := by
  rw [← Real.exp_le_exp, ← Complex.norm_exp, exp_turnLog hη, Real.exp_log three_pos,
    Complex.norm_def]
  refine (Real.sqrt_le_left three_pos.le).2 ?_
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have h1 := hill_le_one x
  have h2 := hill_nonneg x
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  simp only [Complex.normSq_mk]
  nlinarith [mul_le_mul h1 h1 h2 zero_le_one, mul_le_mul_of_nonneg_left h4 (abs_nonneg x)]

/-- **Half a turn.**  A continuous angle of `cos t + c * sin t` for `c` in the upper half plane
grows by `π` while `t` grows by `π`. -/
theorem eq_pi_of_angle {h : ℝ → ℝ} {c : ℂ} (hc : ContinuousOn h (Icc 0 Real.pi)) (h0 : h 0 = 0)
    (him : 0 < c.im) (H : ∀ t ∈ Icc 0 Real.pi, ∃ s : ℝ, 0 < s ∧
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * c = (s : ℂ) * Complex.exp ((h t : ℂ) * Complex.I)) :
    h Real.pi = Real.pi := by
  have hsin : ∀ t ∈ Icc 0 Real.pi, ∃ s : ℝ, 0 < s ∧ Real.sin t * c.im = s * Real.sin (h t) ∧
      Real.cos t + Real.sin t * c.re = s * Real.cos (h t) := fun t ht => by
    obtain ⟨s, hs, e⟩ := H t ht
    refine ⟨s, hs, ?_, ?_⟩
    · have h1 := congrArg Complex.im e
      rwa [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, zero_add] at h1
    · have h1 := congrArg Complex.re e
      rwa [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re] at h1
  have hpos : ∀ t ∈ Ioo 0 Real.pi, 0 < Real.sin (h t) := fun t ht => by
    obtain ⟨s, hs, e, -⟩ := hsin t (Ioo_subset_Icc_self ht)
    by_contra hn
    nlinarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) him,
      mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.1 hn)]
  obtain ⟨s, hs, e1, e2⟩ := hsin Real.pi (right_mem_Icc.2 Real.pi_pos.le)
  simp only [Real.sin_pi, zero_mul, Real.cos_pi, add_zero] at e1 e2
  have hsin0 : Real.sin (h Real.pi) = 0 := by simpa [hs.ne'] using e1.symm
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin0
  have hk0 : k ≠ 0 := fun hk0 => by
    rw [← hk, hk0] at e2
    simp at e2
    linarith
  -- the angle passes no multiple of `π` and no value of negative sine
  have hno : ∀ y : ℝ, Real.sin y ≤ 0 → y ∈ uIcc (h 0) (h Real.pi) → y = h 0 ∨ y = h Real.pi :=
    fun y hy hmem => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (uIcc_of_le Real.pi_pos.le ▸ hc) hmem
      rw [uIcc_of_le Real.pi_pos.le] at ht
      rcases ht.1.eq_or_lt with e | e
      · exact Or.inl (by rw [e])
      rcases ht.2.eq_or_lt with e' | e'
      · exact Or.inr (by rw [e'])
      exact absurd hy (hpos t ⟨e, e'⟩).not_ge
  rw [h0, ← hk] at hno
  rcases lt_or_gt_of_ne hk0 with hk1 | hk1
  · have hle : (k : ℝ) * Real.pi ≤ -Real.pi := by
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk1
      nlinarith [Real.pi_pos]
    rcases hno (-(Real.pi / 2)) (by simp) (mem_uIcc_of_ge (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])) with e | e <;> linarith [Real.pi_pos]
  · have hle : Real.pi ≤ (k : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Real.pi_pos]
    rcases hno Real.pi (by simp) (mem_uIcc_of_le Real.pi_pos.le hle) with e | e
    · linarith [Real.pi_pos]
    · exact hk ▸ e.symm

/-! ### The lift -/

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ}

omit [TopologicalSpace S] in
/-- The disc of a puncture ball has an injective differential at the puncture, in the chart
there. -/
theorem exists_hasFDerivAt_disc (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) :
    ∃ D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective D ∧
      HasFDerivAt (fun z => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (φ (ballPoint 1 z)).1) D 0 := by
  obtain ⟨P, r, hr, hD⟩ := hB.exists_mfderiv
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ (ballPoint 1) 0
  have hT : HasFDerivAt (ballPoint 1) T 0 :=
    ((contDiff_ballPoint 1).differentiable (by simp) 0).hasFDerivAt
  have hTz : ∀ z, (T z).ofLp 0 = z.re ∧ (T z).ofLp 1 = z.im ∧ (T z).ofLp 2 = 0 := fun z => by
    have hk := fun k : Fin 3 =>
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp (0 : ℂ) hT
    refine ⟨?_, ?_, ?_⟩
    · exact DFunLike.congr_fun ((hk 0).unique (show HasFDerivAt (fun z : ℂ => z.re) _ 0 from
        Complex.reCLM.hasFDerivAt)) z
    · refine (DFunLike.congr_fun ((hk 1).unique (show HasFDerivAt (fun z : ℂ => 1 * z.im) _ 0
        from Complex.imCLM.hasFDerivAt.const_mul 1)) z).trans ?_
      simp
    · exact DFunLike.congr_fun ((hk 2).unique (show HasFDerivAt (fun _ : ℂ => (0 : ℝ)) 0 0 from
        hasFDerivAt_const 0 _)) z
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ (ballPoint 1 0)
  let D := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp L).comp T
  have hx : (φ (ballPoint 1 0)).1 = v.1 := hB.fst_axis (by simp [ballPoint]) (by simp [ballPoint])
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ ∘ ballPoint 1) 0 (L.comp T) :=
    (hB.1.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℂ) hT.hasMFDerivAt
  have h3 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) ((φ ∘ ballPoint 1) 0)).comp (0 : ℂ) h2
  have h4 := h3.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_refl,
    modelWithCornersSelf_partialEquiv, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe,
    range_id, id_eq] at h4
  refine ⟨D, (injective_iff_map_eq_zero _).2 fun z hz => ?_, ?_⟩
  · obtain ⟨t0, t1, t2⟩ := hTz z
    have hsnd : (L (T z)).2 = 0 :=
      (congrArg Prod.snd (hD (ballPoint 1 0) (T z))).trans (by simp [t2])
    have hLz : L (T z) = 0 := Prod.ext hz hsnd
    have hTz0 : T z = 0 := (hB.1.bijective_mfderiv _).1 (hLz.trans (map_zero L).symm)
    rw [hTz0] at t0 t1
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at t0 t1
    exact Complex.ext t0.symm t1.symm
  · simp only [Function.comp_def, hx] at h4
    exact hasFDerivWithinAt_univ.1 h4

/-- **The lift of the disc of a puncture ball.**  On one side `σ` the exponential of the disc
lifts to a map of the plane on which one turn acts by the turn of the model, and along the two
rays of angles `0` and `π` the lift follows the model with angles that differ by `π`, the angles
of the velocities of the two strands. -/
theorem EndModel.exists_punctureLift (E : EndModel ι j N p Γ v h) (hι : IsEmbedding ι)
    (hΓ : IsSpinGroup ι j N p Γ) (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) :
    ∃ (σ θ : ℝ) (Φ : C(ℂ, ℍ)), (σ = 1 ∨ σ = -1) ∧
      (∀ w : ℂ, w.re ≤ Real.log 3 → ι (p (Φ w)) = (φ (ballPoint σ (Complex.exp w))).1) ∧
      (∀ w, Φ (w + 2 * Real.pi * Complex.I) = E.turn • Φ w) ∧
      ∀ ε x : ℝ, ε = 1 ∧ x = 0 ∨ ε = -1 ∧ x = Real.pi →
        (∃ s : ℝ, 0 < s ∧ HasDerivWithinAt
          (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (φ !₂[ε * t, 0, 0]).1)
          (s • planeDir E.coord (θ + x)) (Icc 0 1) 0) ∧
        ∀ c : ℝ, 0 < c → ∀ φ' a, E.HasEndVec
          (fun t => Φ ((Real.log (c * t) : ℂ) + (x : ℂ) * Complex.I)) φ' a
          (((punctureSign j N v.1 E.coord (θ + x + φ') a : ℤˣ) : ℤ) • E.vec) := by
  obtain ⟨D₀, hD₀, hD₀d⟩ := exists_hasFDerivAt_disc hB
  set κ := E.coord
  let D₁ : ℂ → ℂ := fun z => κ.symm (D₀ z)
  set a := D₁ 1
  have ha : a ≠ 0 := fun e => one_ne_zero (hD₀ (((κ.symm.map_eq_zero_iff).1 e).trans
    (map_zero D₀).symm))
  have him : (D₁ Complex.I / a).im ≠ 0 := fun e => by
    set q := (D₁ Complex.I / a).re
    have hq : D₁ Complex.I = (q : ℂ) * a := by
      rw [show ((q : ℂ)) = D₁ Complex.I / a from Complex.ext (by simp [q]) (by simp [e]),
        div_mul_cancel₀ _ ha]
    have h1 : D₀ Complex.I = D₀ ((q : ℂ) * 1) := by
      refine κ.symm.injective ?_
      rw [← Complex.real_smul, map_smul, map_smul, Complex.real_smul]
      exact hq
    have := congrArg Complex.im (hD₀ h1)
    simp at this
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < ((σ : ℂ) * (D₁ Complex.I / a)).im := by
    rcases him.lt_or_gt with e | e
    · exact ⟨-1, Or.inr rfl, by simpa using e⟩
    · exact ⟨1, Or.inl rfl, by simpa using e⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set c := (σ : ℂ) * (D₁ Complex.I / a)
  -- the disc on this side
  let T : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight ((σ : ℂ) * Complex.I)
  have hT : ∀ z, ballPoint σ z = ballPoint 1 (T z) := fun z => by
    ext k
    fin_cases k <;> simp [ballPoint, T, mul_comm]
  set G : ℂ → EuclideanSpace ℝ (Fin 2) := fun z =>
    chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (φ (ballPoint σ z)).1
  have hG : HasFDerivAt G (D₀.comp T) 0 := by
    have := HasFDerivAt.comp (f := T) (0 : ℂ) (by rw [map_zero]; exact hD₀d) T.hasFDerivAt
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [G, hT]
  have hline : ∀ u : ℂ, HasDerivWithinAt (fun t : ℝ => G (t • u)) (D₀ (T u)) (Icc 0 1) 0 :=
    fun u => by
    have h1 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact ((show HasFDerivAt G (D₀.comp T) ((0 : ℝ) • u) by rwa [zero_smul]).comp_hasDerivAt
      (0 : ℝ) h1).hasDerivWithinAt
  have hDT : ∀ r : ℝ, κ.symm (D₀ (T (Complex.exp (r * Complex.I)))) =
      a * ((Real.cos r : ℂ) + (Real.sin r : ℂ) * c) := fun r => by
    have e : T (Complex.exp (r * Complex.I)) =
        Real.cos r • (1 : ℂ) + (σ * Real.sin r) • Complex.I := by
      simp only [T, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, Complex.real_smul,
      Complex.real_smul]
    simp only [c, Complex.ofReal_mul]
    change _ * a + _ * D₁ Complex.I = _
    field_simp
  -- the family of rays
  set u : ℝ → ℂ := fun r => Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)
  set k : ℝ × ℝ → Sbar := fun q => (φ (ballPoint σ (q.2 • u q.1))).1
  have hk : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ k (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 • u q.1 :=
      contDiff_snd.smul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_fst)).mul contDiff_const))
    exact (contMDiff_fst.comp
      (hB.1.1.comp ((contDiff_ballPoint σ).comp h1).contMDiff)).contMDiffOn
  have hk0 : ∀ r ∈ Icc (0 : ℝ) 1, k (r, 0) = v.1 := fun r _ =>
    hB.fst_axis (by simp [ballPoint]) (by simp [ballPoint])
  have hkd : ∀ r : ℝ, derivWithin
      (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (k (r, t))) (Icc 0 1) 0 = D₀ (T (u r)) :=
    fun r => (hline (u r)).derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one))
  have hTinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp [T, hσ0] at h1 h2
    exact Complex.ext h1 h2
  obtain ⟨δ, hδ, L, hL, hL0, hLk⟩ := exists_log_chart v.1 κ (Real.log E.radius) hk hk0
    fun r _ => by
      rw [hkd]
      exact fun e => Complex.exp_ne_zero _ (hTinj ((hD₀ (e.trans (map_zero D₀).symm)).trans
        (map_zero T).symm))
  have hexp0 : ∀ r ∈ Icc (0 : ℝ) 1, Complex.exp (L (r, 0)) =
      a * ((Real.cos (2 * Real.pi * r) : ℂ) + (Real.sin (2 * Real.pi * r) : ℂ) * c) :=
    fun r hr => by rw [← hDT, ← hkd r, ← hL0 r hr, κ.symm_apply_apply]
  -- the angles of half turns
  have hL0c : ContinuousOn (fun r => L (r, 0)) (Icc 0 1) :=
    hL.comp (Continuous.continuousOn (f := fun r : ℝ => ((r, 0) : ℝ × ℝ)) (by fun_prop))
      fun r hr => ⟨hr, le_rfl, hδ.1.le⟩
  have half : ∀ r₀ ∈ Icc (0 : ℝ) (1 / 2), (∀ t : ℝ, Real.sin (2 * Real.pi * r₀) = 0 ∧
      Real.cos (2 * Real.pi * (r₀ + t)) =
        Real.cos (2 * Real.pi * r₀) * Real.cos (2 * Real.pi * t) ∧
      Real.sin (2 * Real.pi * (r₀ + t)) =
        Real.cos (2 * Real.pi * r₀) * Real.sin (2 * Real.pi * t)) →
      (L (r₀ + 1 / 2, 0)).im = (L (r₀, 0)).im + Real.pi := by
    intro r₀ hr₀ htrig
    set g := fun t : ℝ => (L (r₀ + t / (2 * Real.pi), 0) - L (r₀, 0)).im
    have hm : ∀ t ∈ Icc 0 Real.pi, r₀ + t / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := fun t ht => by
      have h2 : t / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [ht.2]
      constructor <;> linarith [hr₀.1, hr₀.2, div_nonneg ht.1 Real.two_pi_pos.le]
    have hg : ContinuousOn g (Icc 0 Real.pi) :=
      Complex.continuous_im.comp_continuousOn ((hL0c.comp
        (Continuous.continuousOn (f := fun t : ℝ => r₀ + t / (2 * Real.pi)) (by fun_prop)) hm).sub
          continuousOn_const)
    have key := eq_pi_of_angle hg (by simp [g]) hpos fun t ht => by
      refine ⟨_, Real.exp_pos (L (r₀ + t / (2 * Real.pi), 0) - L (r₀, 0)).re, ?_⟩
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, Complex.exp_sub,
        hexp0 _ (hm t ht), hexp0 r₀ ⟨hr₀.1, by linarith [hr₀.2]⟩, (htrig _).2.1, (htrig _).2.2,
        (htrig 0).1, mul_div_cancel₀ t (by positivity : (2 : ℝ) * Real.pi ≠ 0)]
      have hc0 : (Real.cos (2 * Real.pi * r₀) : ℂ) ≠ 0 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * r₀)
        rw [(htrig 0).1] at this
        refine Complex.ofReal_ne_zero.2 fun e => ?_
        rw [e] at this
        norm_num at this
      rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_mul]
      field_simp
    simp only [g, Complex.sub_im] at key
    rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp] at key
    linarith
  have hhalf₀ := half 0 (by norm_num) fun t => by simp
  have hhalf₁ := half (1 / 2) (by norm_num) fun t => by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 2 * Real.pi * (1 / 2 + t) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi, Real.sin_pi]
    simp
  norm_num only at hhalf₀ hhalf₁
  -- once around
  have hline' : ∀ r, ContinuousOn (fun t => L (r, t)) (Icc 0 δ) ∨ r ∉ Icc (0 : ℝ) 1 := fun r =>
    (em (r ∈ Icc (0 : ℝ) 1)).imp (fun hr => hL.comp
      (Continuous.continuousOn (f := fun t : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
      fun t ht => ⟨hr, ht⟩) id
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu1 : u 1 = u 0 := by
    simp [u, Complex.exp_two_pi_mul_I]
  have hmemT : ∀ z : ℂ, z.re < Real.log E.radius →
      chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + κ (Complex.exp z) ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).target := fun z hz =>
    E.ball_subset_target <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map, Complex.norm_exp,
        ← Real.exp_log E.radius_pos]
      exact Real.exp_lt_exp.2 hz
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq (s := Icc 0 δ) isPreconnected_Icc
    ((hline' 1).resolve_right (not_not.2 m1)) ((hline' 0).resolve_right (not_not.2 m0))
    (fun t ht => by
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [hexp0 1 m1, hexp0 0 m0]
        simp
      · obtain ⟨h1, e1⟩ := hLk 1 m1 t ⟨ht0, ht.2⟩
        obtain ⟨h0', e0⟩ := hLk 0 m0 t ⟨ht0, ht.2⟩
        have e : k (1, t) = k (0, t) := by simp [k, hu1]
        rw [e1, e0] at e
        have := κ.injective (add_left_cancel
          ((chartAt (EuclideanSpace ℝ (Fin 2)) v.1).symm.injOn (hmemT _ h1) (hmemT _ h0') e))
        rwa [Complex.exp_add, Complex.exp_add,
          mul_right_inj' (Complex.exp_ne_zero _)] at this)
    (left_mem_Icc.2 hδ.1.le)
  have hn1 : n = 1 := by
    have e := congrArg Complex.im (hn 0 (left_mem_Icc.2 hδ.1.le))
    simp at e
    have : (n : ℝ) * (2 * Real.pi) = 1 * (2 * Real.pi) := by linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  -- the lift
  have hmem : ∀ w : ℂ, (φ (ballPoint σ
      (Complex.exp ⟨min w.re (Real.log 3), w.im⟩))).1 ∈ range ι := fun w => by
    by_contra hc
    have hb : ballPoint σ (Complex.exp ⟨min w.re (Real.log 3), w.im⟩) ∈ standardBall :=
      ballPoint_mem_standardBall hσ1 ((Complex.norm_exp _).trans_le
        ((Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log three_pos)))
    obtain ⟨h1, h2⟩ := (hB.fst_mem_iff hb).1 hc
    refine Complex.exp_ne_zero ⟨min w.re (Real.log 3), w.im⟩ (Complex.ext ?_ ?_)
    · simpa [ballPoint] using h1
    · simpa [ballPoint, hσ0] using h2
  choose F hF using hmem
  have hFc : Continuous F := hι.continuous_iff.2 <| by
    rw [show ι ∘ F = fun w : ℂ =>
      (φ (ballPoint σ (Complex.exp ⟨min w.re (Real.log 3), w.im⟩))).1 from funext hF]
    refine continuous_fst.comp (hB.1.1.continuous.comp ((contDiff_ballPoint σ).continuous.comp
      (Complex.continuous_exp.comp ?_)))
    rw [show (fun w : ℂ => (⟨min w.re (Real.log 3), w.im⟩ : ℂ)) = fun w : ℂ =>
      ((min w.re (Real.log 3) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I from
        funext fun w => Complex.ext (by simp) (by simp)]
    fun_prop
  set pol : ℝ × ℝ → ℂ := fun q => (Real.log q.2 : ℂ) + ((2 * Real.pi * q.1 : ℝ) : ℂ) * Complex.I
  set W : ℝ × ℝ → ℂ := fun q => (Real.log q.2 : ℂ) + L q
  set D := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) δ
  have hlog3 : ∀ t ∈ Ioc (0 : ℝ) δ, Real.log t ≤ Real.log 3 := fun t ht =>
    Real.log_le_log ht.1 (by linarith [ht.2, hδ.2])
  have hpolk : ∀ q ∈ D, ι (F (pol q)) = k q := fun q hq => by
    rw [hF]
    have e1 : (pol q).re = Real.log q.2 := by simp [pol]
    have e2 : (⟨min (pol q).re (Real.log 3), (pol q).im⟩ : ℂ) = pol q :=
      Complex.ext (min_eq_left (e1 ▸ hlog3 _ hq.2)) rfl
    rw [e2]
    simp only [k, pol, u, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq.2.1,
      Complex.real_smul]
  have hWk : ∀ q ∈ D, (W q).re < Real.log E.radius ∧
      k q = chartPoint v.1 κ (Complex.exp (W q)) := fun q hq => hLk q.1 hq.1 q.2 hq.2
  have hpW : ∀ q ∈ D, p (E.lift (W q)) = F (pol q) := fun q hq => hι.injective <| by
    rw [E.proj_lift _ (hWk q hq).1, hpolk q hq, (hWk q hq).2]
  have hU := hΓ.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  have hq₀ : ((0, δ) : ℝ × ℝ) ∈ D := ⟨m0, hδ.1, le_rfl⟩
  have hq₁ : ((1, δ) : ℝ × ℝ) ∈ D := ⟨m1, hδ.1, le_rfl⟩
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ (pol (0, δ))
    (E.lift (W (0, δ))) (hpW _ hq₀)
  have hΦp : ∀ w, p (Φ w) = F w := congrFun hΦ
  have hlogc : ContinuousOn (fun q : ℝ × ℝ => (Real.log q.2 : ℂ)) D :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd.log fun q hq => hq.2.1.ne')
  have hWc : ContinuousOn W D :=
    hlogc.add (hL.mono (prod_mono le_rfl fun t ht => ⟨ht.1.le, ht.2⟩))
  have hpolc : ContinuousOn pol D := hlogc.add (Continuous.continuousOn (by fun_prop))
  have heq : ∀ q ∈ D, Φ (pol q) = E.lift (W q) := cov.eqOn_of_comp_eqOn
    (isPreconnected_Icc.prod isPreconnected_Ioc) (Φ.continuous.comp_continuousOn hpolc)
    (E.continuous_lift.comp_continuousOn hWc)
    (fun q hq => by simp only [Function.comp_apply]; rw [hΦp, hpW q hq]) hq₀ hΦ0
  have hturn : (fun w : ℂ => Φ (w + 2 * Real.pi * Complex.I)) = fun w => E.turn • Φ w := by
    refine cov.eq_of_comp_eq (Φ.continuous.comp (by fun_prop))
      ((continuous_const_smul _).comp Φ.continuous) (funext fun w => hι.injective ?_)
      (pol (0, δ)) ?_
    · simp only [Function.comp_apply, hU.apply_smul E.turn_mem, hΦp, hF]
      congr 3
      rw [show (⟨min (w + 2 * Real.pi * Complex.I).re (Real.log 3),
        (w + 2 * Real.pi * Complex.I).im⟩ : ℂ) =
          ⟨min w.re (Real.log 3), w.im⟩ + 2 * Real.pi * Complex.I from
            Complex.ext (by simp) (by simp), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · have e : pol (0, δ) + 2 * Real.pi * Complex.I = pol (1, δ) := by simp [pol]
      rw [e, heq _ hq₁, hΦ0, ← E.lift_add]
      congr 1
      simp only [W, hn δ ⟨hδ.1.le, le_rfl⟩, hn1]
      push_cast
      ring
  refine ⟨σ, (L (0, 0)).im, Φ, hσ, fun w hw => ?_, congrFun hturn, fun ε x hεx => ?_⟩
  · rw [hΦp, hF, min_eq_left hw]
  obtain ⟨r, hr, hxr, hur, hθr⟩ : ∃ r ∈ Icc (0 : ℝ) 1, x = 2 * Real.pi * r ∧ u r = (ε : ℂ) ∧
      (L (0, 0)).im + x = (L (r, 0)).im := by
    rcases hεx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, m0, by ring, by simp [u], add_zero _⟩
    · refine ⟨1 / 2, by norm_num, by ring, ?_, ?_⟩
      · simp only [u]
        rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
        simp
      · norm_num only
        linarith
  have hε : ∀ t : ℝ, (φ !₂[ε * t, 0, 0]).1 = k (r, t) := fun t => by
    simp only [k, hur, Complex.real_smul]
    congr 3
    ext i
    fin_cases i <;> simp [mul_comm]
  refine ⟨⟨Real.exp (L (r, 0)).re, Real.exp_pos _, ?_⟩, fun b hb φ' a' => ?_⟩
  · have hd := hline (u r)
    rw [← hkd r, ← hL0 r hr] at hd
    rw [hθr, planeDir, ← map_smul, Complex.real_smul, Circle.coe_exp, Complex.ofReal_exp,
      ← Complex.exp_add, Complex.re_add_im]
    exact hd.congr (fun t _ => by rw [hε]) (by rw [hε])
  · have hmap : ∀ t ∈ Ioc 0 (δ / b), ((r, b * t) : ℝ × ℝ) ∈ D := fun t ht =>
      ⟨hr, mul_pos hb ht.1, by
        have := (le_div_iff₀ hb).1 ht.2
        linarith⟩
    refine ⟨δ / b, (L (r, 0)).im, fun t => W (r, b * t), 1, div_pos hδ.1 hb, Γ.one_mem,
      hWc.comp (Continuous.continuousOn (f := fun t : ℝ => ((r, b * t) : ℝ × ℝ)) (by fun_prop))
        hmap, ?_, fun t ht => ⟨(hWk _ (hmap t ht)).1, ?_⟩, by rw [hθr, mobVec_one]⟩
    · have h1 : Tendsto (fun t => L (r, t)) (𝓝[>] 0) (𝓝 (L (r, 0))) :=
        (((hline' r).resolve_right (not_not.2 hr)) 0 (left_mem_Icc.2 hδ.1.le)).mono_left
          ((nhdsWithin_Ioo_eq_nhdsGT hδ.1).symm.trans_le (nhdsWithin_mono _ Ioo_subset_Icc_self))
      have h2 : Tendsto (fun t : ℝ => b * t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using ((continuous_const_mul b).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hb ht
      refine (((Complex.continuous_im.tendsto _).comp h1).comp h2).congr fun t => ?_
      simp [W]
    · rw [one_smul, ← heq _ (hmap t ht)]
      simp only [pol, hxr]

/-! ### Algebra of the end vectors -/

namespace EndModel

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- **The backward turn** is minus the identity plus the shear of parameter `h` along the
vector. -/
theorem mobVec_turn_inv (E : EndModel ι j N p Γ v h) (hh : 0 < h) (x : ℝ × ℝ) :
    mobVec E.turn⁻¹ x = -x + (h * vecDet E.vec x) • E.vec := by
  obtain ⟨g, -, hv, ht, -⟩ := E.exists_coord
  have h2 : Teichmuller.trans (-1) * Teichmuller.trans 1 = 1 := by
    rw [← trans_add, neg_add_cancel, trans_zero]
  have e : E.turn⁻¹ = -(g * Teichmuller.trans (-1) * g⁻¹) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [ht]
    simp only [mul_neg, neg_mul, neg_neg]
    rw [mul_assoc (g * Teichmuller.trans (-1)),
      ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul, ← mul_assoc, mul_assoc g, h2,
      mul_one, mul_inv_cancel]
  rw [e, hv]
  exact mobVec_neg_cuspShear g hh x

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- The two ways past a puncture. -/
theorem vecDet_add_vecDet_turn_inv (E : EndModel ι j N p Γ v h) (hh : 0 < h) (a b : ℝ × ℝ) :
    vecDet a b + vecDet (mobVec E.turn⁻¹ a) b = h * (vecDet E.vec a * vecDet E.vec b) := by
  rw [E.mobVec_turn_inv hh]
  simp only [vecDet, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- The two closed curves through a puncture. -/
theorem trace_add_trace_turn_inv (E : EndModel ι j N p Γ v h) (hh : 0 < h) (M : SL(2, ℝ)) :
    M 0 0 + M 1 1 + ((E.turn⁻¹ * M) 0 0 + (E.turn⁻¹ * M) 1 1) =
      h * vecDet E.vec (mobVec M E.vec) := by
  have e0 := congrArg Prod.fst (E.mobVec_turn_inv hh (mobVec M ((1, 0) : ℝ × ℝ)))
  have e1 := congrArg Prod.snd (E.mobVec_turn_inv hh (mobVec M ((0, 1) : ℝ × ℝ)))
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [mobVec, vecDet, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at e0 e1 ⊢
  linear_combination e0 + e1

end EndModel

end Skein.RogerYang.Classical

end
