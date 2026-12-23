import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The tube and the cap of a slice box

In a box with first coordinate across a slice the tube runs round the unit circle of the slice in
cylindrical coordinates, with the radius as real and the height as imaginary part of the disc
coordinate. After surgery the half of the new tube whose angle has positive cosine is read as a
neighbourhood of the segment of heights less than one half on the axis.

## Main definitions

* `Canon.SliceBox.tube`, `Canon.SliceBox.cap`

## Main results

* `Canon.isLocalDiffeomorphAt_of_leftInverse`
* `Canon.SliceBox.isTubeSystem_single`, `Canon.SliceBox.isLocalDiffeomorphAt_cap`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth map of a finite-dimensional space into one of the same dimension which has, near a
point, a smooth left inverse is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {g : F → E} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : ∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ g z)
    (hgf : g ∘ f =ᶠ[𝓝 x] id) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (hf.and ((hf.self_of_nhds.continuousAt.eventually hg).and hgf.eventuallyEq_nhds))
  refine isLocalDiffeomorphAt_of_injOn hUo
    (fun y hy => (hU y hy).1.contMDiffAt.contMDiffWithinAt) (fun y hy z hz e => ?_) (fun y hy => ?_)
    hxU
  · have h1 : g (f y) = y := (hU y hy).2.2.self_of_nhds
    have h2 : g (f z) = z := (hU z hz).2.2.self_of_nhds
    rw [← h1, e, h2]
  · have hfd := (hU y hy).1.differentiableAt (by simp)
    have hgd := (hU y hy).2.1.differentiableAt (by simp)
    have h : (fderiv ℝ g (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp y hgd hfd, (hU y hy).2.2.fderiv_eq, fderiv_id]
    have hinj : Injective (fderiv ℝ f y) := fun a b hab => by
      simpa using (DFunLike.congr_fun h a).symm.trans
        ((congrArg (fderiv ℝ g (f y)) hab).trans (DFunLike.congr_fun h b))
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF
      (f := (fderiv ℝ f y).toLinearMap)).1 hinj⟩

namespace SliceBox

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem finrank_prod_complex : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E3 := by
  simp [Complex.finrank_real_complex]

/-- Cylindrical coordinates about the unit circle of the slice. -/
def cylinder (p : ℝ × ℂ) : E3 :=
  WithLp.toLp 2 ![p.2.im, (1 + p.2.re) * Real.cos (2 * Real.pi * p.1),
    (1 + p.2.re) * Real.sin (2 * Real.pi * p.1)]

/-- The reading of the cap before squeezing. -/
def capCoord (p : ℝ × ℂ) : E3 :=
  WithLp.toLp 2 ![Real.sin (2 * Real.pi * p.1) / 2, Real.cos (2 * Real.pi * p.1) * p.2.re,
    Real.cos (2 * Real.pi * p.1) * p.2.im]

theorem contDiff_cylinder : ContDiff ℝ ∞ cylinder := by
  refine contDiff_euclidean.2 fun i => ?_
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases i
  · simpa [cylinder] using him
  · simp [cylinder]; fun_prop
  · simp [cylinder]; fun_prop

theorem contDiff_capCoord : ContDiff ℝ ∞ capCoord := by
  refine contDiff_euclidean.2 fun i => ?_
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases i <;> simp [capCoord] <;> fun_prop

theorem sq_add_sq_cylinder (p : ℝ × ℂ) :
    cylinder p 1 ^ 2 + cylinder p 2 ^ 2 = (1 + p.2.re) ^ 2 := by
  simp only [cylinder, Matrix.cons_val]
  linear_combination (1 + p.2.re) ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * p.1)

theorem isLocalDiffeomorphAt_cylinder {p : ℝ × ℂ} (hp : -1 < p.2.re) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ cylinder p := by
  let rot : ℂ := Complex.exp (-((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I)
  let g : E3 → ℝ × ℂ := fun y =>
    (p.1 + (Complex.log (((y 1 : ℂ) + (y 2 : ℂ) * Complex.I) * rot)).im / (2 * Real.pi),
      ((√(y 1 ^ 2 + y 2 ^ 2) - 1 : ℝ) : ℂ) + (y 0 : ℂ) * Complex.I)
  have hrot : ∀ q : ℝ × ℂ, (((cylinder q 1 : ℝ) : ℂ) + (cylinder q 2 : ℂ) * Complex.I) * rot =
      ((1 + q.2.re : ℝ) : ℂ) * (Complex.cos ((2 * Real.pi * (q.1 - p.1) : ℝ)) +
        Complex.sin ((2 * Real.pi * (q.1 - p.1) : ℝ)) * Complex.I) := fun q => by
    rw [← Complex.exp_mul_I]
    simp only [cylinder, Matrix.cons_val, rot]
    push_cast
    rw [show (1 + (q.2.re : ℂ)) * Complex.cos (2 * ↑Real.pi * ↑q.1) +
        (1 + (q.2.re : ℂ)) * Complex.sin (2 * ↑Real.pi * ↑q.1) * Complex.I =
      (1 + (q.2.re : ℂ)) * (Complex.cos (2 * ↑Real.pi * ↑q.1) +
        Complex.sin (2 * ↑Real.pi * ↑q.1) * Complex.I) by ring, ← Complex.exp_mul_I, mul_assoc,
      ← Complex.exp_add]
    congr 2
    ring
  refine isLocalDiffeomorphAt_of_leftInverse finrank_prod_complex
    (.of_forall fun q => contDiff_cylinder.contDiffAt) (g := g) ?_ ?_
  · have hw : ((cylinder p 1 : ℂ) + (cylinder p 2 : ℂ) * Complex.I) * rot ∈ Complex.slitPlane := by
      rw [hrot]
      refine Complex.mem_slitPlane_iff.2 (.inl ?_)
      simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero,
        zero_mul, add_zero, mul_one, Complex.ofReal_re]
      linarith
    have hopen : ∀ᶠ y in 𝓝 (cylinder p),
        ((y 1 : ℂ) + (y 2 : ℂ) * Complex.I) * rot ∈ Complex.slitPlane ∧
          0 < y 1 ^ 2 + y 2 ^ 2 := by
      refine ((by fun_prop : Continuous fun y : E3 => ((y 1 : ℂ) + (y 2 : ℂ) * Complex.I) *
        rot).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hw)).and
        ((by fun_prop : Continuous fun y : E3 => y 1 ^ 2 + y 2 ^ 2).continuousAt.eventually
          (isOpen_Ioi.mem_nhds ?_))
      simp only [mem_Ioi]
      rw [sq_add_sq_cylinder]
      exact pow_pos (by linarith) 2
    filter_upwards [hopen] with y ⟨hy, hy'⟩
    have hc : ∀ i, ContDiffAt ℝ ∞ (fun z : E3 => ((z i : ℝ) : ℂ)) y := fun i =>
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun z : E3 => z i)).contDiffAt
    refine (contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp y
      (((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp y
        (((hc 1).add ((hc 2).mul contDiffAt_const)).mul contDiffAt_const))).div_const _)).prodMk
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y
        ((ContDiffAt.sqrt (f := fun z : E3 => z 1 ^ 2 + z 2 ^ 2)
          (ContDiff.contDiffAt (by fun_prop)) hy'.ne').sub contDiffAt_const)).add
          ((hc 0).mul contDiffAt_const))
  · filter_upwards [(isOpen_Ioo.prod (isOpen_Ioi.preimage Complex.continuous_re)).mem_nhds
      (show p ∈ Ioo (p.1 - 1 / 4) (p.1 + 1 / 4) ×ˢ (Complex.re ⁻¹' Ioi (-1)) from
        ⟨⟨by linarith, by linarith⟩, hp⟩)] with q ⟨⟨h1, h2⟩, h3⟩
    have h3' : 0 < 1 + q.2.re := by linarith [show (-1 : ℝ) < q.2.re from h3]
    have hpi := Real.pi_pos
    refine Prod.ext ?_ ?_
    · show p.1 + (Complex.log _).im / _ = q.1
      rw [hrot, Complex.log_im, Complex.arg_mul_cos_add_sin_mul_I h3' ⟨by nlinarith, by nlinarith⟩]
      field_simp
      ring
    · show ((√(cylinder q 1 ^ 2 + cylinder q 2 ^ 2) - 1 : ℝ) : ℂ) + (cylinder q 0 : ℂ) * Complex.I =
        q.2
      rw [sq_add_sq_cylinder, Real.sqrt_sq h3'.le]
      simp [cylinder]

theorem isLocalDiffeomorphAt_capCoord {p : ℝ × ℂ} (hp : 0 < Real.cos (2 * Real.pi * p.1)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ capCoord p := by
  have hpi := Real.pi_pos
  set k : ℝ := ((round p.1 : ℤ) : ℝ)
  have hper : ∀ t, Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - k)) := fun t => by
    rw [show 2 * Real.pi * (t - k) = 2 * Real.pi * t - (round p.1 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have hk : |p.1 - k| < 1 / 4 := by
    by_contra h
    push Not at h
    have hle := abs_sub_round p.1
    rw [hper, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hp
    exact not_le.2 hp (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
  let g : E3 → ℝ × ℂ := fun y => (Real.arcsin (2 * y 0) / (2 * Real.pi) + k,
    (√(1 - (2 * y 0) ^ 2))⁻¹ • ((y 1 : ℂ) + (y 2 : ℂ) * Complex.I))
  refine isLocalDiffeomorphAt_of_leftInverse finrank_prod_complex
    (.of_forall fun q => contDiff_capCoord.contDiffAt) (g := g) ?_ ?_
  · have h0 : (2 * capCoord p 0) ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)
      simp only [capCoord, Matrix.cons_val]
      nlinarith
    filter_upwards [(by fun_prop : Continuous fun y : E3 => (2 * y 0) ^ 2).continuousAt.eventually
      (isOpen_Iio.mem_nhds h0)] with y hy
    have hy' : 0 < 1 - (2 * y 0) ^ 2 := by linarith
    have hc : ∀ i, ContDiffAt ℝ ∞ (fun z : E3 => ((z i : ℝ) : ℂ)) y := fun i =>
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun z : E3 => z i)).contDiffAt
    refine ((((Real.contDiffAt_arcsin (fun e => ?_) (fun e => ?_)).comp y (by fun_prop)).div_const
      _).add contDiffAt_const).prodMk
      (((ContDiffAt.sqrt (f := fun z : E3 => 1 - (2 * z 0) ^ 2)
        (ContDiff.contDiffAt (by fun_prop)) hy'.ne').inv (Real.sqrt_pos.2 hy').ne').smul
        ((hc 1).add ((hc 2).mul contDiffAt_const)))
    all_goals rw [e] at hy'; norm_num at hy'
  · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℂ => |q.1 - k|)
      continuous_const).mem_nhds (show p ∈ {q : ℝ × ℂ | |q.1 - k| < 1 / 4} from hk)] with q hq
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    have hs : Real.sin (2 * Real.pi * q.1) = Real.sin (2 * Real.pi * (q.1 - k)) := by
      rw [show 2 * Real.pi * (q.1 - k) = 2 * Real.pi * q.1 - (round p.1 : ℤ) * (2 * Real.pi) by ring,
        Real.sin_sub_int_mul_two_pi]
    have hc : 0 < Real.cos (2 * Real.pi * q.1) := by
      rw [hper]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have he : 2 * capCoord q 0 = Real.sin (2 * Real.pi * q.1) := by
      simp [capCoord]
      ring
    refine Prod.ext ?_ ?_
    · show Real.arcsin (2 * capCoord q 0) / _ + k = q.1
      rw [he, hs, Real.arcsin_sin (by nlinarith) (by nlinarith)]
      field_simp
      ring
    · show (√(1 - (2 * capCoord q 0) ^ 2))⁻¹ • _ = q.2
      rw [he, ← Real.cos_sq', Real.sqrt_sq hc.le]
      simp only [capCoord, Matrix.cons_val]
      generalize Real.cos (2 * Real.pi * q.1) = r at hc ⊢
      apply Complex.ext <;> simp <;> field_simp

/-- The tube round the slice. -/
def tube (p : ℝ × ℂ) : E3 :=
  cylinder (p.1, squeeze (1 / 2) p.2)

/-- The reading of the cap. -/
def cap (p : ℝ × ℂ) : E3 :=
  capCoord (p.1, squeeze (1 / 2) p.2)

theorem squeeze_re_abs_lt (w : ℂ) :
    |(squeeze (1 / 2) w).re| < 1 / 2 ∧ |(squeeze (1 / 2) w).im| < 1 / 2 :=
  have h := norm_squeeze_lt (δ := 1 / 2) (by norm_num) w
  ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

/-- The tube round the slice is a system of one tube. -/
theorem isTubeSystem_single : IsTubeSystem fun _ : Fin 1 => tube where
  isLocalDiffeomorph _ p := (isLocalDiffeomorphAt_squeeze (δ := 1 / 2) (by norm_num) p).comp _ _
    (isLocalDiffeomorphAt_cylinder (by
      have := (abs_lt.1 (squeeze_re_abs_lt p.2).1).1
      show -1 < (squeeze (1 / 2) p.2).re
      linarith))
  periodic _ t z := by
    show cylinder _ = cylinder _
    simp [cylinder, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  eq_imp i j p q h := by
    set v := squeeze (1 / 2) p.2
    set w := squeeze (1 / 2) q.2
    change cylinder (p.1, v) = cylinder (q.1, w) at h
    have hv : 0 < 1 + v.re := by linarith [(abs_lt.1 (squeeze_re_abs_lt p.2).1).1]
    have hw : 0 < 1 + w.re := by linarith [(abs_lt.1 (squeeze_re_abs_lt q.2).1).1]
    have h0 := congrArg (fun y : E3 => y 0) h
    have h1 := congrArg (fun y : E3 => y 1) h
    have h2 := congrArg (fun y : E3 => y 2) h
    have hr : 1 + v.re = 1 + w.re := by
      have e : (cylinder (p.1, v) 1 ^ 2 + cylinder (p.1, v) 2 ^ 2) =
          cylinder (q.1, w) 1 ^ 2 + cylinder (q.1, w) 2 ^ 2 := by rw [h]
      rw [sq_add_sq_cylinder, sq_add_sq_cylinder] at e
      exact (sq_eq_sq₀ hv.le hw.le).1 e
    simp [cylinder] at h0 h1 h2
    rw [← hr] at h1 h2
    have hc := mul_left_cancel₀ hv.ne' h1
    have hs := mul_left_cancel₀ hv.ne' h2
    refine ⟨Subsingleton.elim i j, squeeze_injective (Complex.ext (by linarith) h0),
      ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs.symm)
    refine ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') ?_⟩
    linear_combination hk

theorem isLocalDiffeomorphAt_cap {p : ℝ × ℂ} (hp : 0 < Real.cos (2 * Real.pi * p.1)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ cap p :=
  (isLocalDiffeomorphAt_squeeze (δ := 1 / 2) (by norm_num) p).comp _ _
    (isLocalDiffeomorphAt_capCoord hp)

theorem cap_periodic (t : ℝ) (z : ℂ) : cap (t + 1, z) = cap (t, z) := by
  simp [cap, capCoord, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem exists_int_of_cap_eq {s t : ℝ} (hs : 0 < Real.cos (2 * Real.pi * s))
    (ht : 0 < Real.cos (2 * Real.pi * t)) (h : cap (s, 0) = cap (t, 0)) :
    ∃ k : ℤ, t = s + k := by
  have h0 : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * s) := by
    have := congrArg (fun y : E3 => y 0) h
    simp [cap, capCoord] at this
    linarith
  have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * s) := by
    refine (sq_eq_sq₀ ht.le hs.le).1 ?_
    rw [Real.cos_sq', Real.cos_sq', h0]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc h0)
  refine ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') ?_⟩
  linear_combination hk

/-- A point of the axis at height less than one half is read from the cap. -/
theorem exists_cap_eq {y : E3} (h1 : y 1 = 0) (h2 : y 2 = 0) (h0 : |y 0| < 1 / 2) :
    ∃ t, 0 < Real.cos (2 * Real.pi * t) ∧ cap (t, 0) = y := by
  obtain ⟨hl, hu⟩ := abs_lt.1 h0
  refine ⟨Real.arcsin (2 * y 0) / (2 * Real.pi), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.cos_arcsin, Real.sqrt_pos]
    nlinarith
  · ext i
    fin_cases i <;> simp [cap, capCoord, squeeze_zero, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      Real.sin_arcsin (by linarith : -1 ≤ 2 * y 0) (by linarith : 2 * y 0 ≤ 1), h1, h2]

end SliceBox

end Canon
