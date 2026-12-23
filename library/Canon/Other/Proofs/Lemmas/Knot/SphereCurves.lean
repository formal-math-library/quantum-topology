import Canon.Other.Proofs.Lemmas.Analysis.TurnAngle
import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Curves on the round sphere and their lifts to its thickening

The equator and Viviani's figure-eight curve, with what is needed to make links of them in the
thickened sphere and to read off the sign of the crossing of the second.
-/

noncomputable section

open Module Set Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.SphereCurves

/-- The round sphere with its standard orientation. -/
@[reducible]
def sphere₂ : ClosedOrientedManifold 2 :=
  haveI : CompactSpace (UnitSphere 2) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  { carrier := UnitSphere 2, orientation := ManifoldOrientation.sphere 2 }

/-- The lift of a curve on the sphere to given heights. -/
def lift (g : ℝ → EuclideanSpace ℝ (Fin 3)) (hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : ℝ → ℝ) (hh : ∀ t, h t ∈ Ioo (0 : ℝ) 1) (t : ℝ) : sphere₂.carrier × openUnitInterval :=
  (⟨g t, hg t⟩, ⟨h t, hh t⟩)

theorem contMDiff_lift {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {h : ℝ → ℝ}
    {hh : ∀ t, h t ∈ Ioo (0 : ℝ) 1} (cg : ContDiff ℝ ∞ g) (ch : ContDiff ℝ ∞ h) :
    ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (lift g hg h hh) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.prodMk (cg.contMDiff.codRestrict_sphere (n := 2) hg)
    (Skein.contMDiff_iff_val.2 ch.contMDiff)

/-- The velocity of the projection of a lifted curve, pushed into space, is the derivative. -/
theorem incl_velocity {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (cg : ContDiff ℝ ∞ g) (t : ℝ) :
    sphereIncl (⟨g t, hg t⟩ : UnitSphere 2)
        (curveVelocity (𝓡 2) (fun u => (⟨g u, hg u⟩ : UnitSphere 2)) t) = deriv g t := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun u => (⟨g u, hg u⟩ : UnitSphere 2)) :=
    cg.contMDiff.codRestrict_sphere (n := 2) hg
  have h2 : ContMDiff (𝓡 2) (𝓡 3) 1
      (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  have h3 := mfderiv_comp t ((h2 _).mdifferentiableAt one_ne_zero)
    ((h1 t).mdifferentiableAt (by simp))
  have h4 : mfderiv 𝓘(ℝ) (𝓡 3) g t (1 : ℝ) = deriv g t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := g) (x := t)
  exact (DFunLike.congr_fun h3 (1 : ℝ)).symm.trans h4

theorem velocity_fst_ne {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (cg : ContDiff ℝ ∞ g) {t : ℝ}
    (hd : deriv g t ≠ 0) :
    curveVelocity (𝓡 2) (fun u => (⟨g u, hg u⟩ : UnitSphere 2)) t ≠ 0 := fun h0 => by
  have := incl_velocity hg cg t
  rw [h0] at this
  exact hd (this.symm.trans (map_zero _))

theorem velocity_lift_ne {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {h : ℝ → ℝ}
    {hh : ∀ t, h t ∈ Ioo (0 : ℝ) 1} (cg : ContDiff ℝ ∞ g) {t : ℝ}
    (hl : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (lift g hg h hh) t)
    (hd : deriv g t ≠ 0) : curveVelocity ((𝓡 2).prod 𝓘(ℝ)) (lift g hg h hh) t ≠ 0 := fun h0 => by
  refine velocity_fst_ne (hg := hg) cg hd ?_
  have h2 := mfderiv_comp t
    (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ)) (n := (1 : ℕ∞ω)) |>.mdifferentiableAt one_ne_zero) hl
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  exact (congrArg _ h0).trans (ContinuousLinearMap.map_zero _)

/-- The equator, run eastwards. -/
def equatorCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]

/-- Viviani's figure-eight curve. -/
def vivianiCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t) ^ 2, Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t),
    Real.sin (2 * Real.pi * t)]

theorem contDiff_equatorCurve : ContDiff ℝ ∞ equatorCurve :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [equatorCurve] <;> fun_prop

theorem contDiff_vivianiCurve : ContDiff ℝ ∞ vivianiCurve :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [vivianiCurve] <;> fun_prop

theorem deriv_coord {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) (t : ℝ)
    (j : Fin 3) : deriv g t j = deriv (fun u => g u j) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((hg.differentiable (by simp)) t).hasDerivAt).deriv.symm

theorem deriv_equatorCurve (t : ℝ) : deriv equatorCurve t =
    !₂[-(2 * Real.pi * Real.sin (2 * Real.pi * t)), 2 * Real.pi * Real.cos (2 * Real.pi * t),
      0] := by
  ext j
  rw [deriv_coord contDiff_equatorCurve]
  fin_cases j <;>
    simp [equatorCurve, (hasDerivAt_two_pi_mul t).cos.deriv, (hasDerivAt_two_pi_mul t).sin.deriv]
      <;> ring

theorem deriv_vivianiCurve (t : ℝ) : deriv vivianiCurve t =
    !₂[-(4 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)),
      2 * Real.pi * (Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] := by
  ext j
  rw [deriv_coord contDiff_vivianiCurve]
  fin_cases j <;>
    simp [vivianiCurve, (hasDerivAt_two_pi_mul t).sin.deriv,
      ((hasDerivAt_two_pi_mul t).cos.fun_pow 2).deriv,
      ((hasDerivAt_two_pi_mul t).sin.fun_mul (hasDerivAt_two_pi_mul t).cos).deriv] <;> ring

theorem equatorCurve_mem (t : ℝ) :
    equatorCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, equatorCurve]

theorem vivianiCurve_mem (t : ℝ) :
    vivianiCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_three, vivianiCurve]
  linear_combination (Real.cos (2 * Real.pi * t) ^ 2 + 1) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)

theorem deriv_equatorCurve_ne (t : ℝ) : deriv equatorCurve t ≠ 0 := fun h => by
  rw [deriv_equatorCurve] at h
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simp [Real.pi_ne_zero] at e0 e1
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp [e0, e1] at this

theorem deriv_vivianiCurve_ne (t : ℝ) : deriv vivianiCurve t ≠ 0 := fun h => by
  rw [deriv_vivianiCurve] at h
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [Real.pi_ne_zero] at e1 e2
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [e2] at e1 this
  nlinarith

theorem eq_of_int {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ∃ k : ℤ, t = s + k) : s = t := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  have k1 : (k : ℝ) < 1 := by linarith
  have k2 : (-1 : ℝ) < k := by linarith
  have : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast k1
    have a2 : -1 < k := by exact_mod_cast k2
    omega
  simp [this]

/-- The crossing of Viviani's curve is at the parameters `0` and `1/2` alone. -/
theorem viviani_shadow_eq {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : vivianiCurve s = vivianiCurve t) (hne : s ≠ t) :
    (s = 0 ∧ t = 1 / 2) ∨ (s = 1 / 2 ∧ t = 0) := by
  have h1 : Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s) =
      Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) := by
    simpa [vivianiCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    simpa [vivianiCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have key : ∀ u ∈ Ico (0 : ℝ) 1, Real.sin (2 * Real.pi * u) = 0 → u = 0 ∨ u = 1 / 2 := by
    intro u hu h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    have hn' : (n : ℝ) = 2 * u :=
      mul_right_cancel₀ Real.pi_ne_zero (hn.trans (by ring))
    obtain ⟨u0, u1⟩ := hu
    have n0 : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
    have n2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
    interval_cases n
    · left; simp at hn'; linarith
    · right; simp at hn'; linarith
  rcases eq_or_ne (Real.sin (2 * Real.pi * s)) 0 with h0 | h0
  · rcases key s hs h0 with rfl | rfl <;> rcases key t ht (h2 ▸ h0) with rfl | rfl <;> simp_all
  · rw [← h2] at h1
    exact absurd (eq_of_int hs ht (exists_int_of_cos_sin (mul_left_cancel₀ h0 h1) h2)) hne

theorem vivianiCurve_crossing : vivianiCurve 0 = vivianiCurve (1 / 2) := by
  have e : 2 * Real.pi * 2⁻¹ = Real.pi := by ring
  ext j; fin_cases j <;> simp [vivianiCurve, e]

/-- The equator at half speed, which closes up only after two periods. -/
def halfEquator : ℝ → sphere₂.carrier × openUnitInterval :=
  lift (fun t => equatorCurve (t / 2)) (fun _ => equatorCurve_mem _) (fun _ => 1 / 2)
    fun _ => by norm_num

/-- The equator at half speed is smooth, regular and injective modulo one, but not of period
one. -/
theorem halfEquator_regular :
    ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ halfEquator ∧
      (∀ t, curveVelocity ((𝓡 2).prod 𝓘(ℝ)) halfEquator t ≠ 0) ∧
      (∀ s t, halfEquator s = halfEquator t → ∃ k : ℤ, t = s + k) ∧
      halfEquator 1 ≠ halfEquator 0 := by
  have cg : ContDiff ℝ ∞ fun t : ℝ => equatorCurve (t / 2) :=
    contDiff_equatorCurve.comp (contDiff_id.div_const 2)
  have hl := contMDiff_lift (hg := fun _ => equatorCurve_mem _) (h := fun _ => (1 : ℝ) / 2)
    (hh := fun _ => by norm_num) cg contDiff_const
  refine ⟨hl, fun t => velocity_lift_ne cg ((hl t).mdifferentiableAt (by simp)) ?_,
    fun s t h => ?_, fun h => ?_⟩
  · rw [show deriv (fun t => equatorCurve (t / 2)) t = (1 / 2 : ℝ) • deriv equatorCurve (t / 2)
      from ((contDiff_equatorCurve.differentiable (by simp) _).hasDerivAt.scomp t
        ((hasDerivAt_id' t).div_const 2)).deriv]
    exact smul_ne_zero (by norm_num) (deriv_equatorCurve_ne _)
  · have h' : equatorCurve (s / 2) = equatorCurve (t / 2) :=
      congrArg (fun p : sphere₂.carrier × openUnitInterval => (p.1 : EuclideanSpace ℝ (Fin 3))) h
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin
      (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h')
      (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h')
    exact ⟨2 * k, by push_cast; linarith⟩
  · have := congrArg (fun p : sphere₂.carrier × openUnitInterval =>
      (p.1 : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [halfEquator, lift, equatorCurve, show 2 * Real.pi * 2⁻¹ = Real.pi by ring] at this
    norm_num at this

private theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_neg hx)).congr_deriv
      (by rw [abs_of_neg hx]; ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine Filter.Tendsto.congr' ?_ (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero |>.mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp [show t ≠ 0 from ht]
  · exact ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_pos hx)).congr_deriv
      (by rw [abs_of_pos hx]; ring)

/-- A height along the circle that is once but not twice differentiable. -/
def kinkedHeight (t : ℝ) : ℝ :=
  1 / 2 + Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)| / 4

theorem kinkedHeight_mem (t : ℝ) : kinkedHeight t ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.abs_sin_le_one (2 * Real.pi * t)
  have := abs_le.1 (show |(Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)|)| ≤ 1 by
    rw [abs_mul, abs_abs]; exact mul_le_one₀ h (abs_nonneg _) h)
  constructor <;> simp only [kinkedHeight] <;> linarith

theorem hasDerivAt_kinkedHeight (t : ℝ) : HasDerivAt kinkedHeight
    (|Real.sin (2 * Real.pi * t)| * (Real.cos (2 * Real.pi * t) * Real.pi)) t := by
  exact ((((hasDerivAt_mul_abs _).comp t (hasDerivAt_two_pi_mul t).sin).div_const 4).const_add
    (1 / 2)).congr_deriv (by ring)

/-- The equator at the kinked height. -/
def kinkedEquator : ℝ → sphere₂.carrier × openUnitInterval :=
  lift equatorCurve equatorCurve_mem kinkedHeight kinkedHeight_mem

/-- The equator at the kinked height is regular, of period one and injective modulo one, but not
smooth. -/
theorem kinkedEquator_regular :
    Function.Periodic kinkedEquator 1 ∧
      (∀ t, curveVelocity ((𝓡 2).prod 𝓘(ℝ)) kinkedEquator t ≠ 0) ∧
      (∀ s t, kinkedEquator s = kinkedEquator t → ∃ k : ℤ, t = s + k) ∧
      ¬ ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ kinkedEquator := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun t => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), fun t => ?_, fun s t h => ?_,
    fun hc => ?_⟩
  · ext j; fin_cases j <;>
      simp [kinkedEquator, lift, equatorCurve, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp [kinkedEquator, lift, kinkedHeight, mul_add, Real.sin_add_two_pi]
  · refine velocity_lift_ne contDiff_equatorCurve ?_ (deriv_equatorCurve_ne t)
    refine (((contDiff_equatorCurve.contMDiff.codRestrict_sphere (n := 2) equatorCurve_mem) t
      ).mdifferentiableAt (by simp)).prodMk ?_
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 kinkedHeight := (contDiff_one_iff_deriv.2
      ⟨fun u => (hasDerivAt_kinkedHeight u).differentiableAt, by
        rw [funext fun u => (hasDerivAt_kinkedHeight u).deriv]
        fun_prop⟩).contMDiff
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (fun u => (⟨kinkedHeight u, kinkedHeight_mem u⟩ : openUnitInterval)) Set.univ t).1
      ((h1 t).mdifferentiableAt one_ne_zero)
  · have h' : equatorCurve s = equatorCurve t :=
      congrArg (fun p : sphere₂.carrier × openUnitInterval => (p.1 : EuclideanSpace ℝ (Fin 3))) h
    exact exists_int_of_cos_sin
      (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h')
      (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h')
  · have h1 : ContDiff ℝ ∞ kinkedHeight :=
      ((contMDiff_subtype_val.comp contMDiff_snd).comp hc).contDiff
    have h2 : DifferentiableAt ℝ
        (fun t => |Real.sin (2 * Real.pi * t)| * (Real.cos (2 * Real.pi * t) * Real.pi)) 0 := by
      rw [← funext fun u => (hasDerivAt_kinkedHeight u).deriv]
      exact (contDiff_infty_iff_deriv.1 h1).2.differentiable (by simp) 0
    have h3 : DifferentiableAt ℝ (fun u : ℝ => Real.arcsin u / (2 * Real.pi)) 0 :=
      (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩).div_const _
    have h4 := DifferentiableAt.comp (0 : ℝ) (by simpa using h2) h3
    have hc' : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (1 - u ^ 2) * Real.pi) 0 :=
      (DifferentiableAt.sqrt (by fun_prop) (by norm_num)).mul_const _
    refine not_differentiableAt_abs_zero ((h4.div hc' (by simp)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    have e : 2 * Real.pi * (Real.arcsin u / (2 * Real.pi)) = Real.arcsin u := by field_simp
    have hpos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 (by nlinarith [hu.1, hu.2])
    simp only [Pi.div_apply, Function.comp_apply, e, Real.sin_arcsin hu.1.le hu.2.le,
      Real.cos_arcsin]
    field_simp

/-- A frame at a point of the sphere is positive exactly when the point and the two tangent
vectors in space have positive determinant. -/
theorem isPositiveFrame_sphere (x : UnitSphere 2) (u v : EuclideanSpace ℝ (Fin 2))
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : sphereIncl x u = a) (hb : sphereIncl x v = b) :
    IsPositiveFrame ((ManifoldOrientation.sphere 2).orient x)
        (fun k => ![u, v] (Fin.cast finrank_euclideanSpace_fin k)) ↔
      0 < (Matrix.of ![(x : EuclideanSpace ℝ (Fin 3)).ofLp, a.ofLp, b.ofLp]).det := by
  rw [show (ManifoldOrientation.sphere 2).orient x = sphereTangentOrientation x from rfl,
    isPositiveFrame_sphereTangentOrientation_two]
  simp [ha, hb]

/-- Viviani's curve as a map into the thickened sphere, at height `1/2 + cos θ / 4`. -/
def vivianiLift : ℝ → sphere₂.carrier × openUnitInterval :=
  lift vivianiCurve vivianiCurve_mem (fun t => 1 / 2 + Real.cos (2 * Real.pi * t) / 4) fun t => by
    have := Real.abs_cos_le_one (2 * Real.pi * t)
    rw [abs_le] at this
    constructor <;> linarith

/-- The lifted Viviani curve is regular, of period one and injective modulo one. -/
theorem vivianiLift_regular :
    Function.Periodic vivianiLift 1 ∧
      (∀ t, curveVelocity ((𝓡 2).prod 𝓘(ℝ)) vivianiLift t ≠ 0) ∧
      ∀ s t, vivianiLift s = vivianiLift t → ∃ k : ℤ, t = s + k := by
  refine ⟨fun t => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), fun t => ?_, fun s t h => ?_⟩
  · ext j; fin_cases j <;> simp [vivianiLift, lift, vivianiCurve, mul_add, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · simp [vivianiLift, lift, mul_add, Real.cos_add_two_pi]
  · exact velocity_lift_ne contDiff_vivianiCurve
      ((contMDiff_lift contDiff_vivianiCurve (by fun_prop) t).mdifferentiableAt (by simp))
      (deriv_vivianiCurve_ne t)
  · have h1 := congrArg (fun p : sphere₂.carrier × openUnitInterval =>
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2) h
    have h2 := congrArg (fun p : sphere₂.carrier × openUnitInterval => (p.2 : ℝ)) h
    simp only [vivianiLift, lift, vivianiCurve] at h1 h2
    simp at h1 h2
    exact exists_int_of_cos_sin h2 h1

/-- The velocity of the projection of Viviani's curve. -/
def vivianiVelocity (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  curveVelocity (𝓡 2) (fun u => (vivianiLift u).1) t

/-- The later branch of Viviani's curve followed by the earlier is a positive frame at the
crossing, the earlier followed by the later a negative one. -/
theorem vivianiVelocity_frames :
    IsPositiveFrame (sphere₂.orientation.orient (vivianiLift (1 / 2)).1)
        (fun k => ![vivianiVelocity (1 / 2), vivianiVelocity 0]
          (Fin.cast finrank_euclideanSpace_fin k)) ∧
      ¬ IsPositiveFrame (sphere₂.orientation.orient (vivianiLift 0).1)
        (fun k => ![vivianiVelocity 0, vivianiVelocity (1 / 2)]
          (Fin.cast finrank_euclideanSpace_fin k)) := by
  have hx : (⟨vivianiCurve (1 / 2), vivianiCurve_mem (1 / 2)⟩ : UnitSphere 2) =
      ⟨vivianiCurve 0, vivianiCurve_mem 0⟩ := Subtype.ext vivianiCurve_crossing.symm
  have e0 : sphereIncl (⟨vivianiCurve 0, vivianiCurve_mem 0⟩ : UnitSphere 2)
      (vivianiVelocity 0) = deriv vivianiCurve 0 :=
    incl_velocity vivianiCurve_mem contDiff_vivianiCurve 0
  have e1 : sphereIncl (⟨vivianiCurve 0, vivianiCurve_mem 0⟩ : UnitSphere 2)
      (vivianiVelocity (1 / 2)) = deriv vivianiCurve (1 / 2) :=
    hx ▸ incl_velocity vivianiCurve_mem contDiff_vivianiCurve (1 / 2)
  rw [show (vivianiLift (1 / 2)).1 = (⟨vivianiCurve 0, vivianiCurve_mem 0⟩ : UnitSphere 2) from hx,
    show (vivianiLift 0).1 = (⟨vivianiCurve 0, vivianiCurve_mem 0⟩ : UnitSphere 2) from rfl]
  refine ⟨(isPositiveFrame_sphere _ _ _ e1 e0).2 ?_,
    fun h => absurd ((isPositiveFrame_sphere _ _ _ e0 e1).1 h) (not_lt.2 ?_)⟩
  all_goals
    rw [deriv_vivianiCurve, deriv_vivianiCurve, Matrix.det_fin_three,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp [vivianiCurve] <;> positivity

/-- The great circle through `(1, 0, 0)` turned by the angle `π s` about that axis. -/
def turned (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * s),
    Real.sin (2 * Real.pi * t) * Real.sin (Real.pi * s)]

theorem turned_mem (s t : ℝ) : turned s t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_three, turned]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t) +
    Real.sin (2 * Real.pi * t) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * s)

theorem contDiff_turned (s : ℝ) : ContDiff ℝ ∞ (turned s) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [turned] <;> fun_prop

theorem deriv_turned_ne (s t : ℝ) : deriv (turned s) t ≠ 0 := fun h => by
  have d : ∀ j, deriv (fun u => turned s u j) t = 0 := fun j => by
    rw [← deriv_coord (contDiff_turned s), h]; rfl
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  simp [turned, (hasDerivAt_two_pi_mul t).cos.deriv,
    (hasDerivAt_two_pi_mul t).sin.deriv, (hasDerivAt_two_pi_mul t).sin.differentiableAt,
    Real.pi_ne_zero] at d0 d1 d2
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * s)
  rcases d1 with d1 | d1
  · simp [d0, d1] at h1
  · rcases d2 with d2 | d2
    · simp [d0, d2] at h1
    · simp [d1, d2] at h2

theorem turned_injective_mod {s a b : ℝ} (e : turned s a = turned s b) : ∃ k : ℤ, b = a + k := by
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp only [turned] at e0 e1 e2
  simp at e0 e1 e2
  refine exists_int_of_cos_sin e0 ?_
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * s)
  rcases e1 with e1 | e1
  · exact e1
  · rcases e2 with e2 | e2
    · exact e2
    · simp [e1, e2] at h2

/-- A closed curve on the sphere lifted to a constant height is smooth, of period one, regular
and injective modulo one. -/
theorem constLift_regular {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ t, g t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (c : ℝ)
    {hh : ∀ _t : ℝ, c ∈ Ioo (0 : ℝ) 1} (cg : ContDiff ℝ ∞ g) (pg : Function.Periodic g 1)
    (hd : ∀ t, deriv g t ≠ 0) (hinj : ∀ s t, g s = g t → ∃ k : ℤ, t = s + k) :
    ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (lift g hg (fun _ => c) hh) ∧
      Function.Periodic (lift g hg (fun _ => c) hh) 1 ∧
      (∀ t, curveVelocity ((𝓡 2).prod 𝓘(ℝ)) (lift g hg (fun _ => c) hh) t ≠ 0) ∧
      ∀ s t, lift g hg (fun _ => c) hh s = lift g hg (fun _ => c) hh t → ∃ k : ℤ, t = s + k :=
  ⟨contMDiff_lift cg contDiff_const, fun t => Prod.ext (Subtype.ext (pg t)) rfl,
    fun t => velocity_lift_ne cg ((contMDiff_lift cg contDiff_const t).mdifferentiableAt (by simp))
      (hd t),
    fun s t e => hinj s t (congrArg
      (fun p : sphere₂.carrier × openUnitInterval => (p.1 : EuclideanSpace ℝ (Fin 3))) e)⟩

theorem periodic_equatorCurve : Function.Periodic equatorCurve 1 := fun t => by
  ext j; fin_cases j <;>
    simp [equatorCurve, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem equatorCurve_injective_mod {s t : ℝ} (h : equatorCurve s = equatorCurve t) :
    ∃ k : ℤ, t = s + k :=
  exists_int_of_cos_sin
    (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (by simpa [equatorCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h)

theorem periodic_turned (s : ℝ) : Function.Periodic (turned s) 1 := fun t => by
  ext j; fin_cases j <;> simp [turned, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

end Canon.SphereCurves

end
