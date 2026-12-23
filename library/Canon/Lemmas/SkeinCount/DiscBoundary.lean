/-
The class and the framed boundary of the disc on the flat brane.
-/
import Canon.Lemmas.SkeinCount.Cylinder.DiscCurve
import Canon.Lemmas.SkeinCount.DiscClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Class and boundary of the disc

The class of the disc and the band `(cos 2πθ, sin 2πθ, t)` about its boundary.
-/

noncomputable section

open Set Metric Filter Topology AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

theorem mapsTo_track :
    MapsTo (fun p : Surface => (discMap p, (0 : ℝ))) ((𝓡∂ 2).boundary Surface)
      (track Flat.brane.map) :=
  fun _ hp => ⟨_, (discMap_boundary hp).symm⟩

/-- The class of the disc. -/
def discRelativeClass : Flat.brane.RelativeClass :=
  (relativeHomology.map ℤ
    (⟨fun p => (discMap p, 0), contMDiff_discMap.continuous.prodMk continuous_const⟩ :
      C(Surface, (Fin 3 → ℂ) × ℝ)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    mapsTo_track 2).hom fundamentalClass

theorem hasClass : curve.HasClass Flat.brane 0 discRelativeClass :=
  ⟨fundamentalClass, mapsTo_track,
    fun φ h₀ hc hi hm hh => fundamentalClass_restrict φ h₀ hc hi hm hh, rfl⟩

/-- The band about the boundary. -/
def band (_ : Fin 1) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * q.1), Real.sin (2 * Real.pi * q.1), q.2]

theorem contDiff_band (i : Fin 1) : ContDiff ℝ ∞ (band i) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  · exact contDiff_snd

theorem mfderiv_band (i : Fin 1) (s t : ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (band i) (s, t) v =
      WithLp.toLp 2 ![-(2 * Real.pi * Real.sin (2 * Real.pi * s)) * v.1,
        2 * Real.pi * Real.cos (2 * Real.pi * s) * v.1, v.2] := by
  rw [mfderiv_eq_fderiv]
  refine PiLp.ext fun k => ?_
  have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (s, t)
    ((contDiff_band i).differentiable (by norm_num) (s, t)).hasFDerivAt
  have hs : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
    (hasFDerivAt_fst (p := ((s, t) : ℝ × ℝ))).const_mul (2 * Real.pi)
  have key : ∀ {g : ℝ × ℝ →L[ℝ] ℝ}, HasFDerivAt (fun q => band i q k) g (s, t) →
      fderiv ℝ (band i) (s, t) v k = g v := fun hg => DFunLike.congr_fun (hk.unique hg) v
  fin_cases k
  · refine (key hs.cos).trans ?_
    simp
    ring
  · refine (key hs.sin).trans ?_
    simp
    ring
  · exact key hasFDerivAt_snd

theorem isBandFamily : Skein.IsBandFamily (𝓡 3) band := by
  refine ⟨fun i => (contDiff_band i).contMDiff, fun i s t => ?_, fun i s t _ v w h => ?_,
    fun i j s t s' t' _ _ h => ⟨Subsingleton.elim _ _, ?_⟩,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · simp [band, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have h' := (mfderiv_band i s t v).symm.trans (h.trans (mfderiv_band i s t w))
    have h0 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 := congrFun (congrArg WithLp.ofLp h') 1
    have h2 := congrFun (congrArg WithLp.ofLp h') 2
    simp at h0 h1 h2
    refine Prod.ext ?_ h2
    have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rcases h0 with h | h
    · exact h
    rcases h1 with h' | h'
    · exact h'
    · rw [h, h'] at hs
      norm_num at hs
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp [band] at h0 h1 h2
    refine ⟨h2, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0 h1)
    refine ⟨-k, ?_⟩
    push_cast
    nlinarith [Real.pi_pos]

/-- The boundary circle. -/
def circleCurve (θ : ℝ) : Surface :=
  ⟨Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I),
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩

theorem val_circleCurve (θ : ℝ) :
    val (circleCurve θ) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := rfl

theorem circleCurve_mem_boundary (θ : ℝ) : circleCurve θ ∈ (𝓡∂ 2).boundary Surface :=
  (mem_boundary_iff _).2 (Complex.norm_exp_ofReal_mul_I _)

theorem contMDiff_circleCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ circleCurve := by
  intro θ
  have hval : ContDiff ℝ ∞ fun t : ℝ => val (circleCurve t) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  refine contMDiffAt_iff.2 ⟨(Continuous.subtype_mk hval.continuous _).continuousAt, ?_⟩
  set b := index (circleCurve θ)
  have hne : centre b - val (circleCurve θ) ≠ 0 := sub_ne_zero.2 (val_ne_centre _).symm
  have hg : ContDiffAt ℝ ∞ (fun t => planeEquiv.symm (cayley b (val (circleCurve t)))) θ := by
    refine planeEquiv.symm.contDiff.contDiffAt.comp θ ?_
    unfold cayley
    exact ((contDiffAt_const.mul (contDiffAt_const.add hval.contDiffAt)).mul
      ((contDiffAt_const.sub hval.contDiffAt).inv hne))
  refine hg.contDiffWithinAt.congr (fun t _ => ?_) ?_ <;>
  · simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      chartAt_eq]
    refine (planeEquiv.eq_symm_apply).2 ?_
    exact (planeEquiv_apply _).trans ((planeCoord_apply _).trans (toComplex_chart b _))

theorem boundarySpeed_circleCurve (θ : ℝ) :
    0 < BorderedRiemannSurface.boundarySpeed circleCurve univ θ := by
  set b := index (circleCurve θ) with hb
  set z := val (circleCurve θ) with hzdef
  have hne : centre b - z ≠ 0 := sub_ne_zero.2 (val_ne_centre _).symm
  have hre : (fun u => (chartAt (EuclideanHalfSpace 2) (circleCurve θ) (circleCurve u)).val 1) =
      fun u : ℝ => (cayley b (val (circleCurve u))).re := by
    funext u
    rw [chartAt_eq, ← toComplex_chart]
    rfl
  have hv : HasDerivAt (fun u : ℝ => val (circleCurve u))
      (z * ((2 * Real.pi : ℝ) * Complex.I)) θ := by
    have h := ((((hasDerivAt_id θ).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp
    simpa [val_circleCurve, hzdef] using h
  have hc : HasDerivAt (fun u : ℝ => cayley b (val (circleCurve u)))
      (((4 * Real.pi / ‖centre b - z‖ ^ 2 : ℝ) : ℂ)) θ := by
    have h : HasDerivAt (fun w => cayley b w)
        (Complex.I * (2 * centre b) / (centre b - z) ^ 2) z := by
      refine ((((hasDerivAt_id z).const_add (centre b)).const_mul Complex.I).div
        ((hasDerivAt_id z).const_sub (centre b)) hne).congr_deriv ?_
      simp only [id_eq]
      ring
    refine (h.comp θ hv).congr_deriv ?_
    have hs := scale_boundary b (z := z) ((mem_boundary_iff _).1 (circleCurve_mem_boundary θ))
    rw [scale] at hs
    have hc0 := centre_ne_zero b
    have hn : ((‖centre b - z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    have hz0 : z ≠ 0 := fun h => by
      have := (mem_boundary_iff _).1 (circleCurve_mem_boundary θ)
      rw [← hzdef, h, norm_zero] at this
      exact zero_ne_one this
    rw [div_eq_iff (mul_ne_zero two_ne_zero hc0)] at hs
    have hsq : (centre b - z) ^ 2 = -(((‖centre b - z‖ ^ 2 : ℝ) : ℂ) * z * centre b) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      push_cast at hs ⊢
      linear_combination -hs
    rw [hsq, Complex.ofReal_div]
    push_cast at hn ⊢
    field_simp
    linear_combination (-4 * ((‖centre b - z‖ : ℂ))⁻¹ ^ 2) * Complex.I_sq
  show 0 < derivWithin _ univ θ
  have hr : HasDerivAt (fun u => (cayley b (val (circleCurve u))).re) _ θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hc
  rw [derivWithin_univ, hre, hr.deriv]
  show 0 < (((4 * Real.pi / ‖centre b - z‖ ^ 2 : ℝ) : ℂ)).re
  rw [Complex.ofReal_re]
  exact div_pos (by positivity) (pow_pos (norm_pos_iff.2 hne) 2)

theorem circleCurve_add_one (θ : ℝ) : circleCurve (θ + 1) = circleCurve θ :=
  val_injective (by
    rw [val_circleCurve, val_circleCurve, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩)

/-- The circle is run through once. -/
theorem existsUnique_circleCurve {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    ∃! kθ : Fin 1 × ℝ, kθ.2 ∈ Ico 0 1 ∧ circleCurve kθ.2 = p := by
  have hp1 : ‖val p‖ = 1 := (mem_boundary_iff p).1 hp
  obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff _).1 hp1
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨(0, Int.fract (α / (2 * Real.pi))), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    val_injective ?_⟩, ?_⟩
  · rw [val_circleCurve, ← hα, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊α / (2 * Real.pi)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  · rintro ⟨j, θ⟩ ⟨⟨h0, h1⟩, hj⟩
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have he := congrArg val hj
    rw [val_circleCurve, ← hα, Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨n, hn⟩ := he
    have hn' : 2 * Real.pi * θ = α + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hα' : α / (2 * Real.pi) = θ - n := by
      field_simp
      linarith
    show θ = Int.fract (α / (2 * Real.pi))
    rw [hα', Int.fract_sub_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]

theorem isBoundaryBand : curve.IsBoundaryBand Flat.brane.toBraneFamily 0 band := by
  refine ⟨isBandFamily, fun _ => circleCurve, fun _ => ⟨contMDiff_circleCurve, fun θ =>
    ⟨circleCurve_add_one θ, circleCurve_mem_boundary θ, boundarySpeed_circleCurve θ⟩⟩,
    fun _ hp => existsUnique_circleCurve hp, fun k θ => ⟨?_, 1, 0, one_pos, ?_⟩⟩
  · show Flat.real (band k (θ, 0)) = discMap (circleCurve θ)
    rw [discMap_boundary (circleCurve_mem_boundary θ)]
    congr 1
    rw [band, val_circleCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [mfderiv_band, mfderiv_band]
    show _ = (1 : ℝ) • Flat.field + (0 : ℝ) • _
    rw [one_smul, zero_smul, add_zero]
    ext l
    fin_cases l <;> simp [Flat.field]

end SkeinsOnBranes.Disc
