/-
Lemmas only: one bigon of the pushed diagram, its class and its one holomorphic disk.
-/
import Canon.Models.FloerTheory.SuturedOddCount.Lifts
import Canon.Models.FloerTheory.SuturedShellCount.Bigons

/-!
# One bigon and its disk

The crossed bigon in logarithmic coordinates, squeezed to `-cos (Im w) ≤ Re w ≤ 0`, is a bigon
of the pushed diagram from the coordinate `-i π/2` to `i π/2`.  Its class is the only one between
these corners with a holomorphic disk and multiplicity zero outside the closed bigons, and it has
one disk up to translation.

## Main definitions and results

* `FloerTheory.SuturedOddCount.lensClass`: the class.
* `FloerTheory.SuturedOddCount.eq_lensClass_of_holomorphic`: there is no other one.
* `FloerTheory.SuturedOddCount.hasClassMaslovIndex_lensClass_iff`: its index is one.
* `FloerTheory.SuturedOddCount.ncard_unparametrizedModuli_lensClass`: it has one disk.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured.Shell FloerTheory.SuturedShellCount

noncomputable section

namespace FloerTheory.SuturedOddCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The first corner. -/
abbrev fromPoint : SymmetricProductSpace Equator 1 :=
  coordTuple (((-1 * (π / 2) : ℝ) : ℂ) * I)

/-- The second corner. -/
abbrev toPoint : SymmetricProductSpace Equator 1 :=
  coordTuple (((1 * (π / 2) : ℝ) : ℂ) * I)

/-- Positive outside the closed bigons, negative inside. -/
def gap (p : Equator) : ℝ :=
  (logRadius (p : ℂ) - 1) * (logRadius (p : ℂ) - 3 / 2 + cosArg (p : ℂ) ^ 2)

theorem gap_coordPoint (w : ℂ) : gap (coordPoint w) = w.re * (w.re + Real.cos w.im) / 4 := by
  rw [gap, logRadius_coordPoint, cosArg_coordPoint_sq]
  ring

theorem mem_offCurves_of_gap_ne {p : Equator} (h : gap p ≠ 0) :
    p ∈ FloerAnalysis.offCurves lowerFamily upperFamily := by
  rintro (h' | h') <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h' <;> refine h ?_
  · rw [gap, mem_range_equatorCircle.1 hk]
    ring
  · rw [gap, mem_range_upperCircle.1 hk]
    ring

/-- The change from the crossed bigon. -/
def squeeze (p : ℂ) : ℂ := ⟨(p.re - Real.cos p.im) / 2, p.im⟩

theorem continuous_squeeze : Continuous squeeze :=
  (Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
    ((Complex.continuous_re.sub (Real.continuous_cos.comp Complex.continuous_im)).div_const 2)
    Complex.continuous_im) : _)

theorem injective_squeeze : Function.Injective squeeze := fun p q h => by
  have hi : (squeeze p).im = (squeeze q).im := by rw [h]
  have hr : (squeeze p).re = (squeeze q).re := by rw [h]
  simp only [squeeze] at hi hr
  rw [hi] at hr
  exact Complex.ext (by linarith) hi

theorem isOpenMap_squeeze : IsOpenMap squeeze := by
  refine IsOpenMap.of_inverse (f' := fun p : ℂ => ⟨2 * p.re + Real.cos p.im, p.im⟩)
    ?_ (fun p => ?_) fun p => ?_
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
      ((Complex.continuous_re.const_mul 2).add (Real.continuous_cos.comp Complex.continuous_im))
      Complex.continuous_im) : _)
  all_goals apply Complex.ext <;> simp [squeeze] <;> ring

/-- The bigon in the coordinate. -/
def coordLens (z : ℂ) : ℂ := squeeze (planeShape z)

theorem continuousOn_coordLens : ContinuousOn coordLens (closedBall 0 1) :=
  continuous_squeeze.comp_continuousOn continuousOn_planeShape

theorem injOn_coordLens : InjOn coordLens (closedBall 0 1) := fun _ hz _ hz' h =>
  injOn_planeShape hz hz' (injective_squeeze h)

/-- The bigon in the annulus. -/
def lens (z : ℂ) : Equator := coordPoint (coordLens z)

theorem continuousOn_lens : ContinuousOn lens (closedBall 0 1) :=
  continuous_coordPoint.comp_continuousOn continuousOn_coordLens

/-- The logarithm recovers a coordinate between `-i π/2` and `i π/2`. -/
theorem log_coordPoint {w : ℂ} (h : w.im ∈ Icc (-(π / 2)) (π / 2)) :
    2 * (Complex.log (coordPoint w : ℂ) - 1) = w := by
  have him : (1 + w / 2).im = w.im / 2 := by simp
  have := Real.pi_pos
  show 2 * (Complex.log (Complex.exp (1 + w / 2)) - 1) = w
  rw [Complex.log_exp (by rw [him]; linarith [h.1]) (by rw [him]; linarith [h.2])]
  ring

theorem log_lens {z : ℂ} (hz : ‖z‖ ≤ 1) :
    2 * (Complex.log (lens z : ℂ) - 1) = coordLens z :=
  log_coordPoint (im_planeShape_mem hz)

theorem injOn_lens : InjOn lens (closedBall 0 1) := fun z hz z' hz' h =>
  injOn_coordLens hz hz' (by
    rw [← log_lens (mem_closedBall_zero_iff.1 hz), h, log_lens (mem_closedBall_zero_iff.1 hz')])

theorem isOpen_lens_ball : IsOpen (lens '' ball 0 1) := by
  have h : lens '' ball 0 1 =
      coordPoint '' (squeeze '' (planeShape '' ball 0 1)) := by
    simp only [image_image]
    rfl
  rw [h, show coordPoint = expPoint ∘ fun w : ℂ => 1 + w / 2 from rfl, image_comp]
  refine isOpenMap_expPoint _ (IsOpenMap.of_inverse (f' := fun w : ℂ => 2 * (w - 1))
    (by fun_prop) (fun w => by ring) (fun w => by ring) _ ?_)
  exact isOpenMap_squeeze _ isOpen_planeShape_ball

/-- The bigon is on a circle only on the arc of that circle. -/
theorem norm_eq_one_of_lens_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (lens z ∈ range (equatorCircle 0 1) → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
      (lens z ∈ range upperCircle → ‖z‖ = 1 ∧ z.re ≤ 0) := by
  constructor <;> intro h
  · refine (norm_eq_one_of_mem false (Or.inl rfl) hz (expPoint_mem_range_iff.2 ?_)).imp_right
      fun h' => by linarith
    have h' := coordPoint_mem_lower_iff.1 h
    simp only [coordLens, squeeze] at h'
    simp only [SuturedShellCount.turn, Bool.false_eq_true, if_false]
    linarith
  · refine (norm_eq_one_of_mem false (Or.inr rfl) hz (expPoint_mem_range_iff.2 ?_)).imp_right
      fun h' => by linarith
    have h' := coordPoint_mem_upper_iff.1 h
    simp only [coordLens, squeeze] at h'
    simp only [SuturedShellCount.turn, Bool.false_eq_true, if_false]
    linarith

theorem lens_mem_offCurves {z : ℂ} (hz : ‖z‖ < 1) :
    lens z ∈ FloerAnalysis.offCurves lowerFamily upperFamily := by
  rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  · exact hz.ne ((norm_eq_one_of_lens_mem hz.le).1 hk).1
  · exact hz.ne ((norm_eq_one_of_lens_mem hz.le).2 hk).1

/-- On its first arc the bigon runs on the lower circle, on its second on the upper one. -/
theorem lens_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → lens z ∈ range (equatorCircle 0 1)) ∧
      (z.re ≤ 0 → lens z ∈ range upperCircle) := by
  constructor <;> intro h
  · have h' := expPoint_mem_range_iff.1 ((shape_boundary false hz).1 h)
    simp only [SuturedShellCount.turn, Bool.false_eq_true, if_false] at h'
    refine coordPoint_mem_lower_iff.2 ?_
    simp only [coordLens, squeeze]
    linarith
  · have h' := expPoint_mem_range_iff.1 ((shape_boundary false hz).2 h)
    simp only [SuturedShellCount.turn, Bool.false_eq_true, if_false] at h'
    refine coordPoint_mem_upper_iff.2 ?_
    simp only [coordLens, squeeze]
    linarith

theorem coordLens_corners :
    coordLens (-I) = ((-1 * (π / 2) : ℝ) : ℂ) * I ∧
      coordLens I = ((1 * (π / 2) : ℝ) : ℂ) * I := by
  rw [coordLens, coordLens, planeShape_corners.1, planeShape_corners.2]
  constructor <;> apply Complex.ext <;> simp [squeeze, Real.cos_neg]

/-- The bigon lies in the closed bigons. -/
theorem gap_lens_le {z : ℂ} (hz : ‖z‖ ≤ 1) : gap (lens z) ≤ 0 := by
  have hb := abs_le.1 (abs_bigonLog_le hz)
  rw [lens, gap_coordPoint]
  simp only [coordLens, squeeze, planeShape, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  nlinarith

/-- The disk that sweeps the bigon. -/
def lensDisk : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1) :=
  ⟨fun z => coordTuple (coordLens z), SymmetricProductSpace.isQuotientMap_mk.continuous.comp
    (continuous_pi fun _ => continuous_coordPoint.comp continuousOn_coordLens.domRestrict)⟩

theorem isWhitneyDisk_lensDisk :
    IsWhitneyDisk (torus lowerFamily) (torus upperFamily) fromPoint toPoint lensDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · show coordTuple (coordLens (z : ℂ)) = _
    rw [hz, coordLens_corners.1]
  · show coordTuple (coordLens (z : ℂ)) = _
    rw [hz, coordLens_corners.2]
  · exact ⟨_, fun _ => (lens_boundary hz).1 hre, rfl⟩
  · exact ⟨_, fun _ => (lens_boundary hz).2 hre, rfl⟩

/-- The class of the bigon. -/
def lensClass : WhitneyClass (torus lowerFamily) (torus upperFamily) fromPoint toPoint :=
  Quot.mk _ ⟨lensDisk, isWhitneyDisk_lensDisk⟩

/-- **No other class.**  A class with a holomorphic disk and multiplicity zero where the gap is
positive is that of the bigon. -/
theorem eq_lensClass_of_holomorphic
    {φ : WhitneyClass (torus lowerFamily) (torus upperFamily) fromPoint toPoint}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus lowerFamily)
      (torus upperFamily) fromPoint toPoint φ).Nonempty)
    (h0 : ∀ p : Equator, 0 < gap p →
      HasClassMultiplicity SymmetricProductSpace.mk lowerFamily upperFamily p φ 0) :
    φ = lensClass := by
  obtain ⟨_, v, ⟨-, hW, rfl, hv⟩, -⟩ := hne
  obtain ⟨L, hL, hL₀⟩ := exists_coordLift v hW.1
  have hK : ∀ w, |(L w).re| ≤ |Real.cos (L w).im| := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have hg : 0 < gap (coordPoint (L w)) := by
      rw [gap_coordPoint]
      rcases lt_abs.1 hlt with h | h <;>
        nlinarith [le_abs_self (Real.cos (L w).im), neg_abs_le (Real.cos (L w).im),
          abs_nonneg (Real.cos (L w).im)]
    refine (FloerAnalysis.NICE.hasClassMultiplicity_zero_iff hv hW
      (mem_offCurves_of_gap_ne hg.ne')).1 (h0 _ hg) w ?_
    rw [hL]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩
  set L' : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => 1 + L z / 2, by fun_prop⟩
  have hL' : ∀ z, v z = point (L' z) := hL
  set ℓ := diskExtension L
  have hℓ : ∀ w : closedBall (0 : ℂ) 1, ℓ w = L w := fun w => by simp [ℓ, diskExtension, w.2]
  have hd : DifferentiableOn ℂ ℓ (ball 0 1) := fun z hz => by
    have h := ((differentiableAt_lift hv hL' hz).sub_const 1).const_mul 2
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [ℓ, L', diskExtension, dif_pos (ball_subset_closedBall hw), ContinuousMap.coe_mk]
    ring
  have hkey : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I →
      L z = ((1 * (π / 2) : ℝ) : ℂ) * I := by
    intro z hz
    obtain ⟨m, hm⟩ := coordTuple_eq_iff.1 ((hL z).symm.trans (hW.2.1 z hz))
    have key : ∀ c, Real.cos c = 0 →
        0 ≤ (-(π / 2) - c) * (π / 2 + m * (4 * π) - c) := by
      intro c hc
      have h := im_sub_mul_nonneg (MultiplicityUnique.continuousOn_diskExtension L) hd
        (fun w hw => by
          have := hK ⟨w, ball_subset_closedBall hw⟩
          rwa [← hℓ ⟨w, ball_subset_closedBall hw⟩] at this) hc
        (circlePt (-(π / 2))).2 z.2
      change 0 ≤ ((ℓ (circlePt (-(π / 2)) : ℂ)).im - c) * ((ℓ (z : ℂ)).im - c) at h
      rw [hℓ (circlePt (-(π / 2))), hℓ z, hL₀ _ coe_circlePt_neg_pi_div_two, hm] at h
      simpa using h
    have hm₀ : m ≤ 0 := by
      by_contra hpos
      have h' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have := key (π / 2) Real.cos_pi_div_two
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos Real.pi_pos]
    have hm₁ : 0 ≤ m := by
      by_contra hneg
      have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have := key (-(π / 2) - π)
        (by rw [Real.cos_sub_pi, Real.cos_neg, Real.cos_pi_div_two, neg_zero])
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos Real.pi_pos]
    rw [hm, show m = 0 by omega]
    simp
  exact mk_eq_mk_of_coordLift (L' := ⟨fun z : closedBall (0 : ℂ) 1 => coordLens z,
      continuousOn_coordLens.domRestrict⟩) hW isWhitneyDisk_lensDisk hL (fun _ => rfl)
    (fun z hz => (hL₀ z hz).trans (by show _ = coordLens z; rw [hz, coordLens_corners.1]))
    (fun z hz => (hkey z hz).trans (by show _ = coordLens z; rw [hz, coordLens_corners.2]))

/-- **The index of the bigon is one**, and no other. -/
theorem hasClassMaslovIndex_lensClass_iff (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk lowerFamily upperFamily lensClass μ ↔ μ = 1 := by
  set L : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z : closedBall (0 : ℂ) 1 => coordLens z, continuousOn_coordLens.domRestrict⟩
  set u : C(closedBall (0 : ℂ) 1, Fin 1 → Equator) :=
    ⟨fun z _ => coordPoint (L z), continuous_pi fun _ => continuous_coordPoint.comp L.continuous⟩
  set Φ : (Fin 1 → Equator) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace Equator 1 :=
    ⟨(FirstPower.symmDiffeomorph Equator).toEquiv,
      (FirstPower.symmDiffeomorph Equator).contMDiff.of_le le_top,
      (FirstPower.symmDiffeomorph Equator).symm.contMDiff.of_le le_top⟩
  have hW := isWhitneyDisk_lensDisk
  have h := MaslovTransport.hasMaslovIndex_comp Φ (hasMaslovIndex_of_coordLift (u := u) (L := L)
    (fun _ _ => rfl) (fun z hz => (coordLift_boundary hW (fun _ => rfl) hz).1)
    (fun z hz => (coordLift_boundary hW (fun _ => rfl) hz).2)
    (by show coordLens _ = _; rw [coe_circlePt_neg_pi_div_two, coordLens_corners.1])
    (by show coordLens _ = _; rw [coe_circlePt_pi_div_two, coordLens_corners.2]))
  have key : HasClassMaslovIndex SymmetricProductSpace.mk lowerFamily upperFamily lensClass 1 := by
    refine ⟨lensDisk, hW, rfl, ?_⟩
    have e : (Φ.toHomeomorph : C(_, _)).comp u = lensDisk := ContinuousMap.ext fun _ => rfl
    rw [e] at h
    exact h
  refine ⟨fun h' => ?_, fun h' => h' ▸ key⟩
  have ha := diagram.isCurveFamily_lower
  change CurveFamily.IsCurveFamily (fun _ : Fin 1 => equatorCircle 0 1) at ha
  have hb := diagram.isCurveFamily_upper
  rw [upper_eq] at hb
  change CurveFamily.IsCurveFamily (fun _ : Fin 1 => upperCircle) at hb
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb
    (fun i j s t e => crosses i j s t e) lensClass).unique h' key

/-- The derivative of the bigon at its centre. -/
theorem hasFDerivAt_lens :
    HasFDerivAt (fun z : ℂ => (lens z : ℂ))
      ((Real.exp (3 / 4) / 4) • ((Complex.ofRealCLM.comp Complex.reCLM) +
        (Complex.ofRealCLM.comp (π • Complex.imCLM)).smulRight I)) 0 := by
  have hps : HasFDerivAt planeShape ((Complex.ofRealCLM.comp Complex.reCLM) +
      (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I) 0 := by
    have hlog : HasDerivAt Complex.log 1
        (Complex.exp (SuturedShellCount.turn false (planeShape 0))) := by
      have h := Complex.hasDerivAt_log (z := 1) (by simp)
      simpa [SuturedShellCount.turn, planeShape_zero] using h
    have h := (hlog.hasFDerivAt.restrictScalars ℝ).comp (0 : ℂ)
      (SuturedShellCount.hasFDerivAt_shape false)
    refine (h.congr_fderiv (by ext v; simp))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    obtain ⟨h1, h2⟩ := im_planeShape_mem (mem_closedBall_zero_iff.1 hz)
    have := Real.pi_pos
    simp only [Function.comp_apply, SuturedShellCount.turn, Bool.false_eq_true, if_false]
    rw [Complex.log_exp (by linarith) (by linarith)]
  have hre : HasFDerivAt (fun z => (planeShape z).re - Real.cos (planeShape z).im)
      Complex.reCLM 0 := by
    have hi := Complex.imCLM.hasFDerivAt.comp (0 : ℂ) hps
    refine ((Complex.reCLM.hasFDerivAt.comp (0 : ℂ) hps).sub hi.cos).congr_fderiv ?_
    ext v
    simp [planeShape_zero]
  have him : HasFDerivAt (fun z => (planeShape z).im) ((π / 2) • Complex.imCLM) 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp (0 : ℂ) hps).congr_fderiv ?_
    ext v
    simp
  have hC : HasFDerivAt coordLens ((Complex.ofRealCLM.comp ((1 / 2 : ℝ) • Complex.reCLM)) +
      (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I) 0 := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) (hre.const_mul (1 / 2))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) him).mul_const I)).congr_fderiv (by
        ext v; simp [mul_comm]) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    apply Complex.ext <;> simp [coordLens, squeeze, Complex.cos_ofReal_re]
    ring
  refine ((hC.const_smul (2⁻¹ : ℝ)).const_add 1).cexp.congr_fderiv ?_
    |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · ext v
    have e : (1 : ℂ) + (2⁻¹ : ℝ) • coordLens 0 = ((3 / 4 : ℝ) : ℂ) := by
      simp [coordLens, planeShape_zero, squeeze, Complex.real_smul, Complex.ext_iff]
      norm_num
    rw [Pi.smul_apply, e, ← Complex.ofReal_exp]
    simp [Complex.real_smul]
    ring
  · show Complex.exp (1 + coordLens z / 2) = _
    simp [Complex.real_smul, div_eq_inv_mul]

/-- The bigon covers its centre once, positively. -/
theorem hasMultiplicity_lensDisk_one :
    HasMultiplicity SymmetricProductSpace.mk (lens 0) lensDisk 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hext : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1),
      diskExtension lensDisk z = coordTuple (coordLens z) := fun z hz => by
    rw [diskExtension, dif_pos hz]
    rfl
  refine ⟨{0}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton, hext z hz]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      exact injOn_lens hz h0 (by
        show coordPoint _ = lens 0
        rw [← hk, congrFun (FirstPower.mk_injective hp) k]
        rfl)
    · rintro rfl
      exact ⟨_, rfl, 0, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨by simp, fun p hp => ?_, lens, (Real.exp (3 / 4) / 4) •
      ((Complex.ofRealCLM.comp Complex.reCLM) +
        (Complex.ofRealCLM.comp (π • Complex.imCLM)).smulRight I), rfl, ?_, ?_, ?_,
      Or.inl rfl, ?_⟩
    · rw [hext 0 h0] at hp
      exact ⟨0, congrFun (FirstPower.mk_injective hp) 0, fun _ _ => Subsingleton.elim _ _⟩
    · exact (continuousOn_lens.mono ball_subset_closedBall).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
      exact ⟨_, (hext z (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · refine hasFDerivAt_lens.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp only [TopologicalSpace.Opens.chartAt_eq]
      rfl
    · rw [Int.cast_one, one_mul, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      have hE := Real.exp_pos (3 / 4)
      generalize Real.exp (3 / 4) = E at hE
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
      positivity

/-- The bigon avoids the points outside it. -/
theorem hasMultiplicity_lensDisk_zero {q : Equator} (hq : q ∉ lens '' closedBall 0 1) :
    HasMultiplicity SymmetricProductSpace.mk q lensDisk 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension, dif_pos hz] at hp
  exact hq ⟨z, hz, by rw [← hk, congrFun (FirstPower.mk_injective hp) k]; rfl⟩

/-- The bigon has multiplicity zero where the gap is positive, and no other. -/
theorem hasClassMultiplicity_lensClass_iff {p : Equator} (hp : 0 < gap p) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk lowerFamily upperFamily p lensClass n ↔
      n = 0 := by
  have h₀ : HasClassMultiplicity SymmetricProductSpace.mk lowerFamily upperFamily p lensClass 0 :=
    ⟨lensDisk, isWhitneyDisk_lensDisk, rfl, hasMultiplicity_lensDisk_zero fun h => by
      obtain ⟨z, hz, rfl⟩ := h
      exact absurd (gap_lens_le (mem_closedBall_zero_iff.1 hz)) (not_le.2 hp)⟩
  have hoff := mem_offCurves_of_gap_ne hp.ne'
  exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
    (fun k hk => hoff (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => hoff (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) h h₀, fun h => h ▸ h₀⟩

theorem isClosed_upperCircle : IsClosed (range upperCircle) :=
  (isCompact_range (isSmoothEmbedding_upperCircle).isEmbedding.continuous).isClosed

/-- The domain of the bigon is one on it and zero outside. -/
theorem exists_domain_lens :
    ∃ f : Equator → ℤ, FloerAnalysis.IsDomain lowerFamily upperFamily lensClass f ∧
      (∀ q ∈ FloerAnalysis.offCurves lowerFamily upperFamily, q ∈ lens '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ FloerAnalysis.offCurves lowerFamily upperFamily,
        q ∉ lens '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain lensClass
  refine ⟨f, hf, fun q hq hqs => ?_, fun q hq hqs => ?_⟩
  · have h1 : f (lens 0) = 1 := ((hf _ (lens_mem_offCurves (by simp)) 1).1
      ⟨lensDisk, isWhitneyDisk_lensDisk, rfl, hasMultiplicity_lensDisk_one⟩).symm
    rw [← h1]
    refine hf.eq_of_mem_connectedComponentIn (fun _ => isClosed_circle _ _)
      (fun _ => isClosed_upperCircle) (lens_mem_offCurves (by simp)) ?_
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.image lens
      (continuousOn_lens.mono ball_subset_closedBall)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_ball_self one_pos))
      (by rintro _ ⟨z, hz, rfl⟩; exact lens_mem_offCurves (mem_ball_zero_iff.1 hz)) hqs
  · exact ((hf q hq 0).1
      ⟨lensDisk, isWhitneyDisk_lensDisk, rfl, hasMultiplicity_lensDisk_zero hqs⟩).symm

/-- The two circles as a crossing pair. -/
def curvePair : FloerAnalysis.Cells.CurvePair Equator 1 where
  curve c := if c then fun _ => upperCircle else fun _ => equatorCircle 0 1
  isCurveFamily c := by
    cases c
    · exact diagram.isCurveFamily_lower
    · have h := diagram.isCurveFamily_upper
      rw [upper_eq] at h
      exact h
  crosses i j s t e := crosses i j s t e

/-- **The chart of the bigon.** -/
theorem exists_lensChart : ∃ C : FloerAnalysis.NICE.DiscChart Equator,
    BijOn C.param (closedBall 0 1) (lens '' closedBall 0 1) ∧
      BijOn C.param (ball 0 1) (lens '' ball 0 1) ∧
      BijOn C.param (sphere 0 1) (lens '' sphere 0 1) := by
  have hK : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hF : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have hopen : IsOpen (coordLens '' ball 0 1) := by
    rw [show coordLens = squeeze ∘ planeShape from rfl, image_comp]
    exact isOpenMap_squeeze _ isOpen_planeShape_ball
  obtain ⟨Ψ, Φ, -, hΦc, hΨ, hΦ, hlt, heq, hΨd, hΦd⟩ := FloerAnalysis.exists_riemann_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (hK ▸ ⟨0, mem_ball_self one_pos⟩) (γ := coordLens) continuousOn_coordLens injOn_coordLens
    (hK ▸ hopen)
  rw [hK] at hlt hΨd
  rw [hF] at heq
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  set G : ℂ → Equator := fun z => coordPoint (Φ (r z))
  have hGeq : EqOn G (fun z => coordPoint (Φ z)) (closedBall 0 1) := fun z hz => by
    simp [G, hr z hz]
  have himage : ∀ t ⊆ closedBall (0 : ℂ) 1, ∀ t', Φ '' t = coordLens '' t' →
      G '' t = lens '' t' := fun t ht t' h => by
    rw [(hGeq.mono ht).image_eq, ← image_image coordPoint Φ, h, image_image]
    rfl
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (2 * (Complex.log (G z : ℂ) - 1)) = z := fun z hz => by
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ z hz
    rw [hGeq hz]
    beta_reduce
    rw [← he, show coordPoint (coordLens x) = lens x from rfl,
      log_lens (mem_closedBall_zero_iff.1 hx), he, h]
  have hKim : Φ '' closedBall 0 1 = coordLens '' closedBall 0 1 := Subset.antisymm
    (image_subset_iff.2 fun w hw => (hΦ w hw).1)
    fun p hp => ⟨Ψ p, (hΨ p hp).1, (hΨ p hp).2⟩
  have hUim : Φ '' ball 0 1 = coordLens '' ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_ball_zero_iff.2 (hlt p hp), (hΨ p (image_mono ball_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (ball_subset_closedBall hw)
    refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun hx1 => ?_), he⟩
    have := heq _ ⟨x, mem_sphere_zero_iff_norm.2 hx1, he⟩
    rw [h] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  have hSim : Φ '' sphere 0 1 = coordLens '' sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_sphere_zero_iff_norm.2 (heq p hp),
        (hΨ p (image_mono sphere_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (sphere_subset_closedBall hw)
    refine ⟨x, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hx).eq_of_not_lt
      fun hx1 => ?_), he⟩
    have := hlt _ ⟨x, mem_ball_zero_iff.2 hx1, he⟩
    rw [h] at this
    exact this.ne (mem_sphere_zero_iff_norm.1 hw)
  have hball := himage _ ball_subset_closedBall _ hUim
  have hinj : InjOn G (closedBall 0 1) := fun z hz z' hz' h => by
    rw [← hinv z hz, h, hinv z' hz']
  refine ⟨⟨G, fun q => Ψ (2 * (Complex.log (q : ℂ) - 1)), ?_, ?_, hinv, hball ▸ isOpen_lens_ball,
    ?_⟩, ?_, ?_, ?_⟩
  · exact continuous_coordPoint.comp (hΦc.comp_continuous hrc hrm)
  · intro z hz
    have hΦz : DifferentiableAt ℂ (fun z => 1 + Φ z / 2) z :=
      ((hΦd.differentiableAt (isOpen_ball.mem_nhds hz)).div_const 2).const_add 1
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (expPoint ∘ fun z => 1 + Φ z / 2) z :=
      (mdifferentiableAt_expPoint _).comp z (mdifferentiableAt_iff_differentiableAt.2 hΦz)
    refine (hd.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hGeq (ball_subset_closedBall hw)
  · intro q hq
    rw [hball] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have hx' := (mem_ball_zero_iff.1 hx).le
    have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : Equator → ℂ) (lens x) :=
      (contMDiff_subtype_val (n := ω)).contMDiffAt.mdifferentiableAt (by simp)
    have hslit : (lens x : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      show 0 < (Complex.exp (1 + coordLens x / 2)).re
      obtain ⟨h1, h2⟩ := im_planeShape_mem hx'
      rw [Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      simp [coordLens, squeeze]
      constructor <;> linarith [Real.pi_pos]
    have hd : DifferentiableAt ℂ (fun q => Ψ (2 * (Complex.log q - 1))) (lens x : ℂ) :=
      DifferentiableAt.comp _
        (by rw [log_lens hx']
            exact hΨd.differentiableAt (hopen.mem_nhds ⟨x, hx, rfl⟩))
        (((differentiableAt_id.clog hslit).sub_const 1).const_mul 2)
    exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp (lens x) hval
      ).mdifferentiableWithinAt
  · show BijOn G (closedBall 0 1) (lens '' closedBall 0 1)
    rw [← himage _ subset_rfl _ hKim]
    exact hinj.bijOn_image
  · show BijOn G (ball 0 1) (lens '' ball 0 1)
    rw [← hball]
    exact (hinj.mono ball_subset_closedBall).bijOn_image
  · show BijOn G (sphere 0 1) (lens '' sphere 0 1)
    rw [← himage _ sphere_subset_closedBall _ hSim]
    exact (hinj.mono sphere_subset_closedBall).bijOn_image

theorem fromPoint_toPoint_mem :
    fromPoint ∈ torus lowerFamily ∩ torus upperFamily ∧
      toPoint ∈ torus lowerFamily ∩ torus upperFamily := by
  constructor <;> exact ⟨coordTuple_mem_lower_iff.2 (by simp),
    coordTuple_mem_upper_iff.2 (by simp [Real.cos_neg])⟩

/-- **One disk.**  The bigon has one holomorphic disk up to translation. -/
theorem ncard_unparametrizedModuli_lensClass :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus lowerFamily)
      (torus upperFamily) fromPoint toPoint lensClass).ncard = 1 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens
  obtain ⟨C, hK, hU, hS⟩ := exists_lensChart
  have hp : FloerAnalysis.NICE.IsParametrisationOf C lens :=
    ⟨continuousOn_lens, injOn_lens, hK.image_eq, hS.image_eq⟩
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re →
      ξ ∈ FloerAnalysis.NICE.arc (-(π / 2)) (π / 2) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := FloerAnalysis.SineBigon.exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ FloerAnalysis.NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := FloerAnalysis.SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  have hx : SymmetricProductSpace.points fromPoint =
      lens (circlePt (-(π / 2)) : ℂ) ::ₘ 0 := by
    rw [coe_circlePt_neg_pi_div_two, lens, coordLens_corners.1]
    simp [fromPoint, coordTuple_eq, SymmetricProductSpace.points_mk]
  have hy : SymmetricProductSpace.points toPoint =
      lens (circlePt (π / 2) : ℂ) ::ₘ 0 := by
    rw [coe_circlePt_pi_div_two, lens, coordLens_corners.2]
    simp [toPoint, coordTuple_eq, SymmetricProductSpace.points_mk]
  obtain ⟨M, rfl⟩ := FloerAnalysis.NICE.exists_bigonModel curvePair hp (x := fromPoint)
    (y := toPoint) fromPoint_toPoint_mem.1 fromPoint_toPoint_mem.2 (φ := lensClass) hf hf₁ hf₀
    (t₀ := -(π / 2)) (t₁ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (R := 0) (by simp) hx hy (i := 0) (j := 0)
    (fun ζ hζ => by
      obtain ⟨t, ht, rfl⟩ := hζ
      exact (lens_boundary (norm_circlePt t)).1
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun ζ hζ => by
      obtain ⟨t, ht, rfl⟩ := hζ
      refine (lens_boundary (norm_circlePt t)).2 ?_
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at ht
      rw [re_circlePt]
      exact cos_nonpos_of_mem ht)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := (norm_eq_one_of_lens_mem (mem_closedBall_zero_iff.1 hξ)).1 h
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := (norm_eq_one_of_lens_mem (mem_closedBall_zero_iff.1 hξ)).2 h
      exact harc' h1 h2)
  obtain ⟨u, hW, -, -, hO, -⟩ := FloerAnalysis.NICE.exists_singleton_bigon M
    (FloerAnalysis.NICE.isClosed_circles curvePair false)
    (FloerAnalysis.NICE.isClosed_circles curvePair true)
    (FloerAnalysis.NICE.pairwise_disjoint_circles curvePair false)
    (FloerAnalysis.NICE.pairwise_disjoint_circles curvePair true)
    (FloerAnalysis.Cells.CurvePair.dense_off (P := curvePair))
    (fun p hp hpU => hf₁ p hp (hU.image_eq ▸ hpU))
    (fun p hp hpK => hf₀ p hp (hK.image_eq ▸ hpK))
  rw [Set.ncard_eq_one]
  refine ⟨{v | IsTranslate u v}, Subset.antisymm ?_ ?_⟩
  · intro O hO'
    exact hO ▸ mem_iUnion₂.2 ⟨lensClass, hf, hO'⟩
  · intro O hO'
    rw [← hO] at hO'
    obtain ⟨ψ, hψ, hO''⟩ := mem_iUnion₂.1 hO'
    have hψs : ψ = lensClass := eq_lensClass_of_holomorphic ⟨O, hO''⟩ fun p hp => by
      have hoff := mem_offCurves_of_gap_ne hp.ne'
      refine (hψ p hoff 0).2 (hf₀ p hoff fun h => ?_).symm
      obtain ⟨z, hz, rfl⟩ := h
      exact absurd (gap_lens_le (mem_closedBall_zero_iff.1 hz)) (not_le.2 hp)
    exact hψs ▸ hO''

end FloerTheory.SuturedOddCount
