/-
The two bigons of the crossed diagram of the shell and their disks.
-/
import Canon.Models.FloerTheory.SuturedShellCount.Holomorphic
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Models.FloerAnalysis.JordanDisc
import Canon.Models.FloerAnalysis.SineBigonShape

/-!
# The two bigons and their disks

The bigon over `|θ| ≤ π / 2` and its image under `w ↦ - 1 / w` are the only classes from `- i` to
`i` that avoid the outer regions and have a holomorphic disk, and each has one such disk up to
translation.

## Main definitions

* `FloerTheory.SuturedShellCount.bigonClass`: the classes of the two bigons.

## Main results

* `FloerTheory.SuturedShellCount.eq_bigonClass_of_holomorphic`: there are no other classes.
* `FloerTheory.SuturedShellCount.ncard_unparametrizedModuli_bigonClass`: each has one disk.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The tuple at `- i`. -/
abbrev startPoint : SymmetricProductSpace Equator 1 := point (((-(π / 2) : ℝ) : ℂ) * I)

/-- The tuple at `i`. -/
abbrev finishPoint : SymmetricProductSpace Equator 1 := point ((π / 2 : ℝ) * I)

/-- The change of logarithm that gives the one or the other bigon. -/
def turn (s : Bool) (w : ℂ) : ℂ := if s then -w - (π : ℝ) * I else w

/-- The map of the annulus that gives the one or the other bigon. -/
def flip (s : Bool) (q : ℂ) : ℂ := if s then -q⁻¹ else q

/-- The change of logarithm undoes itself. -/
theorem turn_turn (s : Bool) (w : ℂ) : turn s (turn s w) = w := by
  cases s
  · rfl
  · simp only [turn, if_true]
    ring

/-- The map of the annulus undoes itself. -/
theorem flip_flip (s : Bool) (q : ℂ) : flip s (flip s q) = q := by
  cases s
  · rfl
  · simp [flip, inv_neg]

/-- The two changes agree through the exponential. -/
theorem exp_turn (s : Bool) (w : ℂ) : Complex.exp (turn s w) = flip s (Complex.exp w) := by
  cases s
  · rfl
  · simp only [turn, flip, if_true]
    rw [Complex.exp_sub, Complex.exp_neg, Complex.exp_pi_mul_I, div_neg, div_one]

/-- The change of logarithm is continuous. -/
theorem continuous_turn (s : Bool) : Continuous (turn s) := by
  cases s
  · exact continuous_id
  · show Continuous fun w : ℂ => -w - (π : ℝ) * I
    fun_prop

/-- The change of logarithm keeps each circle. -/
theorem re_turn_eq_iff (s : Bool) {a : ℝ} {w : ℂ} :
    (turn s w).re = a * Real.cos (turn s w).im ↔ w.re = a * Real.cos w.im := by
  cases s
  · rfl
  · have h : Real.cos (-w.im - π) = -Real.cos w.im := by rw [Real.cos_sub_pi, Real.cos_neg]
    simp [turn, h]

/-- The change of logarithm keeps the set `|u| ≤ |cos θ|`. -/
theorem abs_re_turn_le_iff (s : Bool) {w : ℂ} :
    |(turn s w).re| ≤ |Real.cos (turn s w).im| ↔ |w.re| ≤ |Real.cos w.im| := by
  cases s
  · rfl
  · have h : Real.cos (-w.im - π) = -Real.cos w.im := by rw [Real.cos_sub_pi, Real.cos_neg]
    simp [turn, h]

/-! ### The shape -/

/-- The bigon over `|θ| ≤ π / 2` in logarithmic coordinates. -/
def planeShape (z : ℂ) : ℂ := (bigonLog z : ℂ) + (bigonAngle z : ℂ) * I

/-- The one or the other bigon. -/
def shape (s : Bool) (z : ℂ) : Equator := expPoint (turn s (planeShape z))

/-- The plane bigon is continuous. -/
theorem continuousOn_planeShape : ContinuousOn planeShape (closedBall 0 1) := by
  have hh := FloerAnalysis.SineBigon.continuous_height
  have ha : Continuous bigonAngle := by unfold bigonAngle; fun_prop
  unfold planeShape bigonLog
  fun_prop

/-- The bigons are continuous. -/
theorem continuousOn_shape (s : Bool) : ContinuousOn (shape s) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact Continuous.subtype_mk ((Complex.continuous_exp.comp (continuous_turn s)).comp
    continuousOn_planeShape.domRestrict) _

/-- The plane bigon is injective. -/
theorem injOn_planeShape : InjOn planeShape (closedBall 0 1) := by
  intro z hz z' hz' h
  have hl : bigonLog z = bigonLog z' := by simpa [planeShape] using congrArg Complex.re h
  have ha : bigonAngle z = bigonAngle z' := by simpa [planeShape] using congrArg Complex.im h
  have hang : FloerAnalysis.SineBigon.angle z = FloerAnalysis.SineBigon.angle z' := by
    simp only [FloerAnalysis.SineBigon.angle, bigonAngle] at ha ⊢
    linarith
  have hh : FloerAnalysis.SineBigon.height z = FloerAnalysis.SineBigon.height z' := by
    simp only [bigonLog, ha] at hl
    linarith
  exact FloerAnalysis.SineBigon.injOn_planeMap hz hz' (by simp only [hang, hh])

/-- The angle of the plane bigon is at most a right angle. -/
theorem im_planeShape_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (planeShape z).im ∈ Icc (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.SineBigon.im_mem hz
  have := Real.pi_pos
  simp only [planeShape, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
    add_zero, zero_add, bigonAngle, mem_Icc]
  constructor <;> nlinarith

/-- The logarithm undoes the exponential on the plane bigon. -/
theorem log_exp_planeShape {s : Bool} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Complex.log (flip s (shape s z : ℂ)) = planeShape z := by
  obtain ⟨h1, h2⟩ := im_planeShape_mem hz
  have := Real.pi_pos
  show Complex.log (flip s (Complex.exp (turn s (planeShape z)))) = _
  rw [exp_turn, flip_flip, Complex.log_exp (by linarith) (by linarith)]

/-- The bigons are injective. -/
theorem injOn_shape (s : Bool) : InjOn (shape s) (closedBall 0 1) := fun z hz z' hz' h =>
  injOn_planeShape hz hz' (by
    rw [← log_exp_planeShape (s := s) (mem_closedBall_zero_iff.1 hz), h,
      log_exp_planeShape (mem_closedBall_zero_iff.1 hz')])

/-- The exponential onto the annulus is open. -/
theorem isOpenMap_expPoint : IsOpenMap expPoint := fun U hU => by
  have h : expPoint '' U = (Subtype.val : Equator → ℂ) ⁻¹' (Complex.exp '' U) :=
    ext fun q => ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, congrArg Subtype.val e⟩,
      fun ⟨w, hw, e⟩ => ⟨w, hw, Subtype.ext e⟩⟩
  exact h ▸ (Complex.isOpenMap_exp U hU).preimage continuous_subtype_val

/-- The image of the open disc in the plane is open. -/
theorem isOpen_planeShape_ball : IsOpen (planeShape '' ball 0 1) :=
  Brouwer.isOpen_image_of_injOn isOpen_ball (continuousOn_planeShape.mono ball_subset_closedBall)
    (injOn_planeShape.mono ball_subset_closedBall)

/-- The change of logarithm is open. -/
theorem isOpenMap_turn (s : Bool) : IsOpenMap (turn s) :=
  IsOpenMap.of_inverse (continuous_turn s) (turn_turn s) (turn_turn s)

/-- The image of the open disc is open. -/
theorem isOpen_shape_ball (s : Bool) : IsOpen (shape s '' ball 0 1) := by
  have h : shape s '' ball 0 1 = expPoint '' (turn s '' (planeShape '' ball 0 1)) := by
    simp only [image_image]
    rfl
  exact h ▸ isOpenMap_expPoint _ (isOpenMap_turn s _ isOpen_planeShape_ball)

/-- The slice coordinate of the bigon without cutting off. -/
theorem bigonLog_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (hlt : z.im ^ 2 < 1) :
    bigonLog z = Real.cos (bigonAngle z) * (z.re / Real.sqrt (1 - z.im ^ 2)) := by
  rw [bigonLog, FloerAnalysis.SineBigon.height_eq hz hlt, bigonAngle]
  ring

/-- A point of a bigon is on a circle only on the arc of that circle. -/
theorem norm_eq_one_of_mem (s : Bool) {a : ℝ} (ha : a = 1 ∨ a = -1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : shape s z ∈ range (equatorCircle a 0)) : ‖z‖ = 1 ∧ 0 ≤ a * z.re := by
  have h' := (re_turn_eq_iff s).1 (expPoint_mem_range_iff.1 h)
  simp only [planeShape, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at h'
  have hle := FloerAnalysis.SineBigon.sq_add_sq_le hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 ∧ 0 ≤ a * z.re := by
    by_cases hlt : z.im ^ 2 < 1
    · rw [bigonLog_eq hz hlt] at h'
      have hp : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hc : 0 < Real.cos (bigonAngle z) := FloerAnalysis.SineBigon.cos_pos hlt
      rw [mul_comm a] at h'
      have h1 := mul_left_cancel₀ hc.ne' h'
      rw [div_eq_iff hp.ne'] at h1
      have hs := Real.sq_sqrt (show 0 ≤ 1 - z.im ^ 2 by linarith)
      rcases ha with rfl | rfl <;> rw [h1] <;> constructor <;> nlinarith
    · have h0 : z.re = 0 := by nlinarith
      exact ⟨by nlinarith, by rw [h0, mul_zero]⟩
  refine ⟨?_, hn.2⟩
  rw [Complex.norm_def, Complex.normSq_apply,
    show z.re * z.re + z.im * z.im = 1 by nlinarith [hn.1], Real.sqrt_one]

/-- The open bigons are off both circles. -/
theorem shape_mem_offCurves (s : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    shape s z ∈ FloerAnalysis.offCurves lowerSet upperSet := by
  rw [upperSet_eq]
  rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  · exact hz.ne (norm_eq_one_of_mem s (Or.inl rfl) hz.le hk).1
  · exact hz.ne (norm_eq_one_of_mem s (Or.inr rfl) hz.le hk).1

/-- On its first arc a bigon runs on the lower circle, on its second on the upper one. -/
theorem shape_boundary (s : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → shape s z ∈ range (equatorCircle 1 0)) ∧
      (z.re ≤ 0 → shape s z ∈ range (equatorCircle (-1) 0)) := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.SineBigon.height_of_norm_eq_one hz
  constructor <;> intro h <;>
    refine expPoint_mem_range_iff.2 ((re_turn_eq_iff s).2 ?_) <;>
    simp only [planeShape, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, bigonLog]
  · rw [h1 h]
    ring
  · rw [h2 h, FloerAnalysis.SineBigon.sin_angle, bigonAngle]
    ring

/-- The plane bigon at the corners. -/
theorem planeShape_corners :
    planeShape (-I) = ((-(π / 2) : ℝ) : ℂ) * I ∧ planeShape I = ((π / 2 : ℝ) : ℂ) * I := by
  constructor <;> simp [planeShape, bigonLog, bigonAngle, FloerAnalysis.SineBigon.height]

/-- The two bigons start at the same logarithm and end at different ones. -/
theorem turn_planeShape_corners (s : Bool) :
    turn s (planeShape (-I)) = ((-(π / 2) : ℝ) : ℂ) * I ∧
      turn s (planeShape I) =
        if s then ((-(3 * π / 2) : ℝ) : ℂ) * I else ((π / 2 : ℝ) : ℂ) * I := by
  rw [planeShape_corners.1, planeShape_corners.2]
  cases s <;> simp only [turn, if_true, Bool.false_eq_true, if_false, and_self]
  constructor <;> (push_cast; ring)

/-- The bigons at the corners. -/
theorem point_turn_corners (s : Bool) :
    point (turn s (planeShape (-I))) = startPoint ∧
      point (turn s (planeShape I)) = finishPoint := by
  obtain ⟨h1, h2⟩ := turn_planeShape_corners s
  refine ⟨by rw [h1], ?_⟩
  rw [h2]
  cases s
  · rfl
  · exact point_eq_iff.2 ⟨-1, by simp; ring⟩

/-! ### The disks and their classes -/

/-- The disk that sweeps a bigon. -/
def bigonSym (s : Bool) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1) :=
  ⟨fun z => point (turn s (planeShape z)), SymmetricProductSpace.isQuotientMap_mk.continuous.comp
    (continuous_pi fun _ => Continuous.subtype_mk
      ((Complex.continuous_exp.comp (continuous_turn s)).comp
        continuousOn_planeShape.domRestrict) _)⟩

/-- The disk is a Whitney disk. -/
theorem isWhitneyDisk_bigonSym (s : Bool) :
    IsWhitneyDisk (torus lowerSet) (torus upperSet) startPoint finishPoint (bigonSym s) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · show point (turn s (planeShape (z : ℂ))) = _
    rw [hz]
    exact (point_turn_corners s).1
  · show point (turn s (planeShape (z : ℂ))) = _
    rw [hz]
    exact (point_turn_corners s).2
  · exact ⟨_, fun _ => (shape_boundary s hz).1 hre, rfl⟩
  · rw [upperSet_eq]
    exact ⟨_, fun _ => (shape_boundary s hz).2 hre, rfl⟩

/-- The classes of the two bigons. -/
def bigonClass (s : Bool) : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint :=
  Quot.mk _ ⟨bigonSym s, isWhitneyDisk_bigonSym s⟩

/-- **No other classes.**  A class with a holomorphic disk and multiplicity zero where
`|u| > |cos θ|` is that of one of the bigons. -/
theorem eq_bigonClass_of_holomorphic
    {φ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus lowerSet)
      (torus upperSet) startPoint finishPoint φ).Nonempty)
    (h0 : ∀ p : Equator, |cosArg (p : ℂ)| < |logRadius (p : ℂ)| →
      HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p φ 0) :
    φ = bigonClass false ∨ φ = bigonClass true := by
  obtain ⟨_, v, ⟨-, hW, rfl, hv⟩, -⟩ := hne
  obtain ⟨L, hL, hL₀, hL₁⟩ := exists_lift_end hW hv h0
  have key : ∀ s : Bool, (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I →
      L z = turn s (planeShape I)) →
      (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint) =
        bigonClass s := fun s hs =>
    mk_eq_mk_of_lift (L' := ⟨fun z : closedBall (0 : ℂ) 1 => turn s (planeShape z),
        (continuous_turn s).comp continuousOn_planeShape.domRestrict⟩)
      hW (isWhitneyDisk_bigonSym s) hL (fun _ => rfl)
      (fun z hz => (hL₀ z hz).trans (by simp [hz, (turn_planeShape_corners s).1]))
      (fun z hz => (hs z hz).trans (by simp [hz]))
  set z₁ := circlePt (π / 2)
  have hz₁ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → z = z₁ := fun z hz =>
    Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)
  rcases hL₁ z₁ coe_circlePt_pi_div_two with h | h
  · exact Or.inl (key false fun z hz => by
      rw [hz₁ z hz, h, (turn_planeShape_corners false).2]; simp)
  · exact Or.inr (key true fun z hz => by
      rw [hz₁ z hz, h, (turn_planeShape_corners true).2]; simp)

/-- The centre of a bigon. -/
abbrev centre (s : Bool) : Equator := shape s 0

/-- The centre is `1` or `- 1`. -/
theorem planeShape_zero : planeShape 0 = 0 := by
  simp [planeShape, bigonLog, bigonAngle, FloerAnalysis.SineBigon.height]

/-- The derivative of a bigon at its centre, the same for both. -/
theorem hasFDerivAt_shape (s : Bool) :
    HasFDerivAt (fun z : ℂ => Complex.exp (turn s (planeShape z)))
      ((Complex.ofRealCLM.comp Complex.reCLM) +
        (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I) 0 := by
  have hM := FloerAnalysis.SineBigon.hasFDerivAt_planeMap
  have hre : HasFDerivAt (fun z : ℂ => bigonLog z) Complex.reCLM 0 := by
    have him : HasFDerivAt Complex.im Complex.imCLM (0 : ℂ) := Complex.imCLM.hasFDerivAt
    have hc : HasFDerivAt (fun z : ℂ => Real.cos (bigonAngle z)) (0 : ℂ →L[ℝ] ℝ) 0 := by
      simpa [bigonAngle] using (him.const_mul (π / 2)).cos
    have hh := (Complex.imCLM.hasFDerivAt.comp (0 : ℂ) hM)
    have h := hc.sub (hh.const_mul 2)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · ext v
      simp
      ring
    · simp [bigonLog]
  have ha : HasFDerivAt bigonAngle ((π / 2) • Complex.imCLM) 0 :=
    (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).const_mul (π / 2)
  have hP : HasFDerivAt planeShape ((Complex.ofRealCLM.comp Complex.reCLM) +
      (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I) 0 :=
    ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) ha).mul_const I)).congr_fderiv (by
        ext v; simp [mul_comm])
  have he : HasDerivAt (fun w => Complex.exp (turn s w)) 1 (planeShape 0) := by
    rw [planeShape_zero]
    cases s
    · simpa [turn] using Complex.hasDerivAt_exp 0
    · have h := ((hasDerivAt_id (0 : ℂ)).neg.sub_const ((π : ℝ) * I)).cexp
      simpa [turn, Complex.exp_neg, Complex.exp_pi_mul_I] using h
  exact ((he.hasFDerivAt.restrictScalars ℝ).comp (0 : ℂ) hP).congr_fderiv (by ext v; simp)

/-- A bigon covers its centre once, positively. -/
theorem hasMultiplicity_bigonSym_one (s : Bool) :
    HasMultiplicity SymmetricProductSpace.mk (centre s) (bigonSym s) 1 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hext : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1),
      diskExtension (bigonSym s) z = point (turn s (planeShape z)) := fun z hz => by
    rw [diskExtension, dif_pos hz]
    rfl
  refine ⟨{0}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton, hext z hz]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      exact injOn_shape s hz h0 (by
        show expPoint _ = shape s 0
        rw [← congrFun (FirstPower.mk_injective hp) k, hk])
    · rintro rfl
      exact ⟨_, rfl, 0, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨by simp, fun p hp => ?_, shape s, (Complex.ofRealCLM.comp Complex.reCLM) +
      (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I, rfl, ?_, ?_, ?_,
      Or.inl rfl, ?_⟩
    · rw [hext 0 h0] at hp
      exact ⟨0, congrFun (FirstPower.mk_injective hp) 0, fun _ _ => Subsingleton.elim _ _⟩
    · exact ((continuousOn_shape s).mono ball_subset_closedBall).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz
      exact ⟨_, (hext z (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · refine (hasFDerivAt_shape s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp only [TopologicalSpace.Opens.chartAt_eq]
      rfl
    · rw [Int.cast_one, one_mul, ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
        Real.pi_pos]

/-- A bigon avoids the points outside it. -/
theorem hasMultiplicity_bigonSym_zero (s : Bool) {q : Equator}
    (hq : q ∉ shape s '' closedBall 0 1) :
    HasMultiplicity SymmetricProductSpace.mk q (bigonSym s) 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension, dif_pos hz] at hp
  exact hq ⟨z, hz, by rw [← hk, congrFun (FirstPower.mk_injective hp) k]; rfl⟩

/-- The circles are closed. -/
theorem isClosed_circle (a b : ℝ) : IsClosed (range (equatorCircle a b)) :=
  (isCompact_range (contMDiff_equatorCircle a b).continuous).isClosed

/-- The domain of a bigon is one on it and zero outside. -/
theorem exists_domain (s : Bool) :
    ∃ f : Equator → ℤ, FloerAnalysis.IsDomain lowerSet upperSet (bigonClass s) f ∧
      (∀ q ∈ FloerAnalysis.offCurves lowerSet upperSet, q ∈ shape s '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ FloerAnalysis.offCurves lowerSet upperSet,
        q ∉ shape s '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain (bigonClass s)
  refine ⟨f, hf, fun q hq hqs => ?_, fun q hq hqs => ?_⟩
  · have h1 : f (shape s 0) = 1 := ((hf _ (shape_mem_offCurves s (by simp)) 1).1
      ⟨bigonSym s, isWhitneyDisk_bigonSym s, rfl, hasMultiplicity_bigonSym_one s⟩).symm
    rw [← h1]
    refine hf.eq_of_mem_connectedComponentIn (fun _ => isClosed_circle _ _)
      (fun _ => isClosed_circle _ _) (shape_mem_offCurves s (by simp)) ?_
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.image (shape s)
      ((continuousOn_shape s).mono ball_subset_closedBall)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_ball_self one_pos))
      (by rintro _ ⟨z, hz, rfl⟩; exact shape_mem_offCurves s (mem_ball_zero_iff.1 hz)) hqs
  · exact ((hf q hq 0).1
      ⟨bigonSym s, isWhitneyDisk_bigonSym s, rfl, hasMultiplicity_bigonSym_zero s hqs⟩).symm

/-- The bigons lie in `|u| ≤ |cos θ|`. -/
theorem abs_logRadius_shape_le (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |logRadius (shape s z : ℂ)| ≤ |cosArg (shape s z : ℂ)| := by
  rw [shape, logRadius_expPoint, cosArg_expPoint, abs_re_turn_le_iff]
  simpa [planeShape] using (abs_bigonLog_le hz).trans (le_abs_self _)

/-- A bigon has multiplicity zero where `|u| > |cos θ|`, and no other. -/
theorem hasClassMultiplicity_outer_iff (s : Bool) {p : Equator}
    (hp : |cosArg (p : ℂ)| < |logRadius (p : ℂ)|) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p (bigonClass s) n ↔
      n = 0 := by
  have hoff : ∀ a : ℝ, |a| = 1 → p ∉ range (equatorCircle a 0) := fun a ha h => by
    rw [mem_range_equatorCircle.1 h, add_zero, abs_mul, ha, one_mul] at hp
    exact lt_irrefl _ hp
  have h₀ : HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p (bigonClass s) 0 :=
    ⟨bigonSym s, isWhitneyDisk_bigonSym s, rfl, hasMultiplicity_bigonSym_zero s fun h => by
      obtain ⟨z, hz, rfl⟩ := h
      exact absurd (abs_logRadius_shape_le s (mem_closedBall_zero_iff.1 hz)) (not_le.2 hp)⟩
  refine ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun _ => hoff 1 abs_one) (fun _ => ?_)
    h h₀, fun h => h ▸ h₀⟩
  rw [upperSet_eq]
  exact hoff (-1) (by simp)

/-- The centre of a bigon is not on the other one. -/
theorem centre_notMem (s : Bool) : centre s ∉ shape (!s) '' closedBall 0 1 := by
  rintro ⟨z, hz, h⟩
  have h' : Complex.exp (turn (!s) (planeShape z)) = Complex.exp (turn s (planeShape 0)) :=
    congrArg Subtype.val h
  rw [exp_turn, exp_turn, planeShape_zero, Complex.exp_zero] at h'
  have hexp : Complex.exp (planeShape z) = -1 := by
    cases s <;> simp [flip] at h'
    · rw [neg_eq_iff_eq_neg, inv_eq_iff_eq_inv] at h'
      simpa using h'
    · exact h'
  have h2 := congrArg Complex.re hexp
  obtain ⟨a, b⟩ := im_planeShape_mem (mem_closedBall_zero_iff.1 hz)
  rw [Complex.exp_re, Complex.neg_re, Complex.one_re] at h2
  nlinarith [Real.cos_nonneg_of_mem_Icc ⟨a, b⟩, Real.exp_pos (planeShape z).re]

/-- The two bigons have different classes. -/
theorem bigonClass_ne : bigonClass false ≠ bigonClass true := by
  obtain ⟨f, hf, hf₁, -⟩ := exists_domain false
  obtain ⟨g, hg, -, hg₀⟩ := exists_domain true
  intro h
  have hc := shape_mem_offCurves false (z := 0) (by simp)
  have h1 := (hf _ hc 1).2 (hf₁ _ hc ⟨0, by simp, rfl⟩).symm
  rw [h] at h1
  have := (hg _ hc 1).1 h1
  rw [hg₀ _ hc (centre_notMem false)] at this
  exact one_ne_zero this

/-! ### The chart and the count -/

/-- The exponential onto the annulus is holomorphic. -/
theorem mdifferentiableAt_expPoint (w : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) expPoint w := by
  rw [mdifferentiableAt_iff]
  refine ⟨(Complex.continuous_exp.subtype_mk _).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_def, id_eq, TopologicalSpace.Opens.chartAt_eq]
  exact Complex.differentiable_exp.differentiableAt.differentiableWithinAt

/-- **The chart of a bigon.** -/
theorem exists_shapeChart (s : Bool) : ∃ C : FloerAnalysis.NICE.DiscChart Equator,
    BijOn C.param (closedBall 0 1) (shape s '' closedBall 0 1) ∧
      BijOn C.param (ball 0 1) (shape s '' ball 0 1) ∧
      BijOn C.param (sphere 0 1) (shape s '' sphere 0 1) := by
  have hK : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hF : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  obtain ⟨Ψ, Φ, -, hΦc, hΨ, hΦ, hlt, heq, hΨd, hΦd⟩ := FloerAnalysis.exists_riemann_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (hK ▸ ⟨0, mem_ball_self one_pos⟩) (γ := planeShape) continuousOn_planeShape injOn_planeShape
    (hK ▸ isOpen_planeShape_ball)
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
  set G : ℂ → Equator := fun z => expPoint (turn s (Φ (r z)))
  have hGeq : EqOn G (fun z => expPoint (turn s (Φ z))) (closedBall 0 1) := fun z hz => by
    simp [G, hr z hz]
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (Complex.log (flip s (G z : ℂ))) = z := fun z hz => by
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ z hz
    rw [hGeq hz]
    show Ψ (Complex.log (flip s (expPoint (turn s (Φ z)) : ℂ))) = z
    rw [← he]
    show Ψ (Complex.log (flip s (shape s x : ℂ))) = z
    rw [log_exp_planeShape (mem_closedBall_zero_iff.1 hx), he, h]
  have himage : ∀ t ⊆ closedBall (0 : ℂ) 1, ∀ t', Φ '' t = planeShape '' t' →
      G '' t = shape s '' t' := fun t ht t' h => by
    rw [(hGeq.mono ht).image_eq, ← image_image (fun w => expPoint (turn s w)) Φ, h, image_image]
    rfl
  have hKim : Φ '' closedBall 0 1 = planeShape '' closedBall 0 1 := Subset.antisymm
    (image_subset_iff.2 fun w hw => (hΦ w hw).1)
    fun p hp => ⟨Ψ p, (hΨ p hp).1, (hΨ p hp).2⟩
  have hUim : Φ '' ball 0 1 = planeShape '' ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_ball_zero_iff.2 (hlt p hp), (hΨ p (image_mono ball_subset_closedBall hp)).2⟩
    obtain ⟨⟨x, hx, he⟩, h⟩ := hΦ w (ball_subset_closedBall hw)
    refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun hx1 => ?_), he⟩
    have := heq _ ⟨x, mem_sphere_zero_iff_norm.2 hx1, he⟩
    rw [h] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  have hSim : Φ '' sphere 0 1 = planeShape '' sphere 0 1 := by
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
  refine ⟨⟨G, fun q => Ψ (Complex.log (flip s (q : ℂ))), ?_, ?_, hinv,
    hball ▸ isOpen_shape_ball s, ?_⟩, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk ((Complex.continuous_exp.comp (continuous_turn s)).comp
      (hΦc.comp_continuous hrc hrm)) _
  · intro z hz
    have hΦz : DifferentiableAt ℂ Φ z := hΦd.differentiableAt (isOpen_ball.mem_nhds hz)
    have ht : DifferentiableAt ℂ (fun z => turn s (Φ z)) z := by
      cases s
      · exact hΦz
      · exact hΦz.neg.sub_const _
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (expPoint ∘ fun z => turn s (Φ z)) z :=
      (mdifferentiableAt_expPoint _).comp z (mdifferentiableAt_iff_differentiableAt.2 ht)
    refine (hd.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hGeq (ball_subset_closedBall hw)
  · intro q hq
    rw [hball] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : Equator → ℂ) (shape s x) :=
      (contMDiff_subtype_val (n := ω)).contMDiffAt.mdifferentiableAt (by simp)
    have him : |(planeShape x).im| < π / 2 := by
      have h := abs_lt.1 ((Complex.abs_im_le_norm x).trans_lt (mem_ball_zero_iff.1 hx))
      have := Real.pi_pos
      simp only [planeShape, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add, bigonAngle, abs_lt]
      constructor <;> nlinarith
    have hflip : flip s (shape s x : ℂ) = Complex.exp (planeShape x) := by
      show flip s (Complex.exp (turn s (planeShape x))) = _
      rw [exp_turn, flip_flip]
    have hslit : flip s (shape s x : ℂ) ∈ slitPlane := by
      rw [hflip, mem_slitPlane_iff]
      left
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 him))
    have hfd : DifferentiableAt ℂ (flip s) (shape s x : ℂ) := by
      have := (shape s x).ne_zero
      cases s
      · exact differentiableAt_id
      · exact (differentiableAt_inv this).neg
    have hd : DifferentiableAt ℂ (fun q => Ψ (Complex.log (flip s q))) (shape s x : ℂ) :=
      DifferentiableAt.comp _
        (by rw [log_exp_planeShape (ball_subset_closedBall hx |> mem_closedBall_zero_iff.1)]
            exact hΨd.differentiableAt (isOpen_planeShape_ball.mem_nhds ⟨x, hx, rfl⟩))
        (hfd.clog hslit)
    exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp (shape s x) hval
      ).mdifferentiableWithinAt
  · show BijOn G (closedBall 0 1) (shape s '' closedBall 0 1)
    rw [← himage _ subset_rfl _ hKim]
    exact hinj.bijOn_image
  · show BijOn G (ball 0 1) (shape s '' ball 0 1)
    rw [← hball]
    exact (hinj.mono ball_subset_closedBall).bijOn_image
  · show BijOn G (sphere 0 1) (shape s '' sphere 0 1)
    rw [← himage _ sphere_subset_closedBall _ hSim]
    exact (hinj.mono sphere_subset_closedBall).bijOn_image

/-- The two circles of the crossed diagram as a crossing pair. -/
def curvePair : FloerAnalysis.Cells.CurvePair Equator 1 where
  curve c := if c then fun _ => equatorCircle (-1) (-0) else fun _ => equatorCircle 1 0
  isCurveFamily c := by
    cases c
    · exact (Sutured.Shell.diagram 1 0 (by simp)).isCurveFamily_lower
    · exact (Sutured.Shell.diagram 1 0 (by simp)).isCurveFamily_upper
  crosses _ _ _ _ e := transverse_equatorCircle (a := 1) (b := 0) (by simp) e

/-- **One disk.**  Each bigon has one holomorphic disk up to translation. -/
theorem ncard_unparametrizedModuli_bigonClass (s : Bool) :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus lowerSet) (torus upperSet)
      startPoint finishPoint (bigonClass s)).ncard = 1 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain s
  obtain ⟨C, hK, hU, hS⟩ := exists_shapeChart s
  have hp : FloerAnalysis.NICE.IsParametrisationOf C (shape s) :=
    ⟨continuousOn_shape s, injOn_shape s, hK.image_eq, hS.image_eq⟩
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
  have hx : SymmetricProductSpace.points startPoint =
      shape s (circlePt (-(π / 2)) : ℂ) ::ₘ 0 := by
    rw [coe_circlePt_neg_pi_div_two, ← (point_turn_corners s).1]
    simp [point, shape, SymmetricProductSpace.points_mk]
  have hy : SymmetricProductSpace.points finishPoint =
      shape s (circlePt (π / 2) : ℂ) ::ₘ 0 := by
    rw [coe_circlePt_pi_div_two, ← (point_turn_corners s).2]
    simp [point, shape, SymmetricProductSpace.points_mk]
  have hgen : ∀ θ : ℝ, Real.cos θ = 0 →
      point (θ * I) ∈ torus lowerSet ∩ torus upperSet := fun θ h =>
    ⟨point_mem_torus_iff.2 (by simp [h]), point_mem_upper_iff.2 (by simp [h])⟩
  obtain ⟨M, rfl⟩ := FloerAnalysis.NICE.exists_bigonModel curvePair hp (x := startPoint)
    (y := finishPoint) (hgen _ (by simp)) (hgen _ (by simp)) (φ := bigonClass s) hf hf₁ hf₀
    (t₀ := -(π / 2)) (t₁ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (R := 0) (by simp) hx hy (i := 0) (j := 0)
    (fun ζ hζ => by
      obtain ⟨t, ht, rfl⟩ := hζ
      exact (shape_boundary s (norm_circlePt t)).1
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun ζ hζ => by
      obtain ⟨t, ht, rfl⟩ := hζ
      show _ ∈ range (equatorCircle (-1) (-0))
      rw [neg_zero]
      refine (shape_boundary s (norm_circlePt t)).2 ?_
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at ht
      rw [re_circlePt]
      exact cos_nonpos_of_mem ht)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := norm_eq_one_of_mem s (Or.inl rfl) (mem_closedBall_zero_iff.1 hξ) h
      exact harc h1 (by simpa using h2))
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      change _ ∈ range (equatorCircle (-1) (-0)) at h
      rw [neg_zero] at h
      obtain ⟨h1, h2⟩ := norm_eq_one_of_mem s (Or.inr rfl) (mem_closedBall_zero_iff.1 hξ) h
      exact harc' h1 (by linarith))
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
    exact hO ▸ mem_iUnion₂.2 ⟨bigonClass s, hf, hO'⟩
  · intro O hO'
    rw [← hO] at hO'
    obtain ⟨ψ, hψ, hO''⟩ := mem_iUnion₂.1 hO'
    have h0 : ∀ p : Equator, |cosArg (p : ℂ)| < |logRadius (p : ℂ)| →
        HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p ψ 0 := fun p hp => by
      have hoff : p ∈ FloerAnalysis.offCurves lowerSet upperSet := by
        rw [upperSet_eq]
        rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h <;>
          (have e := mem_range_equatorCircle.1 hk; rw [e] at hp; simp at hp)
      refine (hψ p hoff 0).2 (hf₀ p hoff fun h => ?_).symm
      obtain ⟨z, hz, rfl⟩ := h
      exact absurd (abs_logRadius_shape_le s (mem_closedBall_zero_iff.1 hz)) (not_le.2 hp)
    have hψs : ψ = bigonClass s := by
      obtain ⟨g, hg, -, hg₀⟩ := exists_domain (!s)
      rcases eq_bigonClass_of_holomorphic ⟨O, hO''⟩ h0 with h | h <;> cases s
      · exact h
      · exfalso
        have hc := shape_mem_offCurves true (z := 0) (by simp)
        have h1 := (hψ _ hc 1).2 (hf₁ _ hc ⟨0, by simp, rfl⟩).symm
        rw [h] at h1
        exact one_ne_zero (((hg _ hc 1).1 h1).trans (hg₀ _ hc (centre_notMem true)))
      · exfalso
        have hc := shape_mem_offCurves false (z := 0) (by simp)
        have h1 := (hψ _ hc 1).2 (hf₁ _ hc ⟨0, by simp, rfl⟩).symm
        rw [h] at h1
        exact one_ne_zero (((hg _ hc 1).1 h1).trans (hg₀ _ hc (centre_notMem false)))
      · exact h
    exact hψs ▸ hO''

end FloerTheory.SuturedShellCount
