/-
The circle as a bifold, and the rotation of frames by the angle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The circle as a marked bifold

The circle in all charts by the angle, its trivial bundle with the trivial lift, and the rotation
of the frames by the angle, which has no lift to the quaternions on the whole circle.
-/

noncomputable section

namespace FarTopology.Excision.CircleModel

open scoped Manifold ContDiff Quaternion
open Set
open InstantonWeb InstantonWeb.FlatModel

/-! ### The circle -/

/-- A lift of a loop of the circle to the line moves by `v`. -/
def HasWinding {x : Circle} (γ : Path x x) (v : ℝ) : Prop :=
  ∃ (a b : ℝ) (Γ : Path a b), (∀ t, Circle.exp (Γ t) = γ t) ∧ v = b - a

/-- A path in the circle lifts to the line from any lift of its start. -/
theorem exists_lift {x y : Circle} (γ : Path x y) (a : ℝ) (ha : Circle.exp a = x) :
    ∃ (b : ℝ) (Γ : Path a b), Circle.exp b = y ∧ ∀ t, Circle.exp (Γ t) = γ t := by
  have h0 : γ.toContinuousMap 0 = Circle.exp a := by rw [ha]; exact γ.source
  let G := Circle.isCoveringMap_exp.liftPath γ.toContinuousMap a h0
  have hl := congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap a h0)
  exact ⟨G 1, ⟨G, Circle.isCoveringMap_exp.liftPath_zero .., rfl⟩, (hl 1).trans γ.target,
    fun t => hl t⟩

/-- All lifts of a path in the circle end equally far from their start. -/
theorem shift_eq {x y : Circle} (γ : Path x y) {a b a' b' : ℝ} (Γ : Path a b) (Γ' : Path a' b')
    (h : ∀ t, Circle.exp (Γ t) = γ t) (h' : ∀ t, Circle.exp (Γ' t) = γ t) : b' - a' = b - a := by
  have ha : Circle.exp (a' - a) = 1 := by
    have e := (h' 0).trans (h 0).symm
    rw [Γ'.source, Γ.source] at e
    simp [Circle.exp_sub, e]
  have hc : (fun t => Γ' t - (a' - a)) = Γ := Circle.isCoveringMap_exp.eq_of_comp_eq
    (Γ'.continuous.sub continuous_const) Γ.continuous
    (funext fun t => by simp [Circle.exp_sub, ha, h t, h' t]) 0 (by simp)
  have := congrFun hc 1
  simp at this
  linarith

/-- A loop winds by one angle only. -/
theorem hasWinding_iff {x : Circle} {γ : Path x x} {v : ℝ} (h : HasWinding γ v) (u : ℝ) :
    HasWinding γ u ↔ u = v := by
  obtain ⟨a, b, Γ, hΓ, rfl⟩ := h
  constructor
  · rintro ⟨a', b', Γ', hΓ', rfl⟩
    exact shift_eq γ Γ Γ' hΓ hΓ'
  · rintro rfl
    exact ⟨a, b, Γ, hΓ, rfl⟩

/-- A loop winds by a whole number of turns. -/
theorem exists_winding {x : Circle} (γ : Path x x) : ∃ k : ℤ, HasWinding γ (k * (2 * Real.pi)) := by
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = x := ⟨_, Circle.exp_arg x⟩
  obtain ⟨b, Γ, hb, hΓ⟩ := exists_lift γ a ha
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hb.trans ha.symm)
  exact ⟨k, a, b, Γ, hΓ, by linarith⟩

/-- The winding number. -/
def winding {x : Circle} (γ : Path x x) : ℤ := (exists_winding γ).choose

/-- A lift computes the number of turns. -/
theorem winding_eq {x : Circle} {γ : Path x x} {k : ℤ} (h : HasWinding γ (k * (2 * Real.pi))) :
    winding γ = k := by
  have e := (hasWinding_iff h _).1 (exists_winding γ).choose_spec
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' e

/-- The number of turns is realised by a lift. -/
theorem hasWinding_winding {x : Circle} (γ : Path x x) :
    HasWinding γ (winding γ * (2 * Real.pi)) :=
  (exists_winding γ).choose_spec

/-- The parity of the winding number is invariant under homotopy and change of base point and
adds under composition. -/
theorem winding_parity :
    (∀ (x : Circle) (γ δ : Path x x), Path.Homotopic γ δ → (winding γ : ZMod 2) = winding δ) ∧
      (∀ (x : Circle) (γ δ : Path x x),
        (winding (γ.trans δ) : ZMod 2) = winding γ + winding δ) ∧
      ∀ (x y : Circle) (p : Path x y) (γ : Path y y),
        (winding ((p.trans γ).trans p.symm) : ZMod 2) = winding γ := by
  refine ⟨fun x γ δ h => ?_, fun x γ δ => ?_, fun x y p γ => ?_⟩
  · refine congrArg Int.cast ?_
    obtain ⟨a, b, Γ, hΓ, e⟩ := hasWinding_winding γ
    obtain ⟨b', Δ, -, hΔ⟩ := exists_lift δ a (by rw [← Γ.source, hΓ]; exact γ.source)
    have hb : b' = b := by
      have h0 : γ.toContinuousMap 0 = Circle.exp a := by rw [← Γ.source]; exact (hΓ 0).symm
      have h1 : δ.toContinuousMap 0 = Circle.exp a := by rw [← Δ.source]; exact (hΔ 0).symm
      have eΓ : Γ.toContinuousMap = Circle.isCoveringMap_exp.liftPath γ.toContinuousMap a h0 :=
        (Circle.isCoveringMap_exp.eq_liftPath_iff' h0).2 ⟨funext hΓ, Γ.source⟩
      have eΔ : Δ.toContinuousMap = Circle.isCoveringMap_exp.liftPath δ.toContinuousMap a h1 :=
        (Circle.isCoveringMap_exp.eq_liftPath_iff' h1).2 ⟨funext hΔ, Δ.source⟩
      obtain ⟨F⟩ := h
      have := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ a h0 h1
      rw [← eΓ, ← eΔ] at this
      simpa using this.symm
    subst hb
    exact (winding_eq ⟨a, b', Δ, hΔ, e⟩).symm
  · obtain ⟨a, b, Γ, hΓ, e⟩ := hasWinding_winding γ
    obtain ⟨c, Δ, -, hΔ⟩ := exists_lift δ b (by rw [← Γ.target, hΓ]; exact γ.target)
    have hw : HasWinding δ (c - b) := ⟨b, c, Δ, hΔ, rfl⟩
    have e' := (hasWinding_iff hw _).1 (hasWinding_winding δ)
    show (winding (γ.trans δ) : ZMod 2) = winding γ + winding δ
    rw [← Int.cast_add]
    refine congrArg Int.cast ?_
    refine winding_eq ⟨a, c, Γ.trans Δ, fun t => ?_, ?_⟩
    · simp only [Path.trans_apply]
      split_ifs <;> simp [hΓ, hΔ]
    · push_cast
      linarith
  · refine congrArg Int.cast ?_
    obtain ⟨b, c, Γ, hΓ, e⟩ := hasWinding_winding γ
    obtain ⟨a, P, -, hP⟩ := exists_lift p.symm b (by rw [← Γ.source, hΓ]; exact γ.source)
    refine winding_eq ⟨a, a + (c - b), (P.symm.trans Γ).trans
      ((P.map (f := fun r => r + (c - b)) (by fun_prop)).cast (by ring) rfl), fun t => ?_, ?_⟩
    · have hs : Circle.exp (c - b) = 1 := by rw [← e, Circle.exp_int_mul_two_pi]
      simp only [Path.trans_apply]
      split_ifs <;> simp [hΓ, hP, Circle.exp_add, hs]
    · linarith

/-- The loop once around the circle. -/
def onceAround : Path (1 : Circle) 1 :=
  ((⟨⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩, by simp, by simp⟩ :
    Path (0 : ℝ) (2 * Real.pi)).map Circle.exp.continuous).cast (by simp) (by simp)

/-- The loop once around has odd winding. -/
theorem winding_onceAround : (winding onceAround : ZMod 2) = 1 := by
  have h : winding onceAround = 1 := winding_eq ⟨0, 2 * Real.pi,
    ⟨⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩, by simp, by simp⟩, fun t => rfl, by simp⟩
  simp [h]

/-- A loop that misses a point does not wind. -/
theorem winding_eq_zero {x : Circle} (γ : Path x x) {a : ℝ} (h : Circle.exp a ∉ range γ) :
    winding γ = 0 := by
  obtain ⟨b, c, Γ, hΓ, e⟩ := hasWinding_winding γ
  by_contra hk
  have hint : uIcc b c ⊆ range Γ := (isPreconnected_range Γ.continuous).ordConnected.uIcc_subset
    ⟨0, Γ.source⟩ ⟨1, Γ.target⟩
  have hlen : 2 * Real.pi ≤ |c - b| := by
    rw [← e, abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_left Real.two_pi_pos.le (by exact_mod_cast Int.one_le_abs hk)
  obtain ⟨y, hy, hye⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos a (min b c)
  have hmem : y ∈ uIcc b c := ⟨hy.1, le_trans hy.2.le (by
    rw [← max_sub_min_eq_abs] at hlen
    linarith)⟩
  obtain ⟨t, ht⟩ := hint hmem
  exact h ⟨t, by rw [← hΓ, ht, hye]⟩

/-! ### The rotation by the angle -/

/-- Angles of one point of the circle give one rotation. -/
theorem rotation_periodic {s t : ℝ}
    (h : Circle.exp s = Circle.exp t) : rotation s = rotation t := by
  obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 h
  simp [rotation, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The point of the line. -/
def line (t : ℝ) : Coord 1 := WithLp.toLp 2 fun _ => t

/-- A point of the line is the one with its coordinate. -/
theorem line_coord (x : Coord 1) : line (x 0) = x := coord_ext fun k => by
  fin_cases k; rfl

/-- The chart of the circle by the angle. -/
def angleChart (x : Coord 1) : Circle := Circle.exp (x 0)

/-- The coordinate of the line is continuous. -/
theorem continuous_coord : Continuous fun x : Coord 1 => x 0 := PiLp.continuous_apply 2 _ 0

/-- The chart by the angle is smooth. -/
theorem contMDiff_angleChart : ContMDiff 𝓘(ℝ, Coord 1) (𝓡 1) ∞ angleChart :=
  contMDiff_circleExp.comp
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 => ℝ) (i := 0)).contMDiff

/-- The differential of the chart by the angle is injective. -/
theorem injective_mfderiv_angleChart (x : Coord 1) :
    Function.Injective (mfderiv 𝓘(ℝ, Coord 1) (𝓡 1) angleChart x) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  intro v v' hv
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (angleChart x) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) _).mdifferentiableAt one_ne_zero
  have hc := (contMDiff_angleChart x).mdifferentiableAt (by simp)
  have e := mfderiv_comp (I' := 𝓡 1) x hcoe hc
  have hd : HasFDerivAt (fun y : Coord 1 => (Circle.exp (y 0) : ℂ))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (Complex.I * Complex.exp ((x 0 : ℂ) * Complex.I))) x := by
    have h : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((x 0 : ℂ) * Complex.I)) (x 0) :=
      ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const Complex.I).cexp.congr_deriv (by
        simp; ring)
    refine (h.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w => by simp [mul_comm]
  have h2 : mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, ℂ) (fun y : Coord 1 => (Circle.exp (y 0) : ℂ)) x v =
      mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, ℂ) (fun y : Coord 1 => (Circle.exp (y 0) : ℂ)) x v' := by
    show mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ angleChart) x v =
      mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ angleChart) x v'
    rw [e]
    exact congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (angleChart x)) hv
  rw [mfderiv_eq_fderiv, hd.fderiv] at h2
  have h3 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v) = EuclideanSpace.proj (𝕜 := ℝ) 0 v' :=
    smul_left_injective ℝ (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) h2
  exact coord_ext fun k => by fin_cases k; exact h3

/-- The chart by the angle is open. -/
theorem isOpenMap_angleChart : IsOpenMap angleChart :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
    (IsOpenMap.of_sections fun x => ⟨fun t => line t,
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)).continuousAt,
      line_coord x, fun _ => rfl⟩)

/-- The domain of the angle about `a`. -/
def arc (a : ℝ) : Set (Coord 1) := {x | |x 0 - a| < Real.pi}

/-- A point is in the arc about its coordinate. -/
theorem mem_arc_self (x : Coord 1) : x ∈ arc (x 0) := by simp [arc, Real.pi_pos]

/-- Arcs are open. -/
theorem isOpen_arc (a : ℝ) : IsOpen (arc a) :=
  isOpen_lt ((continuous_coord.sub continuous_const).abs) continuous_const

/-- On one arc the angle determines the point. -/
theorem exp_coord_inj {a : ℝ} {x y : Coord 1} (hx : x ∈ arc a) (hy : y ∈ arc a)
    (h : Circle.exp (x 0) = Circle.exp (y 0)) : x = y := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hx' := abs_lt.1 (show |x 0 - a| < Real.pi from hx)
  have hy' := abs_lt.1 (show |y 0 - a| < Real.pi from hy)
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  refine coord_ext fun i => ?_
  fin_cases i
  simpa [hk0] using hk

/-- The circle as a bifold without singular points, in all charts by the angle. -/
def circleAtlas : BifoldAtlas 1 (𝓡 1) Circle ∅ where
  Index := ℝ
  axes _ := ∅
  card_axes _ := by simp
  domain := arc
  isOpen_domain := isOpen_arc
  stable_domain _ _s hs _x hx := by simpa [mem_signGroup_empty.1 hs] using hx
  chart _ := angleChart
  continuousOn_chart _ := (Circle.exp.continuous.comp continuous_coord).continuousOn
  isOpen_image _ U hU _ := isOpenMap_angleChart U hU
  chart_eq_iff a x hx y hy := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using (exp_coord_inj hx hy h).symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨(Complex.arg (p : ℂ)), line (Complex.arg
      (p : ℂ)), by simp [arc, line, Real.pi_pos],
    by simp [angleChart, line, Circle.exp_arg]⟩
  contMDiffAt_chart _ x _ _ := contMDiff_angleChart x
  bijective_mfderiv _ x _ _ := by
    refine ⟨injective_mfderiv_angleChart x, fun w => ?_⟩
    let L : Coord 1 →L[ℝ] Coord 1 := mfderiv 𝓘(ℝ, Coord 1) (𝓡 1) angleChart x
    have hinj : Function.Injective L := injective_mfderiv_angleChart x
    have hne : L (line 1) 0 ≠ 0 := fun h0 => by
      have hz : L (line 1) = L 0 := coord_ext fun k => by fin_cases k; simpa using h0
      have := congrArg (fun v : Coord 1 => v 0) (hinj hz)
      simp [line] at this
    obtain ⟨w', hw'⟩ : ∃ w' : Coord 1, w' = w := ⟨w, rfl⟩
    refine ⟨((w' 0 / L (line 1) 0) • line 1 : Coord 1), ?_⟩
    show L ((w' 0 / L (line 1) 0) • line 1) = w
    rw [← hw']
    rw [map_smul]
    refine coord_ext fun k => ?_
    fin_cases k
    simp [hne]
  exists_lift a b x hx y hy h := by
    refine ⟨arc a ∩ (fun r => r + (y - x)) ⁻¹' arc b, fun r => r + (y - x),
      (isOpen_arc a).inter ((isOpen_arc b).preimage (by fun_prop)), ⟨hx, by simpa using hy⟩,
      inter_subset_left, by simp, fun r hr => hr.2, (contDiff_id.add contDiff_const).contDiffOn,
      fun r _ => ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.symm
    exact Circle.exp_eq_exp.2 ⟨k, by
      show r 0 + (y 0 - x 0) = r 0 + k * (2 * Real.pi)
      linarith⟩

/-- The trivial bundle on the circle. -/
def circleBundle : BifoldBundle circleAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- Its trivial lift. -/
def circleLift : SpinLift circleBundle (univ \ (∅ ∪ ∅)) where
  pieces := range fun a => (a, arc a)
  isOpen_piece := by
    rintro p ⟨a, rfl⟩
    exact ⟨isOpen_arc a, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := ⟨((Complex.arg (m : ℂ)), arc (Complex.arg (m : ℂ))), ⟨(Complex.arg
      (m : ℂ)), rfl⟩, line (Complex.arg (m : ℂ)),
    by simp [arc, line, Real.pi_pos], by simp [circleAtlas, angleChart, line, Circle.exp_arg]⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The rotation of the frames by the angle. -/
def turnFrames : FrameZeroForm circleAtlas := fun _ x => rotation (x 0)

/-- The quaternion over the rotation by `t`. -/
def halfAngle (t : ℝ) : ℍ[ℝ] := ⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩

/-- The real part of the half angle. -/
theorem halfAngle_re (t : ℝ) : (halfAngle t).re = Real.cos (t / 2) := rfl
/-- The first imaginary part of the half angle. -/
theorem halfAngle_imI (t : ℝ) : (halfAngle t).imI = Real.sin (t / 2) := rfl
/-- The second imaginary part of the half angle vanishes. -/
theorem halfAngle_imJ (t : ℝ) : (halfAngle t).imJ = 0 := rfl
/-- The third imaginary part of the half angle vanishes. -/
theorem halfAngle_imK (t : ℝ) : (halfAngle t).imK = 0 := rfl

/-- The half angle is continuous. -/
theorem continuous_halfAngle : Continuous halfAngle := by
  have : halfAngle = fun t => Real.cos (t / 2) • (1 : ℍ[ℝ]) + Real.sin (t / 2) • unitI := by
    funext t
    ext <;> simp [halfAngle, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  rw [this]
  fun_prop

/-- The half angle lifts the rotation by the angle. -/
theorem liftsRotation_halfAngle (t : ℝ) : LiftsRotation (halfAngle t) (rotation t) := by
  refine ⟨?_, fun v => ?_⟩
  · have h := Quaternion.normSq_eq_norm_mul_self (halfAngle t)
    rw [Quaternion.normSq_def'] at h
    simp only [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK] at h
    nlinarith [Real.cos_sq_add_sin_sq (t / 2), norm_nonneg (halfAngle t)]
  · have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      rw [← Real.cos_two_mul', mul_div_cancel₀ t two_ne_zero]
    have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ t two_ne_zero]
    have h1 := Real.cos_sq_add_sin_sq (t / 2)
    ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, rotation,
        ofMatrix_apply, Fin.sum_univ_three, im_re, im_imI, im_imJ,
      im_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hc, hs]
    all_goals first | linear_combination (v 0) * h1 | linear_combination -(v 0) * h1 | ring

/-- A whole turn negates the half angle. -/
theorem halfAngle_add_two_pi (t : ℝ) : halfAngle (t + 2 * Real.pi) = -halfAngle t := by
  have e : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, e, Real.cos_add_pi,
      Real.sin_add_pi]

/-- Two quaternions over one rotation differ by a sign. -/
theorem eq_or_neg_of_lifts {q q' : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h)
    (hq' : LiftsRotation q' h) : q = q' ∨ q = -q' := by
  have unit : ∀ {a : ℍ[ℝ]}, ‖a‖ = 1 → star a * a = 1 ∧ a * star a = 1 := fun {a} ha => by
    constructor <;>
      simp [Quaternion.star_mul_self, Quaternion.self_mul_star,
        Quaternion.normSq_eq_norm_mul_self, ha]
  obtain ⟨hu, hu'⟩ := unit hq.1
  obtain ⟨hv, hv'⟩ := unit hq'.1
  have hc : ∀ v, star q' * q * imQuaternion v = imQuaternion v * (star q' * q) := fun v => by
    have e := congrArg (fun z => star q' * z * q) ((hq.2 v).symm.trans (hq'.2 v))
    simpa only [mul_assoc, hu, hv, mul_one, ← mul_assoc (star q') q', one_mul] using e
  have a1 := congrArg QuaternionAlgebra.imJ (hc (EuclideanSpace.single 0 1))
  have a2 := congrArg QuaternionAlgebra.imK (hc (EuclideanSpace.single 0 1))
  have a3 := congrArg QuaternionAlgebra.imK (hc (EuclideanSpace.single 1 1))
  simp [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, im_re, im_imI, im_imJ,
    im_imK] at a1 a2 a3
  have hre : star q' * q = ((star q' * q).re : ℍ[ℝ]) := by
    ext <;> simp <;> linarith
  have hn : (star q' * q).re ^ 2 = 1 := by
    have := congrArg (fun z : ℍ[ℝ] => ‖z‖) hre
    simp only [norm_mul, norm_star, hq.1, hq'.1, mul_one, Quaternion.norm_coe,
      Real.norm_eq_abs] at this
    rw [← sq_abs, ← this, one_pow]
  have hqq : q = q' * (star q' * q) := by rw [← mul_assoc, hv', one_mul]
  rcases sq_eq_one_iff.1 hn with e | e <;> rw [hre, e] at hqq
  · exact Or.inl (by simpa using hqq)
  · exact Or.inr (by simpa using hqq)

/-- The rotation by the angle has no lift on the whole circle. -/
theorem not_isCompatible_turn : ¬ circleLift.IsCompatible circleLift univ turnFrames := by
  rintro ⟨u, h1, h2, h3⟩
  let g : ℝ → ℍ[ℝ] := fun t => u (t, arc t) (t, arc t) (line t) (line t)
  have hm : ∀ t, line t ∈ arc t := fun t => by simp [arc, line, Real.pi_pos]
  have hl : ∀ t, LiftsRotation (g t) (rotation t) := fun t => by
    simpa [g, circleBundle, turnFrames, line] using
      h1 _ ⟨t, rfl⟩ _ ⟨t, rfl⟩ _ (hm t) _ (hm t) rfl (mem_univ _)
  have heq : ∀ t a (y : Coord 1), y ∈ arc a → angleChart (line t) = angleChart y →
      u (a, arc a) (a, arc a) y y = g t := fun t a y hy e => by
    have := h2 _ ⟨t, rfl⟩ _ ⟨a, rfl⟩ _ ⟨t, rfl⟩ _ ⟨a, rfl⟩ _ (hm t) _ hy _ (hm t) _ hy e rfl e
      (mem_univ _)
    simpa [circleLift, g] using this
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t => by
    have hc := h3 (t, arc t) ⟨t, rfl⟩ (t, arc t) ⟨t, rfl⟩ (arc t) id
      ⟨isOpen_arc t, subset_rfl, fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩
    have hset : {r ∈ arc t ∩ arc t | id r ∈ arc t ∧ circleAtlas.chart t r ∈ univ} = arc t := by
      ext r; simp
    rw [hset] at hc
    have hline : Continuous line := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuous_id)
    refine ((hc.continuousAt ((isOpen_arc t).mem_nhds (hm t))).comp hline.continuousAt).congr ?_
    filter_upwards [((isOpen_arc t).preimage hline).mem_nhds (hm t)] with s hs
    exact heq s t (line s) hs rfl
  have hper : g (2 * Real.pi) = g 0 := by
    refine (heq 0 (2 * Real.pi) (line (2 * Real.pi)) (hm _) ?_)
    simp [angleChart, line]
  have hneg : ∀ t, g t = halfAngle t ∨ g t = -halfAngle t := fun t =>
    eq_or_neg_of_lifts (hl t) (liftsRotation_halfAngle t)
  let r : ℝ → ℝ := fun t => (g t * star (halfAngle t)).re
  have hr : ∀ t, r t = 1 ∨ r t = -1 := fun t => by
    have h := Real.cos_sq_add_sin_sq (t / 2)
    rcases hneg t with e | e
    · left; simp [r, e, halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK,
        Quaternion.re_mul]; linarith
    · right; simp [r, e, halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK,
        Quaternion.re_mul]; linarith
  have hrc : Continuous r := Quaternion.continuous_re.comp (hg.mul continuous_halfAngle.star)
  have hflip : r (2 * Real.pi) = -r 0 := by
    have e : halfAngle (2 * Real.pi) = -halfAngle 0 := by
      simpa using halfAngle_add_two_pi 0
    simp [r, hper, e]
    ring
  rcases hr 0 with h0 | h0
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' Real.two_pi_pos.le hrc.continuousOn
      (show (0 : ℝ) ∈ Icc (r (2 * Real.pi)) (r 0) by rw [hflip, h0]; norm_num)
    rcases hr t with e | e <;> simp [ht] at e
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc Real.two_pi_pos.le hrc.continuousOn
      (show (0 : ℝ) ∈ Icc (r 0) (r (2 * Real.pi)) by rw [hflip, h0]; norm_num)
    rcases hr t with e | e <;> simp [ht] at e

/-- Off a point the rotation by the angle lifts. -/
theorem isCompatible_turn {N : Set Circle} {a : ℝ} (ha : Circle.exp a ∉ N) :
    circleLift.IsCompatible circleLift N turnFrames := by
  refine ⟨fun _ _ x _ => halfAngle (toIocMod Real.two_pi_pos a (x 0)), ?_, ?_, ?_⟩
  · intro p _ q _ x _ y _ _ _
    have e : rotation (toIocMod Real.two_pi_pos a (x 0)) = rotation (x 0) :=
      rotation_periodic (Circle.exp_eq_exp.2 ⟨-toIocDiv Real.two_pi_pos a (x 0), by
        have := self_sub_toIocMod Real.two_pi_pos a (x 0)
        rw [zsmul_eq_mul] at this
        push_cast
        linarith⟩)
    simpa [circleBundle, turnFrames, e] using
      liftsRotation_halfAngle (toIocMod Real.two_pi_pos a (x 0))
  · intro p _ p' _ q _ q' _ x _ x' _ y _ y' _ e1 _ _ _
    have hk : toIocMod Real.two_pi_pos a (x' 0) = toIocMod Real.two_pi_pos a (x 0) := by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (e1 : Circle.exp (x 0) = Circle.exp (x' 0)).symm
      rw [hk, ← zsmul_eq_mul, toIocMod_add_zsmul]
    simp [circleLift, hk]
  · intro p _ q _ U ψ _ r hr
    refine ((continuous_halfAngle.continuousAt.comp (continuousAt_toIocMod Real.two_pi_pos a
      ?_)).comp continuous_coord.continuousAt).continuousWithinAt
    intro hmod
    obtain ⟨k, hk⟩ := (AddCommGroup.modEq_iff_eq_add_zsmul).1 hmod
    exact ha (by
      have := hr.2.2
      rwa [show circleAtlas.chart p.1 r = Circle.exp a by
        show Circle.exp (r 0) = _
        exact Circle.exp_eq_exp.2 ⟨-k, by rw [hk, zsmul_eq_mul]; push_cast; ring⟩] at this)

/-- The connection with the constant component `c` times the generator. -/
def constantForm (c : ℝ) : FrameOneForm circleAtlas :=
  fun a x _ => open Classical in if x ∈ arc a then c • generator else 0

/-- The differential of the exponential of the coordinate. -/
theorem hasFDerivAt_exp_coord (x : Coord 1) :
    HasFDerivAt (fun y : Coord 1 => (Circle.exp (y 0) : ℂ))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (Complex.I * Complex.exp ((x 0 : ℂ) * Complex.I))) x := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((x 0 : ℂ) * Complex.I)) (x 0) :=
    ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const Complex.I).cexp.congr_deriv (by
      simp; ring)
  refine (h.hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun w => by simp [mul_comm]

/-- A change of charts of the circle has Jacobian one. -/
theorem jacobian_lift {a b : ℝ} {U : Set (Coord 1)} {ψ : Coord 1 → Coord 1}
    (hl : circleAtlas.IsLift a b U ψ) {r : Coord 1} (hr : r ∈ U) : jacobian ψ r 0 0 = 1 := by
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.differentiableOn (by simp)).differentiableAt (hl.1.mem_nhds hr)
  have h1 := (hasFDerivAt_exp_coord (ψ r)).comp r hψ.hasFDerivAt
  have h2 : HasFDerivAt ((fun y : Coord 1 => (Circle.exp (y 0) : ℂ)) ∘ ψ)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (Complex.I * Complex.exp ((r 0 : ℂ) * Complex.I))) r :=
    (hasFDerivAt_exp_coord r).congr_of_eventuallyEq (by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact congrArg Subtype.val (hl.2.2.2.2 q hq : Circle.exp (ψ q 0) = Circle.exp (q 0)))
  have h := DFunLike.congr_fun (h1.unique h2) (EuclideanSpace.single 0 1)
  have e : Complex.exp ((ψ r 0 : ℂ) * Complex.I) = Complex.exp ((r 0 : ℂ) * Complex.I) := by
    rw [← Circle.coe_exp, ← Circle.coe_exp]
    exact congrArg Subtype.val (hl.2.2.2.2 r hr : Circle.exp (ψ r 0) = Circle.exp (r 0))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, e] at h
  have := smul_left_injective ℝ (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) h
  simpa [jacobian] using this

/-- Constant forms are connections of the trivial bundle. -/
theorem isConnection_constantForm (c : ℝ) : circleBundle.IsConnection (constantForm c) := by
  refine ⟨fun a μ => (contDiffOn_const (c := c • generator)).congr fun x hx => if_pos hx,
    fun a x hx => funext fun _ => if_neg hx, fun a x μ => ?_,
    fun a b U ψ hl r hr _ μ => ?_⟩
  · unfold constantForm
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · fin_cases μ
    simp [circleBundle, constantForm, jacobian_lift hl hr,
      if_pos (show r ∈ arc a from hl.2.1 hr), if_pos (show ψ r ∈ arc b from hl.2.2.1 hr), pderiv]

/-- The product connection and the constant one, with the trivial marking. -/
def circleConnection (c : ℝ) : MarkedConnection circleAtlas univ ∅ where
  bundle := circleBundle
  form := constantForm c
  isConnection := isConnection_constantForm c
  spin := circleLift
  isMarking := ⟨rfl, fun m hm => absurd hm.1.1 (notMem_empty m)⟩

/-- The turn carries the product connection to the one with component minus one. -/
theorem carries_turn : Carries turnFrames (constantForm 0) (constantForm (-1)) := by
  intro a x hx μ
  fin_cases μ
  have hd : pderiv 0 (fun y : Coord 1 => rotation (y 0)) x = generator * rotation (x 0) := by
    have h := (hasDerivAt_rotation (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    rw [pderiv]
    erw [h.fderiv]
    simp
  show constantForm (-1) a x 0 * rotation (x 0) =
    rotation (x 0) * constantForm 0 a x 0 - pderiv 0 (fun y : Coord 1 => rotation (y 0)) x
  rw [hd]
  have ha : x ∈ arc a := hx
  simp only [constantForm, if_pos ha]
  refine ContinuousLinearMap.ext fun v => ?_
  simp

/-- The turn is an automorphism of the bundle. -/
theorem isBundleIso_turn : circleBundle.IsBundleIso circleBundle turnFrames := by
  refine ⟨fun a => ?_, fun a x _ => isRotation_rotation _, fun a b x y _ _ e => ?_⟩
  · have hc : ContDiff ℝ ∞ rotation := by
      rw [show rotation = fun s => _ from funext rotation_eq]
      exact (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
        (Real.contDiff_sin.smul contDiff_const)
    exact (hc.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 => ℝ)
      (i := 0))).contDiffOn
  · show (1 : End3) * rotation (x 0) = rotation (y 0) * 1
    rw [one_mul, mul_one]
    exact rotation_periodic e

end FarTopology.Excision.CircleModel

end
