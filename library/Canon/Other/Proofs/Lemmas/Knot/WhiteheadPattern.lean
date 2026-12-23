import Canon.Other.Proofs.Knot.Sphere.WhiteheadDouble
import Canon.Other.Proofs.Lemmas.Knot.SolidTorusPattern
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Whitehead pattern is a satellite pattern

The pattern is an embedded null-homotopic curve with a tubular neighbourhood. In the universal
cover it lifts to closed curves, each linking the next, so it lies in no ball.
-/

noncomputable section

open Topology Real Set
open scoped unitInterval

namespace Canon

/-- The point of the plane with the given coordinates. -/
def complexPair (a b : ℝ) : ℂ := ⟨a, b⟩

@[simp] lemma complexPair_re (a b : ℝ) : (complexPair a b).re = a := rfl

@[simp] lemma complexPair_im (a b : ℝ) : (complexPair a b).im = b := rfl

@[fun_prop]
lemma continuous_complexPair {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => complexPair (f x) (g x) := by
  have : (fun x => complexPair (f x) (g x)) =
      fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [this]; fun_prop

/-- A lift of the Whitehead pattern to the universal cover, as a curve on the circle. -/
def whiteheadLift (z : Circle) : ℝ × ℂ :=
  (4 * π / 3 * (z : ℂ).im, complexPair ((z : ℂ).im * (z : ℂ).re / 4) ((z : ℂ).re / 2))

lemma continuous_whiteheadLift : Continuous whiteheadLift := by
  unfold whiteheadLift; fun_prop

lemma whiteheadLift_norm_le (z : Circle) : ‖(whiteheadLift z).2‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le
  have h2 : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  simp only [whiteheadLift, complexPair_re, complexPair_im, abs_div, abs_mul]
  norm_num
  nlinarith [abs_nonneg (z : ℂ).im, abs_nonneg (z : ℂ).re]

/-- The Whitehead pattern as a closed curve. -/
def whiteheadCurve : C(Circle, SolidTorus) :=
  ⟨fun z => (Circle.exp (whiteheadLift z).1,
    ⟨(whiteheadLift z).2, mem_closedBall_zero_iff.2 (whiteheadLift_norm_le z)⟩),
    (Circle.exp.continuous.comp (continuous_fst.comp continuous_whiteheadLift)).prodMk
      ((continuous_snd.comp continuous_whiteheadLift).subtype_mk _)⟩

lemma whiteheadPattern_eq_range : whiteheadPattern = Set.range whiteheadCurve := by
  have h : ∀ t : ℝ, (Circle.exp (4 * π / 3 * Real.sin (2 * π * t)), whiteheadDisc t) =
      whiteheadCurve (Circle.exp (2 * π * t)) := fun t => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [whiteheadCurve, whiteheadLift, Circle.coe_exp, -Complex.ofReal_mul,
        -Complex.ofReal_ofNat, Complex.exp_ofReal_mul_I_im]
    · apply Complex.ext <;>
        simp [whiteheadCurve, whiteheadLift, whiteheadDisc, Circle.coe_exp, -Complex.ofReal_mul,
          -Complex.ofReal_ofNat, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (h t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨a / (2 * π), (h _).trans ?_⟩
    congr 2
    field_simp [Real.pi_ne_zero]

/-! ### The tube about the pattern -/

/-- Coordinates `(ζ, b)` on the universal cover in which a lift of the pattern is the unit
circle of the plane `b = 0`. -/
def whiteheadStraighten : ℂ × ℝ ≃ₜ ℝ × ℂ where
  toFun p := (4 * π / 3 * p.1.im,
    complexPair (p.1.im * p.1.re / 4 + p.2) (p.1.re / 2))
  invFun q := (complexPair (2 * q.2.im) (3 * q.1 / (4 * π)),
    q.2.re - 3 * q.1 / (4 * π) * (2 * q.2.im) / 4)
  left_inv p := by
    have := Real.pi_ne_zero
    refine Prod.ext (Complex.ext (by simp; ring) (by simp; field_simp)) ?_
    simp; field_simp; ring
  right_inv q := by
    have := Real.pi_ne_zero
    refine Prod.ext (by simp [field]) (Complex.ext (by simp) (by simp))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Polar coordinates about the unit circle of the plane, with the height. -/
def whiteheadPolar : OpenPartialHomeomorph (Circle × ℂ) (ℂ × ℝ) where
  toFun p := (((1 + p.2.re : ℝ) : ℂ) * (p.1 : ℂ), p.2.im)
  invFun q := (Circle.exp (Complex.arg q.1),
    complexPair (‖q.1‖ - 1) q.2)
  source := {p | -1 < p.2.re}
  target := {q | q.1 ≠ 0}
  map_source' p (hp : -1 < p.2.re) := by
    show ((1 + p.2.re : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (Circle.coe_ne_zero _)
  map_target' q (hq : q.1 ≠ 0) := by
    have : 0 < ‖q.1‖ := norm_pos_iff.2 hq
    show -1 < ‖q.1‖ - 1
    linarith
  left_inv' p (hp : -1 < p.2.re) := by
    have h1 : 0 < 1 + p.2.re := by linarith
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only
      rw [Complex.arg_real_mul _ h1, Circle.exp_arg]
    · show ‖((1 + p.2.re : ℝ) : ℂ) * (p.1 : ℂ)‖ - 1 = p.2.re
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, Circle.norm_coe]
      ring
    · simp
  right_inv' q (hq : q.1 ≠ 0) := by
    refine Prod.ext ?_ (by simp)
    simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (by fun_prop))
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h : ∀ q : ℂ × ℝ, q.1 ≠ 0 → (Circle.exp q.1.arg : ℂ) = q.1 / (‖q.1‖ : ℂ) := fun q hq => by
      rw [eq_div_iff (by simpa using hq), mul_comm, Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
    refine ContinuousOn.congr ?_ fun q hq => h q hq
    exact continuousOn_fst.div (by fun_prop) fun q hq => by simpa using hq

/-- A narrow disc. -/
def narrowDisc : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 (1 / 40)

lemma norm_narrowDisc_lt (w : ℂ) : ‖narrowDisc w‖ < 1 / 40 := by
  have h := narrowDisc.map_source (x := w) (by simp [narrowDisc])
  rwa [narrowDisc, OpenPartialHomeomorph.univBall_target _ (by norm_num),
    mem_ball_zero_iff] at h

/-- An open tube about the Whitehead pattern. -/
def whiteheadTubeMap (p : Circle × ℂ) : Circle × ℂ :=
  Prod.map Circle.exp id (whiteheadStraighten (whiteheadPolar (p.1, narrowDisc p.2)))

/-- Two points near the unit circle of the coordinates that have the same image downstairs
differ by no translation. -/
lemma eq_zero_of_whitehead_relations {X X' Y a a' b b' : ℝ} {k : ℤ}
    (hX : X = X' + 3 / 2 * k) (h : Y ^ 2 + X ^ 2 = (1 + a) ^ 2)
    (h' : Y ^ 2 + X' ^ 2 = (1 + a') ^ 2) (hre : X * Y / 4 + b = X' * Y / 4 + b')
    (ha : -(1 / 40) < a ∧ a < 1 / 40) (ha' : -(1 / 40) < a' ∧ a' < 1 / 40)
    (hb : -(1 / 40) < b ∧ b < 1 / 40) (hb' : -(1 / 40) < b' ∧ b' < 1 / 40) : k = 0 := by
  by_contra hk0
  have hr : ∀ c : ℝ, -(1 / 40) < c → c < 1 / 40 →
      19 / 20 * (19 / 20) ≤ (1 + c) ^ 2 ∧ (1 + c) ^ 2 < (21 / 20) ^ 2 := fun c h1 h2 =>
    ⟨by rw [← sq]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2,
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero⟩
  obtain ⟨r1, r1'⟩ := hr a ha.1 ha.2
  obtain ⟨r2, r2'⟩ := hr a' ha'.1 ha'.2
  have hY2 := sq_nonneg Y
  have hb21 : |X| < 21 / 20 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  have hb22 : |X'| < 21 / 20 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  rw [abs_lt] at hb21 hb22
  have hk1 : k = 1 ∨ k = -1 := by
    have h3 : (k : ℝ) < 2 := by linarith only [hX, hb21.2, hb22.1]
    have h4 : -2 < (k : ℝ) := by linarith only [hX, hb21.1, hb22.2]
    have : k < 2 := by exact_mod_cast h3
    have : -2 < k := by exact_mod_cast h4
    omega
  have hkY : 3 / 8 * (k : ℝ) * Y = b' - b := by
    rw [hX] at hre
    linear_combination hre
  have hY1 : Y ^ 2 ≤ (1 / 6) ^ 2 := by
    refine sq_le_sq.2 (le_trans ?_ (le_abs_self _))
    rw [abs_le]
    rcases hk1 with rfl | rfl <;> push_cast at hkY <;> constructor <;>
      linarith only [hkY, hb.1, hb.2, hb'.1, hb'.2]
  have hfar : ∀ x : ℝ, 19 / 20 * (19 / 20) - 1 / 36 ≤ x ^ 2 → x ≤ -(9 / 10) ∨ 9 / 10 ≤ x := by
    intro x hx
    rcases le_total 0 x with h0 | h0
    · refine Or.inr (le_of_pow_le_pow_left₀ two_ne_zero h0 ?_)
      linarith only [hx]
    · refine Or.inl (le_neg.1 (le_of_pow_le_pow_left₀ two_ne_zero (neg_nonneg.2 h0) ?_))
      rw [neg_sq]
      linarith only [hx]
  norm_num at hY1
  rcases hfar X (by linarith only [h, r1, hY1]) with f1 | f1 <;>
    rcases hfar X' (by linarith only [h', r2, hY1]) with f2 | f2 <;>
    rcases hk1 with rfl | rfl <;> push_cast at hX <;>
    linarith only [hX, f1, f2, hb21.1, hb21.2, hb22.1, hb22.2]

lemma whiteheadTubeMap_injective : Function.Injective whiteheadTubeMap := by
  have hb : ∀ w, |(narrowDisc w).re| < 1 / 40 ∧ |(narrowDisc w).im| < 1 / 40 := fun w =>
    ⟨(Complex.abs_re_le_norm _).trans_lt (norm_narrowDisc_lt w),
      (Complex.abs_im_le_norm _).trans_lt (norm_narrowDisc_lt w)⟩
  rintro ⟨z, w⟩ ⟨z', w'⟩ e
  set q := whiteheadPolar (z, narrowDisc w) with hq
  set q' := whiteheadPolar (z', narrowDisc w') with hq'
  have e' : Prod.map Circle.exp id (whiteheadStraighten q) =
      Prod.map Circle.exp id (whiteheadStraighten q') := e
  simp only [whiteheadStraighten, Prod.map, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    Prod.mk.injEq, id] at e'
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'.1
  have hre := congrArg Complex.re e'.2
  have him := congrArg Complex.im e'.2
  simp at hre him
  have hX : q.1.im = q'.1.im + 3 / 2 * k := by
    apply mul_left_cancel₀ (show (4 * π / 3 : ℝ) ≠ 0 by positivity)
    rw [hk]; ring
  have key : ∀ z w, (whiteheadPolar (z, narrowDisc w)).1.re ^ 2 +
      (whiteheadPolar (z, narrowDisc w)).1.im ^ 2 = (1 + (narrowDisc w).re) ^ 2 := fun z w => by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    simp [whiteheadPolar]
    linear_combination (1 + (narrowDisc w).re) ^ 2 * h
  have h := key z w
  have h' := key z' w'
  rw [← hq] at h
  rw [← hq'] at h'
  have hqb : q.2 = (narrowDisc w).im := rfl
  have hqb' : q'.2 = (narrowDisc w').im := rfl
  rw [hqb, hqb'] at hre
  obtain ⟨ha, hb1⟩ := hb w
  obtain ⟨ha', hb2⟩ := hb w'
  rw [abs_lt] at ha hb1 ha' hb2
  have hY : q.1.re = q'.1.re := by linarith
  obtain rfl : k = 0 := by
    rw [← hY] at h'
    exact eq_zero_of_whitehead_relations hX h h' (by rw [← hY] at hre; exact hre)
      ha ha' hb1 hb2
  rw [Int.cast_zero, mul_zero, add_zero] at hX
  have hq1 : q.1 = q'.1 := Complex.ext hY hX
  have hq2 : q.2 = q'.2 := by
    rw [hqb, hqb']; rw [hY, hX] at hre; linarith
  have hsrc : ∀ z w, ((z, narrowDisc w) : Circle × ℂ) ∈ whiteheadPolar.source := fun z w => by
    show -1 < (narrowDisc w).re
    linarith [(abs_lt.1 (hb w).1).1]
  have := whiteheadPolar.injOn (hsrc z w) (hsrc z' w') (Prod.ext hq1 hq2)
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 (narrowDisc.injOn (by simp [narrowDisc]) (by simp [narrowDisc]) this.2)

lemma isOpenEmbedding_whiteheadTubeMap : IsOpenEmbedding whiteheadTubeMap := by
  have hd : IsOpenEmbedding narrowDisc := narrowDisc.isOpenEmbedding (by simp [narrowDisc])
  have hmaps : ∀ p : Circle × ℂ, Prod.map id narrowDisc p ∈ whiteheadPolar.source := fun p => by
    show -1 < (narrowDisc p.2).re
    linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (norm_narrowDisc_lt p.2))).1]
  have hopen : IsOpenMap fun p : Circle × ℂ => whiteheadPolar (Prod.map id narrowDisc p) := by
    intro s hs
    have := whiteheadPolar.isOpen_image_of_subset_source
      ((IsOpenMap.id.prodMap hd.isOpenMap) s hs) (Set.image_subset_iff.2 fun p _ => hmaps p)
    rwa [← Set.image_comp] at this
  have hcont : Continuous fun p : Circle × ℂ => whiteheadPolar (Prod.map id narrowDisc p) :=
    whiteheadPolar.continuousOn.comp_continuous (continuous_id.prodMap hd.continuous) hmaps
  exact .of_continuous_injective_isOpenMap
    ((Circle.exp.continuous.prodMap continuous_id).comp (whiteheadStraighten.continuous.comp hcont))
    whiteheadTubeMap_injective
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).comp
      (whiteheadStraighten.isOpenMap.comp hopen))

lemma whiteheadTubeMap_mem (p : Circle × ℂ) :
    (whiteheadTubeMap p).2 ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  obtain ⟨ha1, ha2⟩ := abs_lt.1
    ((Complex.abs_re_le_norm _).trans_lt (norm_narrowDisc_lt p.2))
  have hb := (Complex.abs_im_le_norm _).trans_lt (norm_narrowDisc_lt p.2)
  have hx : |(p.1 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  have hy : |(p.1 : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [whiteheadTubeMap, whiteheadStraighten, whiteheadPolar, Prod.map]
  rw [abs_le] at hx hy
  rw [abs_lt] at hb
  set r := 1 + (narrowDisc p.2).re
  have h1 : |r * (p.1 : ℂ).im * (r * (p.1 : ℂ).re) / 4 + (narrowDisc p.2).im| ≤ 2 / 5 := by
    have hs : |r * (p.1 : ℂ).im * (r * (p.1 : ℂ).re)| ≤ 21 / 20 * (21 / 20) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num) <;> rw [abs_le] <;>
        constructor <;> nlinarith
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  have h2 : |r * (p.1 : ℂ).re / 2| ≤ 3 / 5 := by
    rw [abs_le]; constructor <;> nlinarith
  linarith

lemma isTameKnot_whiteheadPattern : IsTameKnot whiteheadPattern := by
  let g : Circle × ℂ → SolidTorus :=
    fun p => ((whiteheadTubeMap p).1, ⟨(whiteheadTubeMap p).2, whiteheadTubeMap_mem p⟩)
  have hg : IsOpenEmbedding g := by
    have hi : IsEmbedding (Prod.map id Subtype.val : SolidTorus → Circle × ℂ) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    refine ⟨hi.of_comp_iff.1 isOpenEmbedding_whiteheadTubeMap.isEmbedding, ?_⟩
    have : Set.range g = Prod.map id Subtype.val ⁻¹' Set.range whiteheadTubeMap := by
      ext q
      exact ⟨fun ⟨p, hp⟩ => ⟨p, by rw [← hp]; rfl⟩, fun ⟨p, hp⟩ => ⟨p, hi.injective hp⟩⟩
    rw [this]
    exact isOpenEmbedding_whiteheadTubeMap.isOpen_range.preimage hi.continuous
  refine ⟨fun q => g (q.1, q.2), ⟨g, hg, fun _ => rfl⟩, ?_⟩
  rw [whiteheadPattern_eq_range, tubeCore]
  refine congrArg Set.range (funext fun z => ?_)
  have h0 : narrowDisc 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  refine Prod.ext ?_ (Subtype.ext (Complex.ext ?_ ?_)) <;>
    simp [g, whiteheadTubeMap, whiteheadStraighten, whiteheadPolar, whiteheadCurve,
      whiteheadLift, SolidTorus.core, h0, Prod.map]

lemma whiteheadCurve_injective : Function.Injective whiteheadCurve := fun z z' e => by
  have h0 : narrowDisc 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hw : ∀ z, whiteheadTubeMap (z, 0) = Prod.map Circle.exp id (whiteheadLift z) := fun z => by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [whiteheadTubeMap, whiteheadStraighten, whiteheadPolar, whiteheadLift, h0, Prod.map]
  have h : whiteheadTubeMap (z, 0) = whiteheadTubeMap (z', 0) := by
    rw [hw, hw]
    exact congrArg (fun p : SolidTorus => (p.1, (p.2 : ℂ))) e
  exact (Prod.mk.injEq .. ▸ whiteheadTubeMap_injective h).1

/-! ### The pattern winds zero times and lies in no ball -/

/-- The Whitehead pattern is null-homotopic in the solid torus. -/
theorem whiteheadCurve_winding_zero :
    ((⟨Prod.fst, continuous_fst⟩ : C(SolidTorus, Circle)).comp whiteheadCurve).Homotopic
      ⟨fun z => z ^ (0 : ℤ), by fun_prop⟩ := by
  refine ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * (whiteheadLift p.2).1),
    Circle.exp.continuous.comp (Continuous.mul (by fun_prop)
      (continuous_fst.comp (continuous_whiteheadLift.comp continuous_snd)))⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · simp [whiteheadCurve]
  · simp

/-- Coordinates that vanish exactly on the next lift of the pattern. -/
def nextLiftCoord (p : ℝ × ℂ) : ℂ :=
  complexPair ((3 * p.1 / (4 * π) - 3 / 2) ^ 2 + (2 * p.2.im) ^ 2 - 1)
    (p.2.re - (3 * p.1 / (4 * π) - 3 / 2) * (2 * p.2.im) / 4)

lemma exists_of_nextLiftCoord_eq_zero {p : ℝ × ℂ} (h : nextLiftCoord p = 0) :
    ∃ z : Circle, p = ((whiteheadLift z).1 + 2 * π, (whiteheadLift z).2) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [nextLiftCoord] at h1 h2
  have := Real.pi_ne_zero
  set w : ℂ := complexPair (2 * p.2.im) (3 * p.1 / (4 * π) - 3 / 2) with hw
  have hn : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp [hw]; linarith
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hn⟩, Prod.ext ?_ (Complex.ext ?_ ?_)⟩ <;>
    simp [whiteheadLift, hw]
  · field_simp; ring
  · linarith

lemma nextLiftCoord_whiteheadLift (z : Circle) : nextLiftCoord (whiteheadLift z) =
    complexPair (9 / 4 - 3 * (z : ℂ).im) (3 / 8 * (z : ℂ).re) := by
  have hs : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have := Real.pi_ne_zero
  apply Complex.ext <;> simp [nextLiftCoord, whiteheadLift]
  · field_simp; linear_combination (16 : ℝ) * hs
  · field_simp; ring

/-- The radial projection to the circle, away from `0`. -/
def unitDirection : C({w : ℂ // w ≠ 0}, Circle) where
  toFun w := ⟨w.1 / (‖w.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 w.2)])⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop)
    fun w => by simpa using w.2) _

/-- The Whitehead pattern lies in no ball of the solid torus. -/
theorem not_subset_ball_whiteheadPattern :
    ¬∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus,
      IsOpenEmbedding b ∧ whiteheadPattern ⊆ Set.range b := by
  rintro ⟨b, hb, hsub⟩
  rw [whiteheadPattern_eq_range] at hsub
  choose ξ hξ using fun z => hsub (Set.mem_range_self z)
  have hξc : Continuous ξ :=
    hb.isInducing.continuous_iff.2
      ((funext hξ : b ∘ ξ = whiteheadCurve) ▸ whiteheadCurve.continuous)
  obtain ⟨β, ⟨hβ0, hβ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => (b x).1, continuous_fst.comp hb.continuous⟩ : C(EuclideanSpace ℝ (Fin 3), Circle))
    (ξ 1) (whiteheadLift 1).1 (by simp [hξ, whiteheadCurve])
  have hβ' : ∀ x, Circle.exp (β x) = (b x).1 := congr_fun hβ
  have hlift : ∀ z, β (ξ z) = (whiteheadLift z).1 := by
    have : PreconnectedSpace Circle :=
      ⟨by rw [← (show Function.Surjective Circle.exp from fun z => ⟨_, Circle.exp_arg z⟩).range_eq]
          exact isPreconnected_range Circle.exp.continuous⟩
    refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (β.continuous.comp hξc)
      (continuous_fst.comp continuous_whiteheadLift) (funext fun z => ?_) 1 hβ0)
    simp [hβ', hξ, whiteheadCurve]
  let B : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun x => (β x, ((b x).2 : ℂ))
  have hB : ∀ z, B (ξ z) = whiteheadLift z := fun z => by
    simp [B, hlift, hξ, whiteheadCurve]
  have hne : ∀ x, nextLiftCoord (B x) ≠ 0 := fun x hx => by
    obtain ⟨z, hz⟩ := exists_of_nextLiftCoord_eq_zero hx
    have e : b x = b (ξ z) := by
      rw [hξ]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [← hβ', show β x = _ from congrArg Prod.fst hz]
        simp [whiteheadCurve, Circle.exp_add]
      · exact congrArg Prod.snd hz
    have := (congrArg Prod.fst hz).symm.trans
      (show β x = _ from (congrArg β (hb.injective e)).trans (hlift z))
    simp [Real.pi_ne_zero] at this
  let G : C(EuclideanSpace ℝ (Fin 3), Circle) := unitDirection.comp
    ⟨fun x => ⟨nextLiftCoord (B x), hne x⟩, by
      refine Continuous.subtype_mk ?_ _
      have : Continuous B :=
        β.continuous.prodMk (continuous_subtype_val.comp (continuous_snd.comp hb.continuous))
      unfold nextLiftCoord
      fun_prop⟩
  have hcirc : ∀ z : Circle, (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  let v : I × Circle → ℂ := fun p =>
    complexPair ((1 - (p.1 : ℝ)) * (9 / 4) - ((1 - (p.1 : ℝ)) * 3 + p.1) * (p.2 : ℂ).im)
      (((1 - (p.1 : ℝ)) * (3 / 8) + p.1) * (p.2 : ℂ).re)
  have hv : ∀ p, v p ≠ 0 := fun ⟨s, z⟩ hp => by
    have h1 := congrArg Complex.re hp
    have h2 := congrArg Complex.im hp
    simp [v] at h1 h2
    have hs0 := s.2.1
    have hs1 := s.2.2
    rcases h2 with h2 | h2
    · nlinarith
    · have := hcirc z
      rw [h2] at this
      have h3 : (z : ℂ).im = 1 ∨ (z : ℂ).im = -1 := mul_self_eq_one_iff.1 (by linarith)
      rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> nlinarith
  let i₀ : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  let f : C(Circle, Circle) := ⟨fun z => i₀ * z, by fun_prop⟩
  have h1 : (G.comp ⟨ξ, hξc⟩).Homotopic f := by
    refine ⟨⟨unitDirection.comp ⟨fun p => ⟨v p, hv p⟩, by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine congrArg unitDirection (Subtype.ext ?_)
      show v (0, z) = nextLiftCoord (B (ξ z))
      rw [hB, nextLiftCoord_whiteheadLift]
      simp [v]
    · have e : v (1, z) = Complex.I * z := by apply Complex.ext <;> simp [v]
      refine Circle.coe_injective ?_
      show v (1, z) / (‖v (1, z)‖ : ℂ) = Complex.I * z
      simp [e, Circle.norm_coe]
  have hnull := (id_nullhomotopic (EuclideanSpace ℝ (Fin 3))).comp_right G |>.comp_left
    (⟨ξ, hξc⟩ : C(Circle, EuclideanSpace ℝ (Fin 3)))
  obtain ⟨c, hc⟩ := hnull
  have hc' : f.Homotopic (ContinuousMap.const Circle c) :=
    h1.symm.trans (by simpa using hc)
  have := Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (f := ContinuousMap.id Circle)
    (fun z => (zpow_one z).symm) ⟨i₀⁻¹ * c, ?_⟩
  · exact one_ne_zero this
  have := (ContinuousMap.Homotopic.refl
    (⟨fun w => i₀⁻¹ * w, by fun_prop⟩ : C(Circle, Circle))).comp hc'
  convert this using 1 <;> ext z <;> simp [f]

/-- The Whitehead pattern is a satellite pattern. -/
theorem isSatellitePattern_whiteheadPattern : IsSatellitePattern whiteheadPattern where
  isTameKnot := isTameKnot_whiteheadPattern
  subset_openPart := by
    rintro _ ⟨t, rfl⟩
    show ‖(whiteheadDisc t : ℂ)‖ < 1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := Real.abs_sin_le_one (2 * π * t)
    have h2 := Real.abs_cos_le_one (2 * π * t)
    simp only [whiteheadDisc, abs_div, abs_mul]
    norm_num
    nlinarith [abs_nonneg (Real.sin (2 * π * t)), abs_nonneg (Real.cos (2 * π * t))]
  not_subset_ball := not_subset_ball_whiteheadPattern
  not_isotopic_core := by
    rw [whiteheadPattern_eq_range]
    exact not_areAmbientIsotopic_core_of_winding whiteheadCurve_injective (n := 0)
      (by simp) (fun _ => rfl) whiteheadCurve_winding_zero

end Canon

end
