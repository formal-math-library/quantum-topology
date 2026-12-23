import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Nowhere zero functions on a solid torus around the horizontal circle

The solid torus has an elliptical cross-section with half axes `η` and `1 + η`. A nowhere zero
function on it, or on it without its core, is classified by its windings along the longitude and
the meridian; so it has a logarithm when these vanish, and it extends from the boundary over the
core when the meridional one vanishes.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Canon.WallTube

/-- The first two coordinates as a complex number. -/
def axisCoord (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0, x 1⟩

/-- The position in the cross-section, scaled to the unit disc. -/
def meridianCoord (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(‖axisCoord x‖ - 1) / η, x 2 / (1 + η)⟩

/-- The point at longitude `θ` and position `w` in the scaled cross-section. -/
def tubePoint (η θ : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + η * w.re) * Real.cos θ, (1 + η * w.re) * Real.sin θ, (1 + η) * w.im]

/-- The solid torus. -/
def solid (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖meridianCoord η x‖ ≤ 1}

/-- The solid torus without its core. -/
def punctured (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  solid η ∩ {x | meridianCoord η x ≠ 0}

lemma continuous_axisCoord : Continuous axisCoord :=
  equivRealProdCLM.symm.continuous.comp
    (f := fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (by fun_prop)

lemma continuous_meridianCoord (η : ℝ) : Continuous (meridianCoord η) :=
  equivRealProdCLM.symm.continuous.comp
    (f := fun x : EuclideanSpace ℝ (Fin 3) => ((‖axisCoord x‖ - 1) / η, x 2 / (1 + η)))
    (((continuous_axisCoord.norm.sub continuous_const).div_const η).prodMk
      (Continuous.div_const (by fun_prop) _))

lemma continuous_tubePoint (η : ℝ) : Continuous fun p : ℝ × ℂ => tubePoint η p.1 p.2 := by
  unfold tubePoint
  fun_prop

lemma tubePoint_add_two_pi (η θ : ℝ) (w : ℂ) :
    tubePoint η (θ + 2 * π) w = tubePoint η θ w := by
  simp [tubePoint]

variable {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 2))

include hη

lemma radius_pos {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < 1 + η * w.re := by
  have := abs_le.1 ((abs_re_le_norm w).trans hw)
  nlinarith [hη.1, hη.2]

omit hη in
lemma axisCoord_tubePoint (θ : ℝ) (w : ℂ) :
    axisCoord (tubePoint η θ w) = ((1 + η * w.re : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
  apply Complex.ext <;> simp [axisCoord, tubePoint, Complex.exp_re, Complex.exp_im]

lemma meridianCoord_tubePoint (θ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    meridianCoord η (tubePoint η θ w) = w := by
  have h := radius_pos hη hw
  have hn : ‖axisCoord (tubePoint η θ w)‖ = 1 + η * w.re := by
    rw [axisCoord_tubePoint, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos h]
  have h0 := hη.1.ne'
  have h1 : 1 + η ≠ 0 := by linarith [hη.1]
  apply Complex.ext <;> simp [meridianCoord, hn]
  · field_simp
  · simp [tubePoint]; field_simp

lemma tubePoint_mem_solid (θ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : tubePoint η θ w ∈ solid η := by
  simpa [solid, meridianCoord_tubePoint hη θ hw] using hw

lemma axisCoord_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ solid η) : axisCoord x ≠ 0 := by
  intro h
  have h1 := (abs_re_le_norm _).trans (show ‖meridianCoord η x‖ ≤ 1 from hx)
  simp [meridianCoord, h] at h1
  rw [abs_div, abs_neg, abs_one, abs_of_pos hη.1, div_le_one hη.1] at h1
  linarith [hη.2]

lemma tubePoint_eq {x : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (h : axisCoord x = (‖axisCoord x‖ : ℂ) * exp ((θ : ℂ) * I)) :
    tubePoint η θ (meridianCoord η x) = x := by
  have h0 := hη.1.ne'
  have h1 : 1 + η ≠ 0 := by linarith [hη.1]
  have e : 1 + η * (meridianCoord η x).re = ‖axisCoord x‖ := by
    simp [meridianCoord]; field_simp; ring
  have hre := congrArg re h
  have him := congrArg im h
  simp [Complex.exp_re, Complex.exp_im] at hre him
  ext i
  fin_cases i <;> simp [tubePoint, e]
  · exact hre.symm
  · exact him.symm
  · simp [meridianCoord]; field_simp

lemma tubePoint_arg {x : EuclideanSpace ℝ (Fin 3)} :
    tubePoint η (arg (axisCoord x)) (meridianCoord η x) = x :=
  tubePoint_eq hη (norm_mul_exp_arg_mul_I _).symm

omit hη in
/-- A periodic function of an angle and a point is continuous in the point read through an
argument. -/
lemma continuousOn_comp_arg {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {G : ℝ × Y → Z} (hG : Continuous G)
    (hp : ∀ y, Function.Periodic (fun θ => G (θ, y)) (2 * π)) {a : X → ℂ} {b : X → Y} {S : Set X}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (h0 : ∀ x ∈ S, a x ≠ 0) :
    ContinuousOn (fun x => G (arg (a x), b x)) S := by
  intro x hx
  have hq : ContinuousWithinAt (fun y => arg (a x) + arg (a y / a x)) S x := by
    refine continuousWithinAt_const.add ?_
    exact (continuousAt_arg (by simp [h0 x hx])).comp_continuousWithinAt
      ((ha x hx).div_const _)
  refine ((hG.continuousAt.comp_continuousWithinAt (hq.prodMk (hb x hx))).congr_of_eventuallyEq
    ?_ (by simp [h0 x hx]))
  filter_upwards [self_mem_nhdsWithin] with y hy
  have e := arg_div_coe_angle (h0 y hy) (h0 x hx)
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  show G (arg (a y), b y) = G (arg (a x) + arg (a y / a x), b y)
  rw [show arg (a x) + arg (a y / a x) = arg (a y) + k • (2 * π) by
    rw [zsmul_eq_mul]; linarith]
  exact ((hp (b y)).zsmul k _).symm

omit hη in
/-- A nowhere zero function on a simply connected space has a logarithm. -/
lemma exists_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (x₀ : X) {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ F : X → ℂ, Continuous F ∧ ∀ x, exp (F x) = f x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => ⟨f x, h0 x⟩, hf.subtype_mk _⟩ : C(X, _)) x₀ (log (f x₀))
    (Subtype.ext (exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

omit hη in
/-- Two logarithms of one function on a preconnected space differ by a constant. -/
lemma sub_eq_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {F G : X → ℂ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, exp (F x) = exp (G x)) (x y : X) :
    F x - G x = F y - G y := by
  have he := congrFun (isCoveringMap_exp.eq_of_comp_eq (g₁ := F)
    (g₂ := fun z => G z + (F y - G y)) hF (hG.add continuous_const)
    (funext fun z => Subtype.ext (by
      show exp (F z) = exp (G z + (F y - G y))
      rw [exp_add, exp_sub, h y, div_self (exp_ne_zero _), mul_one, h z])) y (by simp)) x
  linear_combination he

omit hη in
/-- A logarithm that is periodic up to multiples of `2πi` turns by the same amount everywhere. -/
lemma exists_period {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] {F : X → ℂ}
    (hF : Continuous F) {T : X → X} (hT : Continuous T) (h : ∀ x, exp (F (T x)) = exp (F x)) :
    ∃ n : ℤ, ∀ x, F (T x) = F x + n * (2 * π * I) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h x₀)
  refine ⟨n, fun x => ?_⟩
  have he := sub_eq_of_exp_eq (hF.comp hT) hF h x x₀
  simp only [Function.comp] at he
  linear_combination he + hn

/-- The radius as a function of a free parameter. -/
def depth (σ : ℝ) : ℝ := Real.exp (-max σ 0)

omit hη in
lemma depth_mem (σ : ℝ) : depth σ ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by simp)⟩

omit hη in
lemma depth_neg_log {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : depth (-Real.log r) = r := by
  rw [depth, max_eq_left (by linarith [Real.log_nonpos h0.le h1]), neg_neg, Real.exp_log h0]

/-- The point of the punctured solid torus with longitude `θ`, depth `σ` and meridian angle `φ`. -/
def puncturedPoint (η : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tubePoint η p.1 ((depth p.2.1 : ℂ) * exp ((p.2.2 : ℂ) * I))

omit hη in
lemma continuous_puncturedPoint : Continuous (puncturedPoint η) :=
  (continuous_tubePoint η).comp
    (f := fun p : ℝ × ℝ × ℝ => (p.1, (depth p.2.1 : ℂ) * exp ((p.2.2 : ℂ) * I)))
    (continuous_fst.prodMk (by unfold depth; fun_prop))

omit hη in
lemma norm_depth_mul (σ φ : ℝ) : ‖(depth σ : ℂ) * exp ((φ : ℂ) * I)‖ = depth σ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos (depth_mem σ).1]

lemma puncturedPoint_mem (p : ℝ × ℝ × ℝ) : puncturedPoint η p ∈ punctured η := by
  have h := (norm_depth_mul p.2.1 p.2.2).trans_le (depth_mem p.2.1).2
  refine ⟨tubePoint_mem_solid hη _ h, ?_⟩
  show meridianCoord η (puncturedPoint η p) ≠ 0
  rw [puncturedPoint, meridianCoord_tubePoint hη _ h, ← norm_ne_zero_iff, norm_depth_mul]
  exact (depth_mem _).1.ne'

lemma puncturedPoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ punctured η) {θ φ : ℝ}
    (hθ : axisCoord x = (‖axisCoord x‖ : ℂ) * exp ((θ : ℂ) * I))
    (hφ : meridianCoord η x = (‖meridianCoord η x‖ : ℂ) * exp ((φ : ℂ) * I)) :
    puncturedPoint η (θ, -Real.log ‖meridianCoord η x‖, φ) = x := by
  rw [puncturedPoint, depth_neg_log (norm_pos_iff.2 hx.2) hx.1, ← hφ]
  exact tubePoint_eq hη hθ

lemma puncturedPoint_norm (θ φ : ℝ) :
    ‖meridianCoord η (puncturedPoint η (θ, 0, φ))‖ = 1 := by
  rw [puncturedPoint, meridianCoord_tubePoint hη _ ((norm_depth_mul 0 φ).trans_le (depth_mem 0).2),
    norm_depth_mul]
  simp [depth]

/-- The lifted logarithm of a nowhere zero function on the punctured solid torus, with its two
periods. -/
structure IsCoverLog (η : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (H : ℝ × ℝ × ℝ → ℂ) (b a : ℤ) :
    Prop where
  continuous : Continuous H
  exp_eq : ∀ p, exp (H p) = f (puncturedPoint η p)
  add_longitude : ∀ θ σ φ, H (θ + 2 * π, σ, φ) = H (θ, σ, φ) + b * (2 * π * I)
  add_meridian : ∀ θ σ φ, H (θ, σ, φ + 2 * π) = H (θ, σ, φ) + a * (2 * π * I)

lemma exists_isCoverLog {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContinuousOn f (punctured η))
    (h0 : ∀ x ∈ punctured η, f x ≠ 0) : ∃ H b a, IsCoverLog η f H b a := by
  obtain ⟨H, hH, he⟩ := exists_log (0 : ℝ × ℝ × ℝ)
    (hf.comp_continuous continuous_puncturedPoint (puncturedPoint_mem hη))
    fun p => h0 _ (puncturedPoint_mem hη p)
  obtain ⟨b, hb⟩ := exists_period hH (T := fun p => (p.1 + 2 * π, p.2)) (by fun_prop) fun p => by
    rw [he, he]; simp [puncturedPoint, tubePoint_add_two_pi]
  obtain ⟨a, ha⟩ := exists_period hH (T := fun p => (p.1, p.2.1, p.2.2 + 2 * π)) (by fun_prop)
    fun p => by
      rw [he, he]
      simp only [Function.comp, puncturedPoint]
      congr 3
      push_cast
      rw [add_mul, exp_periodic ((p.2.2 : ℂ) * I)]
  exact ⟨H, b, a, hH, he, fun θ σ φ => hb (θ, σ, φ), fun θ σ φ => ha (θ, σ, φ)⟩

namespace IsCoverLog

variable {f : EuclideanSpace ℝ (Fin 3) → ℂ} {H : ℝ × ℝ × ℝ → ℂ} {b a : ℤ}
  (hH : IsCoverLog η f H b a)

include hH

omit hη in
lemma add_int (θ σ φ : ℝ) (p q : ℤ) :
    H (θ + p * (2 * π), σ, φ + q * (2 * π)) =
      H (θ, σ, φ) + ((p * b + q * a : ℤ) : ℂ) * (2 * π * I) := by
  have h1 : Function.Periodic
      (fun θ => H (θ, σ, φ + q * (2 * π)) - (θ / (2 * π) : ℝ) * ((b : ℂ) * (2 * π * I)))
      (2 * π) := fun θ => by
    simp only [hH.add_longitude, add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
    push_cast
    ring
  have h2 : Function.Periodic
      (fun φ => H (θ, σ, φ) - (φ / (2 * π) : ℝ) * ((a : ℂ) * (2 * π * I))) (2 * π) := fun φ => by
    simp only [hH.add_meridian, add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
    push_cast
    ring
  have e1 := h1.int_mul p θ
  have e2 := h2.int_mul q φ
  simp only [add_div, mul_div_assoc, div_self (by positivity : (2 * π : ℝ) ≠ 0), mul_one] at e1 e2
  push_cast at e1 e2 ⊢
  linear_combination e1 + e2

/-- The winding along a loop in the punctured solid torus. -/
lemma hasLogShift {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : Continuous δ)
    (hm : ∀ t, δ t ∈ punctured η) {p q : ℤ}
    (hp : HasLogShift (fun t => axisCoord (δ t)) p)
    (hq : HasLogShift (fun t => meridianCoord η (δ t)) q) :
    HasLogShift (fun t => f (δ t)) (p * b + q * a) := by
  obtain ⟨Θ, hΘ, eΘ, pΘ⟩ := hp
  obtain ⟨Φ, hΦ, eΦ, pΦ⟩ := hq
  set σ : ℝ → ℝ := fun t => -Real.log ‖meridianCoord η (δ t)‖ with hσ
  have key : ∀ {z w : ℂ}, exp z = w → w = (‖w‖ : ℂ) * exp ((z.im : ℂ) * I) := fun {z w} h => by
    conv_lhs => rw [← h, ← re_add_im z, exp_add, ← ofReal_exp]
    rw [← h, norm_exp]
  have hpt : ∀ t, puncturedPoint η ((Θ t).im, σ t, (Φ t).im) = δ t := fun t =>
    puncturedPoint_eq hη (hm t) (key (eΘ t)) (key (eΦ t))
  have hper : ∀ t, σ (t + 1) = σ t := fun t => by
    have e : ‖meridianCoord η (δ (t + 1))‖ = ‖meridianCoord η (δ t)‖ := by
      simp only at eΦ
      rw [← eΦ, ← eΦ, pΦ, norm_exp, norm_exp]
      simp
    simp only [hσ, e]
  refine ⟨fun t => H ((Θ t).im, σ t, (Φ t).im), hH.continuous.comp ?_,
    fun t => (hH.exp_eq _).trans (by rw [hpt]), fun t => ?_⟩
  · exact (continuous_im.comp hΘ).prodMk (((((continuous_meridianCoord η).comp hδ).norm).log
      fun t => norm_ne_zero_iff.2 (hm t).2).neg.prodMk (continuous_im.comp hΦ))
  · have e1 : (Θ (t + 1)).im = (Θ t).im + p * (2 * π) := by rw [pΘ]; simp
    have e2 : (Φ (t + 1)).im = (Φ t).im + q * (2 * π) := by rw [pΦ]; simp
    simp only [e1, e2, hper, hH.add_int]

omit hη in
lemma meridian (θ σ φ : ℝ) :
    HasLogShift (fun t => f (puncturedPoint η (θ, σ, φ + 2 * π * t))) a :=
  ⟨fun t => H (θ, σ, φ + 2 * π * t), hH.continuous.comp (by fun_prop), fun t => hH.exp_eq _,
    fun t => by
      show H (θ, σ, φ + 2 * π * (t + 1)) = _
      rw [show φ + 2 * π * (t + 1) = φ + 2 * π * t + 2 * π by ring, hH.add_meridian]⟩

omit hη in
lemma longitude (σ φ : ℝ) : HasLogShift (fun t => f (puncturedPoint η (2 * π * t, σ, φ))) b :=
  ⟨fun t => H (2 * π * t, σ, φ), hH.continuous.comp (by fun_prop), fun t => hH.exp_eq _,
    fun t => by
      show H (2 * π * (t + 1), σ, φ) = _
      rw [mul_add, mul_one, hH.add_longitude]⟩

/-- Without windings there is a logarithm. -/
lemma exists_log (hb : b = 0) (ha : a = 0) :
    ∃ F, ContinuousOn F (punctured η) ∧ ∀ x ∈ punctured η, exp (F x) = f x := by
  subst hb ha
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => H (p.1, p.2.2, p.2.1) :=
    hH.continuous.comp (by fun_prop)
  refine ⟨fun x => H (arg (axisCoord x), -Real.log ‖meridianCoord η x‖, arg (meridianCoord η x)),
    ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hs : Continuous fun x : punctured η => -Real.log ‖meridianCoord η x.1‖ :=
      (((continuous_meridianCoord η).comp continuous_subtype_val).norm.log fun x =>
        norm_ne_zero_iff.2 x.2.2).neg
    have hG : Continuous fun q : ℝ × punctured η =>
        H (q.1, -Real.log ‖meridianCoord η q.2.1‖, arg (meridianCoord η q.2.1)) :=
      continuousOn_univ.1 (continuousOn_comp_arg
        (G := fun r : ℝ × (ℝ × ℝ) => H (r.2.1, r.2.2, r.1)) (hH.continuous.comp (by fun_prop))
        (fun y φ => by simp [hH.add_meridian])
        (a := fun q : ℝ × punctured η => meridianCoord η q.2.1)
        (b := fun q => (q.1, -Real.log ‖meridianCoord η q.2.1‖))
        ((continuous_meridianCoord η).comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn
        (continuous_fst.prodMk (hs.comp continuous_snd)).continuousOn fun q _ => q.2.2.2)
    exact continuousOn_univ.1 (continuousOn_comp_arg hG (fun y θ => by simp [hH.add_longitude])
      (a := fun x : punctured η => axisCoord x.1) (b := id)
      (continuous_axisCoord.comp continuous_subtype_val).continuousOn continuous_id.continuousOn
      fun x _ => axisCoord_ne_zero hη x.2.1)
  · rw [hH.exp_eq, puncturedPoint_eq hη hx (norm_mul_exp_arg_mul_I _).symm
      (norm_mul_exp_arg_mul_I _).symm]

end IsCoverLog

omit hη in
lemma hasLogShift_of_const {z : ℂ} (hz : z ≠ 0) : HasLogShift (fun _ => z) 0 :=
  ⟨fun _ => log z, continuous_const, fun _ => exp_log hz, fun t => by simp⟩

/-- On the full solid torus a function does not wind along the meridian. -/
lemma hasLogShift_meridian_solid {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : ContinuousOn g (solid η)) (h0 : ∀ x ∈ solid η, g x ≠ 0) (θ : ℝ) :
    HasLogShift (fun t => g (puncturedPoint η (θ, 0, 2 * π * t))) 0 := by
  have hn : ∀ p : ℝ × ℝ,
      ‖(Real.smoothTransition p.1 : ℂ) * exp (((2 * π * p.2 : ℝ) : ℂ) * I)‖ ≤ 1 := fun p => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have := hasLogShift_of_homotopy (a := 0) (k := 0)
    (F := fun u t => g (tubePoint η θ ((Real.smoothTransition u : ℂ) *
      exp (((2 * π * t : ℝ) : ℂ) * I))))
    (hg.comp_continuous ((continuous_tubePoint η).comp
      (f := fun p : ℝ × ℝ => (θ, (Real.smoothTransition p.1 : ℂ) *
        exp (((2 * π * p.2 : ℝ) : ℂ) * I)))
      (continuous_const.prodMk ((continuous_ofReal.comp
        (Real.smoothTransition.continuous.comp continuous_fst)).mul (by fun_prop))))
      fun p => tubePoint_mem_solid hη θ (hn p))
    (fun u t => by
      simp only
      congr 3
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩)
    (fun u t => h0 _ (tubePoint_mem_solid hη θ (hn (u, t))))
    (by simpa using hasLogShift_of_const (h0 _ (tubePoint_mem_solid hη θ (w := 0) (by simp)))) 1
  simpa [puncturedPoint, depth] using this
/-- On the full solid torus there is a logarithm when the longitudinal winding vanishes. -/
lemma exists_log_solid {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ContinuousOn g (solid η))
    (h0 : ∀ x ∈ solid η, g x ≠ 0)
    (hb : HasLogShift (fun t => g (puncturedPoint η (2 * π * t, 0, π / 2))) 0) :
    ∃ F, ContinuousOn F (solid η) ∧ ∀ x ∈ solid η, exp (F x) = g x := by
  set c : ℂ → ℂ := fun w => w / ((max 1 ‖w‖ : ℝ) : ℂ) with hc
  have hcn : ∀ w, ‖c w‖ ≤ 1 := fun w => by
    rw [hc, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hcc : Continuous c := continuous_id.div (by fun_prop) fun w =>
    ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hce : ∀ {w}, ‖w‖ ≤ 1 → c w = w := fun {w} h => by simp [hc, max_eq_left h]
  obtain ⟨H, hH, he⟩ := exists_log (0 : ℝ × ℂ)
    (hg.comp_continuous ((continuous_tubePoint η).comp
      (f := fun p : ℝ × ℂ => (p.1, c p.2)) (by fun_prop))
      fun p => tubePoint_mem_solid hη _ (hcn _)) fun p => h0 _ (tubePoint_mem_solid hη _ (hcn _))
  obtain ⟨n, hn⟩ := exists_period hH (T := fun p => (p.1 + 2 * π, p.2)) (by fun_prop) fun p => by
    rw [he, he]; simp [tubePoint_add_two_pi]
  have hn0 : n = 0 := by
    refine HasLogShift.unique ⟨fun t => H (2 * π * t, I), hH.comp (by fun_prop), fun t => ?_,
      fun t => ?_⟩ hb
    · rw [he]; simp [puncturedPoint, depth, exp_mul_I, hce]
    · show H (2 * π * (t + 1), I) = _
      rw [mul_add, mul_one, hn (2 * π * t, I)]
  subst hn0
  refine ⟨fun x => H (arg (axisCoord x), meridianCoord η x), ?_, fun x hx => ?_⟩
  · exact continuousOn_comp_arg hH (fun y θ => by simpa using hn (θ, y))
      continuous_axisCoord.continuousOn (continuous_meridianCoord η).continuousOn
      fun x hx => axisCoord_ne_zero hη hx
  · simp only [he, Function.comp, hce (w := meridianCoord η x) hx, tubePoint_arg hη]

/-- The radial projection to the boundary of the solid torus. -/
def project (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  tubePoint η (arg (axisCoord x))
    (meridianCoord η x / ((‖meridianCoord η x‖ : ℝ) : ℂ))

omit hη in
lemma norm_div_norm {w : ℂ} (h : w ≠ 0) : ‖w / ((‖w‖ : ℝ) : ℂ)‖ = 1 := by simp [h]

lemma continuousOn_project : ContinuousOn (project η) (punctured η) :=
  continuousOn_comp_arg (continuous_tubePoint η) (fun w θ => tubePoint_add_two_pi η θ w)
    continuous_axisCoord.continuousOn
    ((continuous_meridianCoord η).continuousOn.div
      ((continuous_ofReal.comp (continuous_meridianCoord η).norm).continuousOn) fun _ hx =>
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.2))
    fun _ hx => axisCoord_ne_zero hη hx.1

lemma norm_meridianCoord_project {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ punctured η) :
    ‖meridianCoord η (project η x)‖ = 1 := by
  rw [project, meridianCoord_tubePoint hη _ (norm_div_norm hx.2).le, norm_div_norm hx.2]

lemma project_eq {x : EuclideanSpace ℝ (Fin 3)} (h : ‖meridianCoord η x‖ = 1) :
    project η x = x := by
  rw [project, h, ofReal_one, div_one, tubePoint_arg hη]

/-- A nowhere zero function on the boundary torus that does not wind along the meridian extends
to the solid torus. -/
lemma exists_fill {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : ContinuousOn g {x | ‖meridianCoord η x‖ = 1})
    (h0 : ∀ x, ‖meridianCoord η x‖ = 1 → g x ≠ 0)
    (ha : HasLogShift (fun t => g (puncturedPoint η (0, 0, 2 * π * t))) 0) :
    ∃ g', ContinuousOn g' (solid η) ∧ (∀ x ∈ solid η, g' x ≠ 0) ∧
      ∀ x, ‖meridianCoord η x‖ = 1 → g' x = g x := by
  have hm : ∀ x ∈ punctured η, project η x ∈ {x | ‖meridianCoord η x‖ = 1} := fun x hx =>
    norm_meridianCoord_project hη hx
  obtain ⟨H, b, a, hH⟩ := exists_isCoverLog hη (hg.comp (continuousOn_project hη) hm)
    fun x hx => h0 _ (hm x hx)
  have hon : ∀ θ φ, project η (puncturedPoint η (θ, 0, φ)) = puncturedPoint η (θ, 0, φ) :=
    fun θ φ => project_eq hη (puncturedPoint_norm hη θ φ)
  obtain rfl : a = 0 := by
    have := hH.meridian 0 0 0
    simp only [Function.comp, zero_add, hon] at this
    exact this.unique ha
  set G : ℝ × ℝ → ℂ := fun p => H (p.2, 0, p.1) - H (p.2, 0, 0) with hG
  have hGc : Continuous G := (hH.continuous.comp (by fun_prop)).sub (hH.continuous.comp
    (by fun_prop))
  have hGp : ∀ θ φ, G (φ + 2 * π, θ) = G (φ, θ) ∧ G (φ, θ + 2 * π) = G (φ, θ) := fun θ φ => by
    simp [hG, hH.add_meridian, hH.add_longitude]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-π) π ×ˢ Icc (-π) π) hGc.continuousOn
  set D : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
    (‖meridianCoord η x‖ : ℂ) * G (arg (meridianCoord η x), arg (axisCoord x)) with hD
  set g' : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
    g (tubePoint η (arg (axisCoord x)) 1) * exp (D x) with hg'
  have h1 : ∀ x ∈ solid η, tubePoint η (arg (axisCoord x)) 1 ∈
      {x | ‖meridianCoord η x‖ = 1} := fun x _ => by
    simp [meridianCoord_tubePoint hη]
  refine ⟨g', ?_, fun x hx => mul_ne_zero (h0 _ (h1 x hx)) (exp_ne_zero _), fun x hx => ?_⟩
  · refine (hg.comp (continuousOn_comp_arg (G := fun p : ℝ × Unit => tubePoint η p.1 1)
      ((continuous_tubePoint η).comp (continuous_fst.prodMk continuous_const))
      (fun _ θ => tubePoint_add_two_pi η θ 1) (b := fun _ => ())
      continuous_axisCoord.continuousOn continuousOn_const fun x hx => axisCoord_ne_zero hη hx)
      h1).mul (continuous_exp.comp_continuousOn ?_)
    have hpun : ContinuousOn D (punctured η) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hX : Continuous fun q : ℝ × punctured η => G (arg (meridianCoord η q.2.1), q.1) :=
        continuousOn_univ.1 (continuousOn_comp_arg hGc (fun θ φ => (hGp θ φ).1)
          ((continuous_meridianCoord η).comp
            (continuous_subtype_val.comp continuous_snd)).continuousOn
          continuous_fst.continuousOn fun q _ => q.2.2.2)
      exact ((continuous_ofReal.comp
        ((continuous_meridianCoord η).comp continuous_subtype_val).norm)).mul
        (continuousOn_univ.1 (continuousOn_comp_arg hX (fun y θ => (hGp θ _).2)
          (a := fun y : punctured η => axisCoord y.1) (b := id)
          (continuous_axisCoord.comp continuous_subtype_val).continuousOn continuous_id.continuousOn
          fun y _ => axisCoord_ne_zero hη y.2.1))
    intro x hx
    by_cases hw : meridianCoord η x = 0
    · have hx0 : D x = 0 := by simp [hD, hw]
      rw [ContinuousWithinAt, hx0]
      refine squeeze_zero_norm' (a := fun y => ‖meridianCoord η y‖ * C) ?_ ?_
      · filter_upwards with y
        rw [hD, norm_mul, norm_real, norm_norm]
        exact mul_le_mul_of_nonneg_left (hC _ ⟨⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩,
          ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩⟩) (norm_nonneg _)
      · simpa [hw, Pi.mul_def] using (((continuous_meridianCoord η).norm.mul (g := fun _ => C) continuous_const).tendsto
          x).mono_left nhdsWithin_le_nhds
    · exact (hpun x ⟨hx, hw⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((continuous_meridianCoord η).continuousAt.eventually_ne hw))
  · have hw : meridianCoord η x = exp ((arg (meridianCoord η x) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (meridianCoord η x), hx, ofReal_one, one_mul]
    have hP : puncturedPoint η (arg (axisCoord x), 0, arg (meridianCoord η x)) = x := by
      simp only [puncturedPoint, depth, max_self, neg_zero, Real.exp_zero, ofReal_one, one_mul,
        ← hw]
      exact tubePoint_arg hη
    have hT : puncturedPoint η (arg (axisCoord x), 0, 0) = tubePoint η (arg (axisCoord x)) 1 := by
      simp [puncturedPoint, depth]
    have e1 := hH.exp_eq (arg (axisCoord x), 0, arg (meridianCoord η x))
    have e2 := hH.exp_eq (arg (axisCoord x), 0, 0)
    rw [Function.comp_apply, hon, hP] at e1
    rw [Function.comp_apply, hon, hT] at e2
    show g (tubePoint η (arg (axisCoord x)) 1) * exp (D x) = g x
    simp only [hD, hG, hx, ofReal_one, one_mul, exp_sub, e1, e2]
    rw [mul_comm, div_mul_cancel₀ _ (h0 _ (by simp [meridianCoord_tubePoint hη]))]

end Canon.WallTube
