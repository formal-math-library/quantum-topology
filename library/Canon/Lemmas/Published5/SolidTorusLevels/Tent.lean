/-
An annulus of the solid torus that touches another one.
-/
import Canon.Lemmas.Published5.SolidTorusLevels.Arcs
import Canon.Lemmas.Published5.TorusKnotLevels.Arcs

/-!
# An annulus that touches another one

The annulus of the solid torus where the real part of the first coordinate vanishes is bent such
that it touches the annulus of `Published5.SolidTorusLevels.collarHeight` in one more point.

## Main definitions and results

* `Published5.SolidTorusLevels.tentHeight`: a function that vanishes on the bent annulus.
* `Published5.SolidTorusLevels.top_notMem_closure`: the isolated common point.
* `Published5.SolidTorusLevels.component_tentPoints`: the two ends of the other components of the
  common points.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.SolidTorusLevels

theorem exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 1])

/-- A tent of the height `exp (-1)`. -/
def tent : C(ℝ, ℝ) := ⟨fun y => max (Real.exp (-1) - 2 * |y|) 0, by fun_prop⟩

theorem tent_eq_zero {y : ℝ} (hy : Real.exp (-1) / 2 ≤ |y|) : tent y = 0 :=
  max_eq_right (by linarith)

theorem tent_zero : tent 0 = Real.exp (-1) := by
  show max (Real.exp (-1) - 2 * |0|) 0 = _
  rw [abs_zero, mul_zero, sub_zero, max_eq_left (Real.exp_pos _).le]

/-- The tent lies in the disc of the radius `exp (-1)`, apart from its top. -/
theorem tent_sq_add_lt {y : ℝ} (hy : |y| < Real.exp (-1) / 2) (h0 : y ≠ 0) :
    tent y ^ 2 + y ^ 2 < Real.exp (-1) ^ 2 := by
  have h1 : tent y = Real.exp (-1) - 2 * |y| := max_eq_left (by linarith)
  have h2 := abs_pos.2 h0
  rw [h1, ← sq_abs y]
  nlinarith

/-- The function `re d - tent (im d)`. -/
def tentHeight : C(SolidTorus, ℝ) := ⟨fun p => (p.1 : ℂ).re - tent (p.1 : ℂ).im, by fun_prop⟩

theorem tentHeight_eq_zero_iff {p : SolidTorus} :
    tentHeight p = 0 ↔ (p.1 : ℂ).re = tent (p.1 : ℂ).im := sub_eq_zero

theorem tentHeight_eq {p : SolidTorus} (hp : Real.exp (-1) / 2 ≤ |(p.1 : ℂ).im|) :
    tentHeight p = diameterHeight p := by
  show (p.1 : ℂ).re - tent (p.1 : ℂ).im = (p.1 : ℂ).re
  rw [tent_eq_zero hp, sub_zero]

/-- On the boundary torus the bent annulus agrees with the straight one. -/
theorem tentHeight_boundary_iff {p : SolidTorus} (hp : ‖(p.1 : ℂ)‖ = 1) :
    tentHeight p = 0 ↔ (p.1 : ℂ).re = 0 := by
  have h1 := Complex.sq_norm (p.1 : ℂ)
  rw [hp, Complex.normSq_apply] at h1
  have h2 := exp_neg_one_le
  have h3 := Real.exp_pos (-1)
  by_cases h : Real.exp (-1) / 2 ≤ |(p.1 : ℂ).im|
  · rw [tentHeight_eq h]
    rfl
  · rw [not_le] at h
    have h4 : (p.1 : ℂ).im ^ 2 < 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (p.1 : ℂ).im]
    refine iff_of_false (fun h5 => ?_) fun h5 => ?_
    · have h6 : (p.1 : ℂ).re ≤ 1 / 2 := by
        rw [tentHeight_eq_zero_iff.1 h5]
        exact max_le (by linarith [abs_nonneg (p.1 : ℂ).im]) (by norm_num)
      have h7 : 0 ≤ (p.1 : ℂ).re := by
        rw [tentHeight_eq_zero_iff.1 h5]
        exact le_max_right _ _
      nlinarith
    · rw [h5] at h1
      nlinarith

/-- At its zeros on the boundary torus the function changes its sign across a circle. -/
theorem crosses_tentHeight (p : Circle × Circle) (hp : tentHeight (boundaryTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (tentHeight (boundaryTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  have hre : (p.1 : ℂ).re = 0 :=
    (tentHeight_boundary_iff (p := boundaryTorus p) (Circle.norm_coe p.1)).1 hp
  obtain ⟨c, hc0, hc⟩ := crosses_diameterHeight p hre
  have hU : IsOpen {s : ℝ | Real.exp (-1) / 2 < |((p.1 * Circle.exp s : Circle) : ℂ).im|} :=
    isOpen_lt continuous_const (by fun_prop)
  have h0 : (0 : ℝ) ∈ {s : ℝ | Real.exp (-1) / 2 < |((p.1 * Circle.exp s : Circle) : ℂ).im|} := by
    have h1 := Complex.sq_norm (p.1 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, hre] at h1
    show Real.exp (-1) / 2 < |((p.1 * Circle.exp 0 : Circle) : ℂ).im|
    rw [Circle.exp_zero, mul_one]
    have h2 : |(p.1 : ℂ).im| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      linarith
    rw [h2]
    linarith [exp_neg_one_le]
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hc, hU.mem_nhds h0] with s hs hs' w
  rw [← hs w, tentHeight_eq (le_of_lt hs')]

/-- A homeomorphism of the half-space that moves the second coordinate by a function of the first
and then exchanges the last two. -/
def shear (f : C(ℝ, ℝ)) : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨vector (y.1 0, y.1 2, y.1 1 - f (y.1 0)), y.2⟩
  invFun y := ⟨vector (y.1 0, y.1 2 + f (y.1 0), y.1 1), y.2⟩
  left_inv y := Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · rfl
    · exact sub_add_cancel _ _
    · rfl)
  right_inv y := Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · rfl
    · rfl
    · exact add_sub_cancel_right _ _)
  continuous_toFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _

/-- The bent annulus is a properly embedded surface. -/
theorem isProperSubmanifold_tentHeight : IsProperSubmanifold 3 2 {x | tentHeight x = 0} := by
  refine isProperSubmanifold_of_forall_chart (isClosed_eq tentHeight.continuous continuous_const)
    fun x hx => Or.inr ?_
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.1.2) with hlt | heq
  · obtain ⟨β, hβ⟩ := Circle.exp_surjective x.2
    obtain ⟨Φ, hΦ, h⟩ := exists_chart_interior (x.1 : ℂ) β hlt (x := thick x) (Prod.ext rfl hβ.symm)
    let f : C(ℝ, ℝ) := ⟨fun t => tent ((x.1 : ℂ).im + (t - 1)) - (x.1 : ℂ).re, by fun_prop⟩
    refine ⟨(thick.toOpenPartialHomeomorph.trans Φ).trans (shear f).toOpenPartialHomeomorph,
      ⟨⟨mem_univ _, hΦ⟩, mem_univ _⟩, fun y hy => ?_⟩
    obtain ⟨t, a, b, hb, hy', hv⟩ := h _ hy.1.2
    have h1 : (y.1 : ℂ) = x.1 + a + (t - 1 : ℝ) * Complex.I := congrArg Prod.fst hy'
    have hre : (y.1 : ℂ).re = (x.1 : ℂ).re + a := by rw [h1]; simp
    have him : (y.1 : ℂ).im = (x.1 : ℂ).im + (t - 1) := by rw [h1]; simp
    have hv' : (Φ (thick y)).1 = vector (t, a, b) := hv
    show tentHeight y = 0 ↔ (Φ (thick y)).1 1 - f ((Φ (thick y)).1 0) = 0
    rw [hv']
    show tentHeight y = 0 ↔ a - (tent ((x.1 : ℂ).im + (t - 1)) - (x.1 : ℂ).re) = 0
    rw [tentHeight_eq_zero_iff, hre, him]
    constructor <;> intro h2 <;> linarith
  · have hre := (tentHeight_boundary_iff heq).1 hx
    obtain ⟨Φ, hΦ, h, -⟩ := exists_chart x
    have hU : IsOpen {y : SolidTorus | Real.exp (-1) / 2 < |(y.1 : ℂ).im|} :=
      isOpen_lt continuous_const (by fun_prop)
    have hxU : x ∈ {y : SolidTorus | Real.exp (-1) / 2 < |(y.1 : ℂ).im|} := by
      have h1 := Complex.sq_norm (x.1 : ℂ)
      rw [heq, Complex.normSq_apply, hre] at h1
      have h2 : |(x.1 : ℂ).im| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
        linarith
      show Real.exp (-1) / 2 < |(x.1 : ℂ).im|
      rw [h2]
      linarith [exp_neg_one_le]
    refine ⟨(Φ.restrOpen _ hU).trans exchange.toOpenPartialHomeomorph, ⟨⟨hΦ, hxU⟩, mem_univ _⟩,
      fun y hy => ?_⟩
    show tentHeight y = 0 ↔ _
    rw [tentHeight_eq (le_of_lt hy.1.2)]
    exact h hre y hy.1.1

/-- The bent annulus is a compact connected planar surface. -/
theorem isPlanar_tentHeight :
    IsCompact {x | tentHeight x = 0} ∧ IsConnected {x | tentHeight x = 0} ∧
    ∃ f : {x | tentHeight x = 0} → ℂ, IsEmbedding f := by
  have hcompact : IsCompact {x | tentHeight x = 0} :=
    (isClosed_eq tentHeight.continuous continuous_const).isCompact
  have := isCompact_iff_compactSpace.1 hcompact
  have : ConnectedSpace (Icc (-1 : ℝ) 1) := isConnected_iff_connectedSpace.1
    (isConnected_Icc (by norm_num))
  have hmem : ∀ s : Icc (-1 : ℝ) 1,
      (tent s : ℂ) + ((s : ℝ) : ℂ) * Complex.I ∈ closedBall (0 : ℂ) 1 :=
    fun s => by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_add_mul_I]
      have h1 := exp_neg_one_le
      have h2 := Real.exp_pos (-1)
      by_cases h : Real.exp (-1) / 2 ≤ |(s : ℝ)|
      · rw [tent_eq_zero h]
        nlinarith [s.2.1, s.2.2]
      · rcases eq_or_ne (s : ℝ) 0 with h0 | h0
        · rw [h0, tent_zero]
          nlinarith
        · nlinarith [tent_sq_add_lt (not_le.1 h) h0]
  have h : {x | tentHeight x = 0} =
      range fun p : Icc (-1 : ℝ) 1 × Circle => ((⟨_, hmem p.1⟩, p.2) : SolidTorus) := by
    ext x
    constructor
    · intro hx
      exact ⟨(⟨(x.1 : ℂ).im, abs_le.1 ((Complex.abs_im_le_norm _).trans
        (mem_closedBall_zero_iff.1 x.1.2))⟩, x.2), Prod.ext (Subtype.ext (Complex.ext
          (by simp [tentHeight_eq_zero_iff.1 hx]) (by simp))) rfl⟩
    · rintro ⟨p, rfl⟩
      refine tentHeight_eq_zero_iff.2 ?_
      simp
  refine ⟨hcompact, h ▸ isConnected_range (by fun_prop), ?_⟩
  refine exists_isEmbedding_of_polar (r := fun x => (x.1.1 : ℂ).im + 2) (z := fun x => x.1.2)
    (by fun_prop) (by fun_prop) (fun x => ?_) fun x y h1 h2 => ?_
  · have h1 := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 x.1.1.2)
    linarith [(abs_le.1 h1).1]
  · have h3 := add_right_cancel h1
    refine Subtype.ext (Prod.ext (Subtype.ext (Complex.ext ?_ h3)) h2)
    rw [tentHeight_eq_zero_iff.1 x.2, tentHeight_eq_zero_iff.1 y.2, h3]

/-- The common points of the bent annulus and the annulus near the boundary. -/
def tentPoints : Set SolidTorus := {x | tentHeight x = 0} ∩ {x | collarHeight x = 0}

theorem exp_neg_one_le_norm {x : SolidTorus} (hx : collarHeight x = 0) :
    Real.exp (-1) ≤ ‖(x.1 : ℂ)‖ := by
  rw [collarHeight_eq_zero_iff.1 hx, Real.exp_le_exp, neg_le_neg_iff]
  exact (Complex.re_le_norm _).trans (Circle.norm_coe _).le

/-- The point where the bent annulus touches the other one. -/
def top : SolidTorus := (⟨(Real.exp (-1) : ℂ), by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  linarith [exp_neg_one_le]⟩, 1)

theorem top_mem_tentPoints : top ∈ tentPoints := by
  refine ⟨tentHeight_eq_zero_iff.2 ?_, collarHeight_eq_zero_iff.2 ?_⟩
  · show ((Real.exp (-1) : ℝ) : ℂ).re = tent ((Real.exp (-1) : ℝ) : ℂ).im
    rw [Complex.ofReal_re, Complex.ofReal_im, tent_zero]
  · show ‖((Real.exp (-1) : ℝ) : ℂ)‖ = Real.exp (-((1 : Circle) : ℂ).re)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Circle.coe_one, Complex.one_re]

/-- All other common points are far from the top of the tent. -/
theorem eq_top_or_le {x : SolidTorus} (hx : x ∈ tentPoints) :
    x = top ∨ Real.exp (-1) ≤ |(x.1 : ℂ).im| := by
  have h1 := exp_neg_one_le_norm hx.2
  have h2 := Complex.sq_norm (x.1 : ℂ)
  rw [Complex.normSq_apply, tentHeight_eq_zero_iff.1 hx.1, ← sq, ← sq] at h2
  by_cases h : Real.exp (-1) / 2 ≤ |(x.1 : ℂ).im|
  · right
    rw [tent_eq_zero h, zero_pow two_ne_zero, zero_add, ← sq_abs (x.1 : ℂ).im,
      sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)] at h2
    rwa [← h2]
  · left
    have him : (x.1 : ℂ).im = 0 := by
      by_contra h0
      have h3 := tent_sq_add_lt (not_le.1 h) h0
      nlinarith [Real.exp_pos (-1)]
    have hre := tentHeight_eq_zero_iff.1 hx.1
    rw [him, tent_zero] at hre
    have h3 : ‖(x.1 : ℂ)‖ = Real.exp (-1) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le, h2, him, tent_zero]
      ring
    have hu : (x.2 : ℂ).re = 1 := by
      rwa [collarHeight_eq_zero_iff.1 hx.2, Real.exp_eq_exp, neg_inj] at h3
    refine Prod.ext (Subtype.ext (Complex.ext hre him)) (Circle.ext (Complex.ext hu ?_))
    have h4 := Complex.sq_norm (x.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, hu] at h4
    have h5 : (x.2 : ℂ).im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h5

/-- The point where the annuli touch is an isolated common point. -/
theorem top_notMem_closure : top ∉ closure (tentPoints \ {top}) := by
  rw [_root_.mem_closure_iff]
  push Not
  refine ⟨{x | |(x.1 : ℂ).im| < Real.exp (-1)}, isOpen_lt (by fun_prop) continuous_const, ?_, ?_⟩
  · show |((Real.exp (-1) : ℝ) : ℂ).im| < Real.exp (-1)
    rw [Complex.ofReal_im, abs_zero]
    exact Real.exp_pos _
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2, h3⟩
    exact (eq_top_or_le h2).elim h3 h1.not_ge

theorem commonPoints_subset_tentPoints : commonPoints ⊆ tentPoints := fun x hx => by
  refine ⟨(tentHeight_eq ?_).trans hx.1, hx.2⟩
  have h1 := exp_neg_one_le_norm hx.2
  have h2 := Complex.norm_le_abs_re_add_abs_im (x.1 : ℂ)
  rw [show (x.1 : ℂ).re = 0 from hx.1, abs_zero, zero_add] at h2
  linarith [Real.exp_pos (-1)]

/-- The other components of the common points are arcs between opposite points of the boundary. -/
theorem component_tentPoints {x : SolidTorus} (hx : x ∈ tentPoints)
    (hb : x ∈ boundary 3 SolidTorus) :
    connectedComponentIn tentPoints x ∩ boundary 3 SolidTorus = {x, (x.1, -x.2)} := by
  have hre : ∀ {y : SolidTorus}, y ∈ tentPoints → y ∈ boundary 3 SolidTorus →
      (y.1 : ℂ).re = 0 ∧ (y.1 : ℂ).im ^ 2 = 1 ∧ (y.2 : ℂ).re = 0 ∧ (y.2 : ℂ).im ^ 2 = 1 := by
    intro y hy hyb
    have h0 : ‖(y.1 : ℂ)‖ = 1 := boundary_solidTorus.le hyb
    have h1 := (tentHeight_boundary_iff h0).1 hy.1
    have h2 := re_eq_zero_of_mem_boundary hy.2 hyb
    have h3 := Complex.sq_norm (y.1 : ℂ)
    have h4 := Complex.sq_norm (y.2 : ℂ)
    rw [h0, Complex.normSq_apply, h1] at h3
    rw [Circle.norm_coe, Complex.normSq_apply, h2] at h4
    exact ⟨h1, by linarith, h2, by linarith⟩
  obtain ⟨h1, h2, h3, h4⟩ := hre hx hb
  ext y
  constructor
  · rintro ⟨hy, hyb⟩
    obtain ⟨g1, g2, g3, g4⟩ := hre (connectedComponentIn_subset _ _ hy) hyb
    have him : (y.1 : ℂ).im = (x.1 : ℂ).im := by
      -- the imaginary part cannot change its sign
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 (g2.trans h2.symm)).resolve_right fun h => ?_
      obtain ⟨z, hz, hz'⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
        (mem_connectedComponentIn hx) (f := fun z : SolidTorus => (z.1 : ℂ).im * (x.1 : ℂ).im)
        (by fun_prop) (show Real.exp (-1) / 2 ∈ _ from ⟨by
          show (y.1 : ℂ).im * (x.1 : ℂ).im ≤ _
          rw [h, neg_mul, ← sq, h2]
          linarith [Real.exp_pos (-1)], by
          show _ ≤ (x.1 : ℂ).im * (x.1 : ℂ).im
          rw [← sq, h2]
          linarith [exp_neg_one_le]⟩)
      have h5 : (z.1 : ℂ).im ^ 2 = (Real.exp (-1) / 2) ^ 2 := by
        rw [← hz', mul_pow, h2, mul_one]
      have h6 := Real.exp_pos (-1)
      rcases eq_top_or_le (connectedComponentIn_subset _ _ hz) with h7 | h7
      · have h8 : (z.1 : ℂ).im = 0 := by
          rw [h7]
          exact Complex.ofReal_im _
        rw [h8] at h5
        nlinarith
      · rw [← sq_abs] at h5
        nlinarith
    have hy1 : y.1 = x.1 := Subtype.ext (Complex.ext (g1.trans h1.symm) him)
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (g4.trans h4.symm)).imp (fun h => ?_) fun h => ?_
    · exact Prod.ext hy1 (Circle.ext (Complex.ext (g3.trans h3.symm) h))
    · refine Prod.ext hy1 (Circle.ext (Complex.ext ?_ h))
      show (y.2 : ℂ).re = -(x.2 : ℂ).re
      rw [g3, h3, neg_zero]
  · have hx' : x ∈ commonPoints := ⟨h1, hx.2⟩
    rintro (rfl | rfl)
    · exact ⟨mem_connectedComponentIn hx, hb⟩
    · obtain ⟨γ, hγ⟩ := exists_path hx' hb
      exact ⟨(isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (range_subset_iff.2 fun t => commonPoints_subset_tentPoints (hγ t)) ⟨1, γ.target⟩,
        neg_mem_boundary hb⟩

/-- Each annulus has two boundary circles, over the points of the circle with the real part `0`. -/
def root : ZMod 2 ≃ {z : Circle | (z : ℂ).re = 0} :=
  Equiv.ofBijective (fun i => ⟨Circle.exp (π / 2) * ZMod.toCircle i, by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
    show ((Circle.exp (π / 2) * ZMod.toCircle (j : ZMod 2) : Circle) : ℂ).re = 0
    rw [TorusKnotLevels.toCircle_two, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Real.cos_eq_zero_iff]
    exact ⟨j, by ring⟩⟩)
    ⟨fun i j h => ZMod.injective_toCircle (mul_left_cancel (congrArg Subtype.val h)), fun z => by
      obtain ⟨z, hz⟩ := z
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      change (Circle.exp s : ℂ).re = 0 at hz
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_eq_zero_iff] at hz
      obtain ⟨j, hj⟩ := hz
      refine ⟨(j : ZMod 2), Subtype.ext ?_⟩
      show Circle.exp (π / 2) * ZMod.toCircle (j : ZMod 2) = Circle.exp s
      rw [TorusKnotLevels.toCircle_two, ← Circle.exp_add, hj]
      congr 1
      ring⟩

theorem root_add_one (i : ZMod 2) : (root (i + 1) : Circle) = -root i := by
  show Circle.exp (π / 2) * ZMod.toCircle (i + 1) = -(Circle.exp (π / 2) * ZMod.toCircle i)
  rw [TorusKnotLevels.toCircle_add_one, mul_neg]

/-- The common points on the boundary. -/
def corner (d : ZMod 2 × ZMod 2) : SolidTorus := boundaryTorus (root d.1, root d.2)

theorem corner_mem (d : ZMod 2 × ZMod 2) : corner d ∈ tentPoints ∩ boundary 3 SolidTorus := by
  refine ⟨⟨(tentHeight_boundary_iff (Circle.norm_coe _)).2 (root d.1).2,
    collarHeight_eq_zero_iff.2 ((Circle.norm_coe _).trans ?_)⟩, (boundaryTorus _).2⟩
  show 1 = Real.exp (-((root d.2 : Circle) : ℂ).re)
  rw [(root d.2).2, neg_zero, Real.exp_zero]

theorem range_corner : range corner = tentPoints ∩ boundary 3 SolidTorus := by
  refine (range_subset_iff.2 corner_mem).antisymm ?_
  rintro x ⟨hx, hb⟩
  obtain ⟨⟨z, u⟩, h⟩ := boundaryTorus.surjective ⟨x, hb⟩
  obtain rfl : (boundaryTorus (z, u) : SolidTorus) = x := congrArg Subtype.val h
  obtain ⟨v, hv⟩ := root.surjective ⟨z, (tentHeight_boundary_iff (Circle.norm_coe _)).1 hx.1⟩
  obtain ⟨i, hi⟩ := root.surjective ⟨u, re_eq_zero_of_mem_boundary hx.2 hb⟩
  refine ⟨(v, i), ?_⟩
  rw [corner, hv, hi]

theorem component_corner (d : ZMod 2 × ZMod 2) :
    connectedComponentIn tentPoints (corner d) ∩ boundary 3 SolidTorus =
      {corner d, corner (d.1, d.2 + 1)} := by
  rw [component_tentPoints (corner_mem d).1 (corner_mem d).2, corner, corner, root_add_one]
  rfl

theorem exists_angle_corner (v : ZMod 2) : ∃ θ : ℤ → ℝ, StrictMono θ ∧
    ∀ j : ℤ, θ (j + (2 : ℕ)) = θ j + 2 * π ∧
      corner (v, j) = boundaryTorus (root v, Circle.exp (θ j)) := by
  refine ⟨fun j => π / 2 + j * π, fun a b hab => ?_, fun j => ⟨?_, ?_⟩⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (Int.cast_lt.2 hab) Real.pi_pos) _
  · push_cast
    ring
  · rw [Circle.exp_add, ← TorusKnotLevels.toCircle_two]
    rfl

end Published5.SolidTorusLevels
