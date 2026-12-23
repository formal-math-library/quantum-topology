/-
Model: an unknot in `S² × S¹` and its diagram.
-/
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold3.PushedArc
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An unknot in `S² × S¹`

A disk in `S² × S¹` meets the Heegaard torus in its diameter.  Its boundary is an unknot that winds
neither way around the circle, and the ends of the diameter make the diagram of genus one with two
crossings a diagram of it.

## Main definition

* `FurtherNotions.KnotFloer.HandleUnknot.unknot`: the boundary of the disk.

## Main result

* `FurtherNotions.KnotFloer.HandleUnknot.isKnotDiagram`: its diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FurtherNotions.KnotFloer.HandleUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The point `(x + i) / (x - i)` of the circle. -/
def cayley (x : ℝ) : Circle :=
  Circle.ofConjDivSelf (x - Complex.I) fun h => by simpa using congrArg Complex.im h

/-- Its value. -/
theorem coe_cayley (x : ℝ) :
    (cayley x : ℂ) = ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := by
  simp [cayley, Circle.ofConjDivSelf]

/-- Its denominator is not zero. -/
theorem sub_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

/-- Different numbers give different points. -/
theorem cayley_injective : Function.Injective cayley := fun x y h => by
  have h' := congrArg (fun u : Circle => (u : ℂ)) h
  simp only [coe_cayley] at h'
  rw [div_eq_div_iff (sub_I_ne_zero x) (sub_I_ne_zero y)] at h'
  have h2 : (x : ℂ) = y := by
    have h3 : (2 * Complex.I) * ((y : ℂ) - x) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h3 with h4 | h4
    · simp at h4
    · exact (sub_eq_zero.1 h4).symm
  exact_mod_cast h2

/-- Its real part. -/
theorem re_cayley (x : ℝ) : (cayley x : ℂ).re = (x ^ 2 - 1) / (x ^ 2 + 1) := by
  rw [coe_cayley, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

/-- Its imaginary part. -/
theorem im_cayley (x : ℝ) : (cayley x : ℂ).im = 2 * x / (x ^ 2 + 1) := by
  rw [coe_cayley, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  ring


/-- It depends smoothly on the number. -/
theorem contMDiff_cayley : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ cayley := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      fun x : ℝ => ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I)⁻¹ :=
    ContDiff.contMDiff ((Complex.ofRealCLM.contDiff.add contDiff_const).mul
      ((Complex.ofRealCLM.contDiff.sub contDiff_const).inv fun x => sub_I_ne_zero x))
  have h' := ContMDiff.codRestrict_sphere (n := 1) h fun x => by
    rw [← div_eq_mul_inv, ← coe_cayley]
    exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  exact h'.congr fun x => Subtype.ext (coe_cayley x)

/-- The bend of the disk towards the first axis: it is positive away from the two poles. -/
def bend (x z : ℝ) : ℝ := expNegInvGlue (1 / 4 - z ^ 2) + (1 - x ^ 2 - z ^ 2)

/-- The direction of a point of the disk. -/
def slope (x z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[bend x z, 0, z]

/-- The disk that the unknot bounds. -/
def disc (x z : ℝ) : Space := (sphereRetraction 2 (slope x z), cayley x)

/-- The bend is not negative on the disk. -/
theorem bend_nonneg {x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) : 0 ≤ bend x z :=
  add_nonneg (expNegInvGlue.nonneg _) (by linarith)

/-- It is positive near the diameter. -/
theorem bend_pos {x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) (hz : z ^ 2 < 1 / 4) : 0 < bend x z :=
  add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith)) (by linarith)

/-- The direction is not zero. -/
theorem slope_ne_zero {x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) : slope x z ≠ 0 := fun h0 => by
  have h2 : z = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  have h1 : bend x z = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  exact (bend_pos h (by rw [h2]; norm_num)).ne' h1

/-- Two vectors have one direction exactly when one is a positive multiple of the other. -/
theorem sphereRetraction_eq_iff {n : ℕ} {v w : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (hw : w ≠ 0) : sphereRetraction n v = sphereRetraction n w ↔ ∃ r : ℝ, 0 < r ∧ w = r • v := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [Schoenflies.coe_sphereRetraction hv, Schoenflies.coe_sphereRetraction hw] at h'
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨‖w‖ * ‖v‖⁻¹, mul_pos hw' (inv_pos.2 (norm_pos_iff.2 hv)), ?_⟩
    rw [mul_smul, h', smul_smul, mul_inv_cancel₀ hw'.ne', one_smul]
  · rintro ⟨r, hr, rfl⟩
    exact (Schoenflies.sphereRetraction_smul hr v).symm

/-- The disk is embedded. -/
theorem disc_injOn {x z x' z' : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) (h' : x' ^ 2 + z' ^ 2 ≤ 1)
    (he : disc x z = disc x' z') : x = x' ∧ z = z' := by
  have hx : x = x' := cayley_injective (congrArg Prod.snd he)
  subst hx
  refine ⟨rfl, ?_⟩
  obtain ⟨r, hr, hrw⟩ := (sphereRetraction_eq_iff (slope_ne_zero h) (slope_ne_zero h')).1
    (congrArg Prod.fst he)
  have h0 : bend x z' = r * bend x z := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hrw
  have h2 : z' = r * z := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hrw
  have key : ∀ {a b s : ℝ}, x ^ 2 + a ^ 2 ≤ 1 → x ^ 2 + b ^ 2 ≤ 1 → 1 < s →
      bend x b = s * bend x a → b = s * a → a = 0 := by
    intro a b s ha hb hs e0 e2
    by_contra hne
    have hlt : a ^ 2 < b ^ 2 := by
      rw [e2, mul_pow]
      have : 0 < a ^ 2 := by positivity
      exact lt_mul_left this (one_lt_pow₀ hs two_ne_zero)
    have hmono : expNegInvGlue (1 / 4 - b ^ 2) ≤ expNegInvGlue (1 / 4 - a ^ 2) :=
      expNegInvGlue.monotone (by linarith)
    have hbend : bend x b < bend x a := by
      unfold bend
      linarith
    have hnn := bend_nonneg ha
    nlinarith
  rcases lt_trichotomy r 1 with hr1 | hr1 | hr1
  · have := key (s := r⁻¹) h' h ((one_lt_inv₀ hr).2 hr1) (by rw [h0]; field_simp)
      (by rw [h2]; field_simp)
    rw [this] at h2 ⊢
    exact (mul_eq_zero.1 h2.symm).resolve_left hr.ne'
  · rw [h2, hr1, one_mul]
  · have := key h h' hr1 h0 h2
    rw [h2, this, mul_zero]

/-- A curve has a velocity where a function along it has one. -/
theorem mfderiv_ne_zero {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → M} {f : M → F} {t : ℝ} {v : F}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hf : MDifferentiableAt I 𝓘(ℝ, F) f (γ t))
    (h : HasDerivAt (fun t => f (γ t)) v t) (hv : v ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 := fun h0 => by
  have h1 := hasMFDerivAt_unique (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt)
    h.hasFDerivAt.hasMFDerivAt
  rw [h0] at h1
  exact hv ((one_smul ℝ v).symm.trans ((congrArg (fun A : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ]
    TangentSpace 𝓘(ℝ, F) (f (γ t)) => A (1 : ℝ)) h1).symm.trans
      (map_zero (mfderiv I 𝓘(ℝ, F) f (γ t)))))

/-- The direction is smooth along the boundary. -/
theorem contDiff_slope : ContDiff ℝ ∞ fun t => slope (Real.sin t) (Real.cos t) := by
  refine contDiff_piLp _ |>.2 fun i => ?_
  fin_cases i
  · exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (Real.contDiff_cos.pow 2))).add
      ((contDiff_const.sub (Real.contDiff_sin.pow 2)).sub (Real.contDiff_cos.pow 2))
  · exact contDiff_const
  · exact Real.contDiff_cos

/-- The boundary lies in the disk. -/
theorem sq_add_sq_le (t : ℝ) : Real.sin t ^ 2 + Real.cos t ^ 2 ≤ 1 :=
  (Real.sin_sq_add_cos_sq t).le

/-- The boundary of the disk is a smooth curve. -/
theorem contMDiff_boundary :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => disc (Real.sin t) (Real.cos t) :=
  SphereCircleModel.contMDiff_ofProd.comp (ContMDiff.prodMk
    (fun t => (Manifold.contMDiffAt_sphereRetraction (slope_ne_zero (sq_add_sq_le t))).comp t
      contDiff_slope.contMDiff.contMDiffAt)
    (contMDiff_cayley.comp Real.contDiff_sin.contMDiff))

/-- The velocity of the point of the circle. -/
theorem hasDerivAt_cayley (x : ℝ) :
    HasDerivAt (fun x => (cayley x : ℂ)) (-2 * Complex.I / ((x : ℂ) - Complex.I) ^ 2) x := by
  have h : HasDerivAt (fun x : ℝ => ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I)) _ x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const Complex.I).div
      ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const Complex.I) (sub_I_ne_zero x)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall coe_cayley)
  simp
  ring

/-- The height of the disk over the equator. -/
theorem disc_height {x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ 1) :
    ((disc x z).1 : EuclideanSpace ℝ (Fin 3)) 2 = ‖slope x z‖⁻¹ * z := by
  show (sphereRetraction 2 (slope x z) : EuclideanSpace ℝ (Fin 3)) 2 = _
  rw [Schoenflies.coe_sphereRetraction (slope_ne_zero h)]
  rfl

/-- **The unknot**: the boundary of the disk. -/
def unknot : Knot.Link (𝓡 3) Space 1 where
  toFun _ t := disc (Real.sin t) (Real.cos t)
  contMDiff' _ := contMDiff_boundary
  periodic' _ t := by simp
  mfderiv_ne_zero' _ t := by
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => disc (Real.sin t) (Real.cos t)) t :=
      (contMDiff_boundary t).mdifferentiableAt (by simp)
    by_cases hc : Real.cos t = 0
    · have hs : Real.sin t ≠ 0 := fun hs => by
        have := Real.sin_sq_add_cos_sq t
        simp [hc, hs] at this
      have hn : DifferentiableAt ℝ (fun t => ‖slope (Real.sin t) (Real.cos t)‖⁻¹) t :=
        ((contDiff_slope.differentiable (by simp) t).norm ℝ
          (slope_ne_zero (sq_add_sq_le t))).inv
            (norm_ne_zero_iff.2 (slope_ne_zero (sq_add_sq_le t)))
      refine mfderiv_ne_zero (f := fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
        (v := -(‖slope (Real.sin t) (Real.cos t)‖⁻¹ * Real.sin t)) hγ ?_ ?_ ?_
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp
          SphereCircleModel.contMDiff_coe_fst).mdifferentiableAt (by simp)
      · refine ((hn.hasDerivAt.mul (Real.hasDerivAt_cos t)).congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => disc_height (sq_add_sq_le t))
        simp [hc]
      · exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2
          (slope_ne_zero (sq_add_sq_le t)))) hs)
    · refine mfderiv_ne_zero (f := fun p : Space => (p.2 : ℂ)) hγ
        (SphereCircleModel.contMDiff_coe_snd.mdifferentiableAt (by simp))
        ((hasDerivAt_cayley (Real.sin t)).scomp t (Real.hasDerivAt_sin t)) ?_
      exact smul_ne_zero hc (div_ne_zero (by simp) (pow_ne_zero 2 (sub_I_ne_zero _)))
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨h1, h2⟩ := disc_injOn (sq_add_sq_le s) (sq_add_sq_le t) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h2 h1)
    exact ⟨k, by rw [hk]; ring⟩

/-- The disk is continuous. -/
theorem continuousOn_disc : ContinuousOn (fun q : ℝ × ℝ => disc q.1 q.2)
    {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1} := by
  have hs : Continuous fun q : ℝ × ℝ => slope q.1 q.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop) |>.add (by fun_prop)
    · exact continuous_const
    · exact continuous_snd
  exact fun q hq => ((ContinuousAt.comp (f := fun q : ℝ × ℝ => slope q.1 q.2)
    (Manifold.contMDiffAt_sphereRetraction (slope_ne_zero hq)).continuousAt hs.continuousAt).prodMk
      ((contMDiff_cayley.continuous.comp continuous_fst).continuousAt)).continuousWithinAt

/-- The point is never `1`. -/
theorem cayley_ne_one (x : ℝ) : cayley x ≠ 1 := fun h => by
  have h' := congrArg (fun u : Circle => (u : ℂ)) h
  simp only [coe_cayley, Circle.coe_one] at h'
  rw [div_eq_one_iff_eq (sub_I_ne_zero x)] at h'
  have := congrArg Complex.im h'
  norm_num at this

open FloerAnalysis (SphereCircleFinger.lowerCircle SphereCircleFinger.upperCircle)
open FloerAnalysis.SphereCircleFinger (offCircles)

/-- The disk meets the Heegaard torus in its diameter. -/
theorem disc_zero (x : ℝ) (hx : x ^ 2 ≤ 1) : disc x 0 = equator (cayley x) 1 := by
  have h0 : x ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := by simpa using hx
  have hb := bend_pos h0 (by norm_num)
  refine Prod.ext (Subtype.ext ?_) rfl
  show (sphereRetraction 2 (slope x 0) : EuclideanSpace ℝ (Fin 3)) = _
  rw [Schoenflies.coe_sphereRetraction (slope_ne_zero h0), coe_equator_fst]
  have hn : ‖slope x 0‖ = bend x 0 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [slope, Real.sqrt_sq_eq_abs, abs_of_pos hb]
  rw [hn]
  ext i
  fin_cases i <;> simp [slope, hb.ne']

/-- The diameter avoids the circles of the diagram. -/
theorem disc_zero_mem (x : ℝ) (hx : x ^ 2 ≤ 1) : disc x 0 ∈ offCircles := by
  have hm : disc x 0 ∈ lower ∩ upper := disc_zero x hx ▸ equator_mem _ _
  refine ⟨hm, ?_⟩
  rintro (h | h)
  · exact cayley_ne_one x ((FloerAnalysis.SphereCircleFinger.mem_lowerCircle hm).1 h)
  · refine cayley_ne_one x (((FloerAnalysis.SphereCircleFinger.mem_upperCircle hm).1 h).trans ?_)
    rw [disc_zero x hx, FloerAnalysis.SphereCircleFinger.height_equator]
    simp

/-- The rate at which a point leaves the diameter. -/
theorem sin_cos_sub {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (α : ℝ) :
    Real.sin ((2 + ε / 2) * Real.pi - α) = ε * Real.cos α ∧
      Real.cos ((2 + ε / 2) * Real.pi - α) = ε * Real.sin α := by
  rcases hε with rfl | rfl
  · rw [show (2 + 1 / 2) * Real.pi - α = Real.pi / 2 - α + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    simp
  · rw [show (2 + -1 / 2) * Real.pi - α = Real.pi / 2 - α + Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    simp

/-- Each half of the unknot is pushed into the diameter through one handlebody, off the meridian
disk. -/
theorem isPushedArc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {H H' C : Set Space}
    (hH : ∀ p, p ∈ H ↔ 0 ≤ ε * (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hH' : ∀ p, p ∈ H' ↔ ε * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0)
    (hC : ∀ x : ℝ, x ^ 2 ≤ 1 → disc x 0 ∉ C) :
    Manifold3.IsPushedArc H H' C (disc (-ε) 0) (disc ε 0)
      (unknot 0 '' Icc ((1 + ε / 2) * Real.pi) ((2 + ε / 2) * Real.pi)) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε2
  have hmem : ∀ u ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}, (ε * u.re) ^ 2 + (ε * u.im) ^ 2 ≤ 1 := by
    intro u hu
    have := (Manifold3.norm_le_one_iff_sq u).1 hu.1
    rw [mul_pow, mul_pow, hε2]
    linarith
  have hheight : ∀ u ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.im},
      ε * ((disc (ε * u.re) (ε * u.im)).1 : EuclideanSpace ℝ (Fin 3)) 2 =
        ‖slope (ε * u.re) (ε * u.im)‖⁻¹ * u.im := fun u hu => by
    rw [disc_height (hmem u hu)]
    linear_combination ‖slope (ε * u.re) (ε * u.im)‖⁻¹ * u.im * hε2
  have hpos : ∀ u ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}, 0 < ‖slope (ε * u.re) (ε * u.im)‖⁻¹ :=
    fun u hu => inv_pos.2 (norm_pos_iff.2 (slope_ne_zero (hmem u hu)))
  refine ⟨fun u => disc (ε * u.re) (ε * u.im), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_disc.comp (f := fun u : ℂ => (ε * u.re, ε * u.im)) (by fun_prop) hmem
  · intro u hu v hv h
    obtain ⟨h1, h2⟩ := disc_injOn (hmem u hu) (hmem v hv) h
    exact Complex.ext (mul_left_cancel₀ hε0 h1) (mul_left_cancel₀ hε0 h2)
  · rintro _ ⟨u, hu, rfl⟩
    rw [hH, hheight u hu]
    exact mul_nonneg (hpos u hu).le hu.2
  · intro u hu
    rw [hH', hheight u hu]
    exact ⟨fun h => le_antisymm (nonpos_of_mul_nonpos_right h (hpos u hu)) hu.2,
      fun h => by rw [h, mul_zero]⟩
  · simp
  · simp
  · apply Subset.antisymm
    · rintro _ ⟨u, ⟨hu, hi⟩, rfl⟩
      have h1 : u.re = Real.cos (Complex.arg u) := by
        rw [Complex.cos_arg (by simp [← norm_pos_iff, hu]), hu, div_one]
      have h2 : u.im = Real.sin (Complex.arg u) := by rw [Complex.sin_arg, hu, div_one]
      refine ⟨(2 + ε / 2) * Real.pi - Complex.arg u, ⟨?_, ?_⟩, ?_⟩
      · linarith [Complex.arg_le_pi u]
      · linarith [Complex.arg_nonneg_iff.2 hi]
      · show disc _ _ = disc _ _
        rw [(sin_cos_sub hε _).1, (sin_cos_sub hε _).2, h1, h2]
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨α, hα⟩ : ∃ α, α = (2 + ε / 2) * Real.pi - t := ⟨_, rfl⟩
      have ht' : t = (2 + ε / 2) * Real.pi - α := by rw [hα]; ring
      refine ⟨Complex.exp (α * Complex.I), ⟨Complex.norm_exp_ofReal_mul_I α, ?_⟩, ?_⟩
      · rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
      · show disc _ _ = disc (Real.sin t) (Real.cos t)
        rw [ht', (sin_cos_sub hε _).1, (sin_cos_sub hε _).2, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
  · intro u hu h0
    simp only [h0, mul_zero]
    refine hC _ ?_
    have := hmem u hu
    rw [h0, mul_zero] at this
    linarith

/-- **A diagram of the unknot**: the diagram of genus one with two crossings and the ends of the
diameter as basepoints. -/
theorem isKnotDiagram : Manifold3.IsKnotDiagram 1 1 lower upper
    FloerAnalysis.SphereCircleFinger.lowerCircle FloerAnalysis.SphereCircleFinger.upperCircle
    ![disc (-1) 0] ![disc 1 0] unknot := by
  have hw := disc_zero_mem (-1) (by norm_num)
  have hz := disc_zero_mem 1 (by norm_num)
  obtain ⟨hd, htr, -⟩ := Manifold3.isPointedHeegaardDiagram_one_iff.1
    (FloerAnalysis.SphereCircleFinger.isPointedHeegaardDiagram hw)
  have hπ := Real.pi_pos
  have hC : ∀ x : ℝ, x ^ 2 ≤ 1 → disc x 0 ∉ Manifold3.circleSet
      FloerAnalysis.SphereCircleFinger.lowerCircle ∧ disc x 0 ∉ Manifold3.circleSet
      FloerAnalysis.SphereCircleFinger.upperCircle := fun x hx =>
    not_or.1 (disc_zero_mem x hx).2
  refine Manifold3.isKnotDiagram_one_of_isPushedArc hd htr hw hz ?_ (s := (1 + -1 / 2) * Real.pi)
    (t := (2 + -1 / 2) * Real.pi) (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · intro h
    have := (disc_injOn (by norm_num) (by norm_num) h).1
    norm_num at this
  · show disc _ _ = disc _ _
    rw [show (1 + -1 / 2) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
  · show disc _ _ = disc _ _
    rw [show (2 + -1 / 2) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_zero]
  · have := isPushedArc (ε := -1) (Or.inr rfl) (H := lower) (H' := upper) (fun p => ?_)
      (fun p => ?_)
      fun x hx => (hC x hx).1
    · rwa [neg_neg] at this
    · simp [lower]
    · simp [upper]
  · have := isPushedArc (ε := 1) (Or.inl rfl) (H := upper) (H' := lower) (fun p => ?_) (fun p => ?_)
      fun x hx => (hC x hx).2
    · convert this using 3 <;> ring
    · simp [upper]
    · simp [lower]

end FurtherNotions.KnotFloer.HandleUnknot
