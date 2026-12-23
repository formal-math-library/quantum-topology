/-
The torus cut along a meridian.
-/
import Canon.Lemmas.Manifold.SmoothLeftInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The torus cut along a meridian

The torus `Circle × Circle` without the meridian `Circle × {1}` is diffeomorphic to the plane
without the origin, by a chart which is in polar coordinates near the two sides of the meridian.

## Main definitions and results

* `Surface.MeridianCut.chart`: the chart of the cut torus;
* `Surface.MeridianCut.contMDiffOn_chart`, `Surface.MeridianCut.contMDiffOn_chart_symm`: it is a
  diffeomorphism;
* `Surface.MeridianCut.chart_of_small`, `Surface.MeridianCut.chart_of_large`: its values near the
  two sides;
* `Surface.MeridianCut.isSmoothEmbedding_annulus`: the annulus round the meridian is smoothly
  embedded.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Surface.MeridianCut

/-- The height on the torus of the points of modulus `r` in the plane. -/
def height (r : ℝ) : ℝ := 2 * Real.arctan r + π * Real.smoothTransition (r - 1)

theorem contDiff_height : ContDiff ℝ ∞ height :=
  (contDiff_const.mul Real.contDiff_arctan).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem deriv_height_pos (r : ℝ) : 0 < deriv height r := by
  have h1 : HasDerivAt (fun r => 2 * Real.arctan r) (2 * (1 / (1 + r ^ 2))) r :=
    (Real.hasDerivAt_arctan r).const_mul 2
  have hs : DifferentiableAt ℝ Real.smoothTransition (r - 1) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have h2 : HasDerivAt (fun r => π * Real.smoothTransition (r - 1))
      (π * deriv Real.smoothTransition (r - 1)) r := (hs.hasDerivAt.comp_sub_const r 1).const_mul π
  have hd : deriv height r = _ := (h1.add h2).deriv
  rw [hd]
  have : 0 ≤ deriv Real.smoothTransition (r - 1) := Real.smoothTransition.monotone.deriv_nonneg
  positivity

theorem strictMono_height : StrictMono height :=
  strictMono_of_deriv_pos deriv_height_pos

theorem height_of_le {r : ℝ} (h : r ≤ 1) : height r = 2 * Real.arctan r := by
  rw [height, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem height_of_ge {r : ℝ} (h : 2 ≤ r) : height r = 2 * Real.arctan r + π := by
  rw [height, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem height_mem {r : ℝ} (hr : 0 < r) : height r ∈ Ioo 0 (2 * π) := by
  have h1 := Real.arctan_lt_pi_div_two r
  have h2 : Real.smoothTransition (r - 1) ≤ 1 := Real.smoothTransition.le_one _
  have h3 := strictMono_height hr
  rw [height_of_le zero_le_one, Real.arctan_zero, mul_zero] at h3
  refine ⟨h3, ?_⟩
  rw [height]
  nlinarith [Real.pi_pos]

theorem exists_height_eq {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    ∃ r, 0 < r ∧ height r = y := by
  obtain ⟨b, hb2, hb⟩ : ∃ b, 2 ≤ b ∧ y < height b := by
    rcases lt_or_ge y (π + 2 * Real.arctan 2) with h | h
    · exact ⟨2, le_rfl, by rw [height_of_ge le_rfl]; linarith⟩
    · refine ⟨max 2 (Real.tan ((y - π) / 2) + 1), le_max_left _ _, ?_⟩
      rw [height_of_ge (le_max_left _ _)]
      have := Real.arctan_strictMono (show Real.tan ((y - π) / 2) <
        max 2 (Real.tan ((y - π) / 2) + 1) from (lt_add_one _).trans_le (le_max_right _ _))
      rw [Real.arctan_tan (by linarith [hy.1]) (by linarith [hy.2])] at this
      linarith
  have h0 : height 0 = 0 := by rw [height_of_le zero_le_one]; simp
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ b)
    contDiff_height.continuous.continuousOn
    (show y ∈ Icc _ _ from ⟨h0.le.trans hy.1.le, hb.le⟩)
  exact ⟨r, hr.1.lt_of_ne (fun h => hy.1.ne (by rw [← hry, ← h, h0])), hry⟩

theorem contDiffAt_invFun_height {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    ContDiffAt ℝ ∞ (invFun height) y := by
  obtain ⟨r, -, rfl⟩ := exists_height_eq hy
  have hf := contDiff_height.contDiffAt (x := r)
  have hs := hf.hasStrictDerivAt (by simp)
  let f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (deriv_height_pos r).ne')
  have hd : HasFDerivAt height (f' : ℝ →L[ℝ] ℝ) r :=
    (hs.hasStrictFDerivAt_equiv (deriv_height_pos r).ne').hasFDerivAt
  refine (hf.to_localInverse hd (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [((hf.toOpenPartialHomeomorph height hd (by simp)).open_target).mem_nhds
    (hf.image_mem_toOpenPartialHomeomorph_target hd (by simp))] with x hx
  refine strictMono_height.injective ?_
  have hx' : height (hf.localInverse hd (by simp) x) = x :=
    (hf.toOpenPartialHomeomorph height hd (by simp)).right_inv hx
  rw [hx']
  exact invFun_eq ⟨_, hx'⟩

theorem angle_mem {p : Circle × Circle} (hp : p.2 ≠ 1) :
    π + Complex.arg (-(p.2 : ℂ)) ∈ Ioo 0 (2 * π) := by
  refine ⟨by linarith [Complex.neg_pi_lt_arg (-(p.2 : ℂ))], ?_⟩
  have : Complex.arg (-(p.2 : ℂ)) ≠ π := fun h => hp (Circle.ext (by
    have h' := Complex.norm_mul_exp_arg_mul_I (-(p.2 : ℂ))
    rw [norm_neg, Circle.norm_coe, h, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I,
      neg_inj] at h'
    simp [← h']))
  linarith [lt_of_le_of_ne (Complex.arg_le_pi _) this]

/-- The chart of the cut torus: polar angle and modulus. -/
def chart : PartialEquiv ℂ (Circle × Circle) where
  toFun z := (Circle.exp (Complex.arg z), Circle.exp (height ‖z‖))
  invFun p := (invFun height (π + Complex.arg (-(p.2 : ℂ))) : ℝ) * (p.1 : ℂ)
  source := {0}ᶜ
  target := {p | p.2 ≠ 1}
  map_source' z hz h := by
    have hy := height_mem (norm_pos_iff.2 (mem_compl_singleton_iff.1 hz))
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    rw [hm] at hy
    have h0 : (0 : ℝ) < m := pos_of_mul_pos_left hy.1 Real.two_pi_pos.le
    have h1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hy.2]) Real.two_pi_pos.le
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < 1 := by exact_mod_cast h1
    omega
  map_target' p hp := by
    obtain ⟨r, hr, hry⟩ := exists_height_eq (angle_mem hp)
    simp only [← hry, leftInverse_invFun strictMono_height.injective r, mem_compl_iff,
      mem_singleton_iff]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  left_inv' z hz := by
    have hy := height_mem (norm_pos_iff.2 (mem_compl_singleton_iff.1 hz))
    have harg : π + Complex.arg (-(Circle.exp (height ‖z‖) : ℂ)) = height ‖z‖ := by
      have : -(Circle.exp (height ‖z‖) : ℂ) = Circle.exp (height ‖z‖ - π) := by
        rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          Complex.exp_pi_mul_I, div_neg, div_one]
      rw [this, Circle.arg_exp (by linarith [hy.1]) (by linarith [hy.2])]
      ring
    simp only [harg, leftInverse_invFun strictMono_height.injective ‖z‖]
    exact Complex.norm_mul_exp_arg_mul_I z
  right_inv' p hp := by
    obtain ⟨r, hr, hry⟩ := exists_height_eq (angle_mem hp)
    simp only [← hry, leftInverse_invFun strictMono_height.injective r]
    refine Prod.ext ?_ ?_
    · simp only [Complex.arg_real_mul _ hr, Circle.exp_arg]
    · simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [hry]
      refine Circle.ext ?_
      rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        neg_one_mul]
      have := Complex.norm_mul_exp_arg_mul_I (-(p.2 : ℂ))
      rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
      rw [this, neg_neg]

theorem contMDiffAt_expArg {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z => Circle.exp (Complex.arg z)) z := by
  have arg_smooth : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg w := by
    intro w hw
    rw [show Complex.arg = fun w => Complex.imCLM (Complex.log w) from
      funext fun w => (Complex.log_im w).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log (n := ∞) hw)).restrict_scalars ℝ)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact contMDiff_circleExp.contMDiffAt.comp z (arg_smooth h).contMDiffAt
  · refine ((contMDiff_circleExp.contMDiffAt.comp z ((((arg_smooth h).comp z
      contDiff_neg.contDiffAt).add (contDiffAt_const (c := π)))).contMDiffAt)).congr_of_eventuallyEq
      ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with u hu
    refine Circle.ext ?_
    have h1 := Complex.norm_mul_exp_arg_mul_I (-u)
    rw [norm_neg] at h1
    have h2 := Complex.norm_mul_exp_arg_mul_I u
    simp only [Function.comp_apply, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg, mul_one]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)) ?_
    rw [h2, mul_neg, h1, neg_neg]

theorem contMDiffOn_chart :
    ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ chart chart.source := fun z hz => by
  have hz' : z ≠ 0 := mem_compl_singleton_iff.1 hz
  exact ((contMDiffAt_expArg hz').prodMk (contMDiff_circleExp.contMDiffAt.comp z
    (contDiff_height.contDiffAt.comp z (contDiffAt_norm ℝ hz')).contMDiffAt)).contMDiffWithinAt

theorem contMDiffOn_chart_symm :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ chart.symm chart.target := fun p hp => by
  have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Circle × Circle => (q.2 : ℂ)) p :=
    ((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_snd).contMDiffAt
  have hs : -(p.2 : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, by simp⟩
    linarith [(angle_mem hp).2]
  have ha : ContDiffAt ℝ ∞ (fun w : ℂ => π + (Complex.log (-w)).im) (p.2 : ℂ) :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _
      (((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ).comp _ contDiff_neg.contDiffAt))
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : Circle × Circle => ((invFun height (π + Complex.arg (-(q.2 : ℂ))) : ℝ) : ℂ))
      p := by
    simp only [← Complex.log_im]
    refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_invFun_height ?_).comp _ ha)).contMDiffAt).comp p h1
    rw [Complex.log_im]
    exact angle_mem hp
  exact (contDiff_mul.contMDiff.contMDiffAt.comp p (h2.prodMk_space
    ((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_fst).contMDiffAt)).contMDiffWithinAt

/-- Near the origin the chart is in polar coordinates at the upper side of the meridian. -/
theorem chart_of_small {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (w : Circle) :
    chart (r * w) = (w, Circle.exp (2 * Real.arctan r)) := by
  show (Circle.exp (Complex.arg _), Circle.exp (height ‖_‖)) = _
  rw [Complex.arg_real_mul _ hr, Circle.exp_arg, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le, height_of_le hr1]

/-- Near infinity the chart is in polar coordinates at the lower side of the meridian. -/
theorem chart_of_large {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (w : Circle) :
    chart ((r⁻¹ : ℝ) * w) = (w, Circle.exp (2 * Real.arctan (-r))) := by
  show (Circle.exp (Complex.arg _), Circle.exp (height ‖_‖)) = _
  rw [Complex.arg_real_mul _ (inv_pos.2 hr), Circle.exp_arg, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le,
    height_of_ge (by rw [le_inv_comm₀ two_pos hr]; linarith), Real.arctan_inv_of_pos hr,
    Real.arctan_neg, show 2 * (π / 2 - Real.arctan r) + π = 2 * -Real.arctan r + 2 * π by ring,
    Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The annulus round the meridian. -/
def annulus (p : Circle × ℝ) : Circle × Circle := (p.1, Circle.exp (2 * Real.arctan p.2))

/-- The points of the torus off the circle opposite to the meridian. -/
def annulusRange : Set (Circle × Circle) := {q | (q.2 : ℂ) ∈ Complex.slitPlane}

theorem isOpen_annulusRange : IsOpen annulusRange :=
  Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp continuous_snd)

theorem annulus_mem (p : Circle × ℝ) : annulus p ∈ annulusRange := by
  have h1 := Real.arctan_lt_pi_div_two p.2
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
  simp only [annulus] at h
  rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan p.2]) (by linarith)] at h
  linarith

/-- The coordinates of the annulus. -/
def annulusInv (q : Circle × Circle) : Circle × ℝ := (q.1, Real.tan (Complex.arg (q.2 : ℂ) / 2))

theorem annulusInv_annulus (p : Circle × ℝ) : annulusInv (annulus p) = p := by
  simp only [annulusInv, annulus]
  rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan p.2])
    (by linarith [Real.arctan_lt_pi_div_two p.2]), mul_div_cancel_left₀ _ two_ne_zero,
    Real.tan_arctan]

theorem contMDiff_annulus :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ annulus :=
  contMDiff_fst.prodMk (contMDiff_circleExp.comp
    ((contDiff_const.mul Real.contDiff_arctan).contMDiff.comp contMDiff_snd))

theorem contMDiffOn_annulusInv :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ annulusInv annulusRange := fun q hq => by
  have ha := Complex.arg_le_pi (q.2 : ℂ)
  have hb := Complex.neg_pi_lt_arg (q.2 : ℂ)
  have hne := (Complex.mem_slitPlane_iff_arg.1 hq).1
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => Real.tan (Complex.arg w / 2)) (q.2 : ℂ) :=
    (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by
      linarith [lt_of_le_of_ne ha hne]⟩).ne').comp (q.2 : ℂ)
      ((Manifold.contDiffAt_arg hq).div_const 2)
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Circle × Circle => (q.2 : ℂ)) q :=
    (Manifold.contMDiff_circle_coe.comp contMDiff_snd).contMDiffAt
  exact (contMDiffAt_fst.prodMk (h.contMDiffAt.comp q h2)).contMDiffWithinAt

/-- The annulus round the meridian is a smooth embedding. -/
theorem isSmoothEmbedding_annulus :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ annulus :=
  Manifold.isSmoothEmbedding_prod_prod_of_contMDiffOn_leftInverse (by simp) isOpen_annulusRange
    annulus_mem contMDiff_annulus contMDiffOn_annulusInv annulusInv_annulus

/-- The retraction of two disjoint tori onto the first which is constant on the second. -/
def firstTorus : (Circle × Circle) ⊕ (Circle × Circle) → Circle × Circle := Sum.elim id fun _ => 1

theorem contMDiff_firstTorus :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ firstTorus :=
  contMDiff_id.sumElim contMDiff_const

/-- The annulus round the meridian of the first of two disjoint tori is a smooth embedding. -/
theorem isSmoothEmbedding_inl_annulus :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p => (Sum.inl (annulus p) : (Circle × Circle) ⊕ (Circle × Circle)) :=
  Manifold.isSmoothEmbedding_prod_prod_of_contMDiffOn_leftInverse (g := annulusInv ∘ firstTorus)
    (by simp) (isOpen_annulusRange.preimage contMDiff_firstTorus.continuous) annulus_mem
    (ContMDiff.inl.comp contMDiff_annulus)
    (contMDiffOn_annulusInv.comp contMDiff_firstTorus.contMDiffOn fun _ h => h) annulusInv_annulus

end Surface.MeridianCut

end
