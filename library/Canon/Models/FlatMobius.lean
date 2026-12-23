import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyConstant.Basic

open Set Filter Topology

noncomputable section

namespace Canon.Models.FlatMobius

/-- The two charts of the circle: chart `false` omits `1`, chart `true` omits `-1`. -/
def mobiusBaseSet (i : Bool) : Set Circle := {z | z ≠ if i then -1 else 1}

/-- The imaginary part of a point of the circle depends continuously on the point. -/
theorem continuous_im_coe : Continuous fun z : Circle ↦ (z : ℂ).im :=
  Complex.continuous_im.comp continuous_subtype_val

/-- Off `±1`, a point of the circle has nonzero imaginary part. -/
theorem im_ne_zero {z : Circle} (h1 : z ≠ 1) (h2 : z ≠ -1) : (z : ℂ).im ≠ 0 := by
  intro h
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact h1 (Circle.ext (Complex.ext (by simp only [Circle.coe_one, Complex.one_re]; linarith)
      (by simp [h])))
  · exact h2 (Circle.ext (Complex.ext
      (by simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]; linarith)
      (by simp [h])))

/-- The transition on the overlap: `+1` on the upper, `-1` on the lower half circle. -/
def mobiusSign (z : Circle) : ℝ →L[ℝ] ℝ :=
  if 0 < (z : ℂ).im then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ

/-- The Möbius transition is an involution. -/
theorem mobiusSign_mobiusSign (z : Circle) (v : ℝ) : mobiusSign z (mobiusSign z v) = v := by
  unfold mobiusSign; split_ifs <;>
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_neg]

/-- Off the real axis the Möbius transition is constant near the point. -/
theorem mobiusSign_eventually {z : Circle} (h : (z : ℂ).im ≠ 0) :
    ∀ᶠ y in 𝓝 z, mobiusSign y = mobiusSign z := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [(continuous_im_coe.tendsto z).eventually (gt_mem_nhds h)] with y hy
    simp [mobiusSign, hy.not_gt, h.not_gt]
  · filter_upwards [(continuous_im_coe.tendsto z).eventually (lt_mem_nhds h)] with y hy
    simp [mobiusSign, hy, h]

/-- A point in the overlap of two different charts is off the real axis. -/
theorem im_ne_zero_of_mem {i j : Bool} (hij : i ≠ j) {z : Circle}
    (hz : z ∈ mobiusBaseSet i ∩ mobiusBaseSet j) : (z : ℂ).im ≠ 0 := by
  obtain ⟨hi, hj⟩ := hz
  cases i <;> cases j <;> simp_all [mobiusBaseSet] <;> first
    | exact im_ne_zero hi hj | exact im_ne_zero hj hi

open scoped Classical in
/-- Every point of the circle lies in the chart `S¹ \ {1}` or in the chart `S¹ \ {-1}`. -/
theorem mem_mobiusBaseSet_decide (z : Circle) : z ∈ mobiusBaseSet (decide (z = 1)) := by
  by_cases h : z = 1
  · subst h; simpa [mobiusBaseSet] using (Circle.neg_ne_self 1).symm
  · simp [mobiusBaseSet, h]

open scoped Classical in
/-- The Möbius cocycle on the two-chart atlas of the circle. -/
def mobiusCore : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet := mobiusBaseSet
  isOpen_baseSet _ := isOpen_compl_singleton
  indexAt z := decide (z = 1)
  mem_baseSet_at := mem_mobiusBaseSet_decide
  coordChange i j z := if i = j then ContinuousLinearMap.id ℝ ℝ else mobiusSign z
  coordChange_self _ _ _ _ := by simp only [↓reduceIte, ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simpa [hij] using continuousOn_const
    · simp only [hij, if_false]
      intro z hz
      exact (continuousAt_const.congr
        (Filter.EventuallyEq.symm (mobiusSign_eventually (im_ne_zero_of_mem hij hz)))
        ).continuousWithinAt
  coordChange_comp i j k z _ v := by
    cases i <;> cases j <;> cases k <;> simp [mobiusSign_mobiusSign]

/-- The flatness law at the Möbius cocycle: each coordinate change is locally constant on the
overlap of its two charts. -/
theorem mobiusCore_eventually_coordChange_eq (i j : Bool) (x : Circle)
    (hx : x ∈ mobiusCore.baseSet i ∩ mobiusCore.baseSet j) :
    ∀ᶠ y in 𝓝 x, mobiusCore.coordChange i j y = mobiusCore.coordChange i j x := by
  by_cases hij : i = j
  · simp [mobiusCore, hij]
  · simpa [mobiusCore, hij] using mobiusSign_eventually (im_ne_zero_of_mem hij hx)

open scoped Classical in
/-- The trivial cocycle on the same two-chart atlas of the circle: every coordinate change is
the identity. -/
def trivCore : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet := mobiusBaseSet
  isOpen_baseSet _ := isOpen_compl_singleton
  indexAt z := decide (z = 1)
  mem_baseSet_at := mem_mobiusBaseSet_decide
  coordChange _ _ _ := ContinuousLinearMap.id ℝ ℝ
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp _ _ _ _ _ _ := rfl

/-- The flatness law at the trivial cocycle: its coordinate changes are constant. -/
theorem trivCore_eventually_coordChange_eq (i j : Bool) (x : Circle)
    (_ : x ∈ trivCore.baseSet i ∩ trivCore.baseSet j) :
    ∀ᶠ y in 𝓝 x, trivCore.coordChange i j y = trivCore.coordChange i j x :=
  Eventually.of_forall fun _ ↦ rfl

/-- A function locally constant at every point of a set is constant on each preconnected
subset. -/
theorem eq_of_eventually_eq {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℝ}
    (hf : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) (hU : IsPreconnected U) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) : f x = f y := by
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have hl : IsLocallyConstant fun p : U ↦ f p := (IsLocallyConstant.iff_eventually_eq _).2
    fun p ↦ (continuous_subtype_val.tendsto p).eventually (hf p p.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The point `-1` of the circle is `exp(iπ)`. -/
theorem exp_pi : Circle.exp Real.pi = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The chart `S¹ \ {1}` is the image of the open interval `(0, 2π)`. -/
theorem mobiusBaseSet_false : mobiusBaseSet false = Circle.exp '' Ioo 0 (2 * Real.pi) := by
  ext z
  change z ≠ 1 ↔ _
  constructor
  · intro hz
    have h0 : Complex.arg (z : ℂ) ≠ 0 := fun h ↦ hz (Circle.arg_eq_zero.1 h)
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 := Complex.arg_le_pi (z : ℂ)
    rcases h0.lt_or_gt with h | h
    · refine ⟨Complex.arg (z : ℂ) + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.exp_add_two_pi, Circle.exp_arg]
    · exact ⟨Complex.arg (z : ℂ), ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg z⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have hp := Real.pi_pos
    have hn0 : (0 : ℝ) < n := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have hn1 : (n : ℝ) < 1 := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have a : 0 < n := by exact_mod_cast hn0
    have b : n < 1 := by exact_mod_cast hn1
    omega

/-- The chart `S¹ \ {-1}` is the image of the open interval `(-π, π)`. -/
theorem mobiusBaseSet_true : mobiusBaseSet true = Circle.exp '' Ioo (-Real.pi) Real.pi := by
  ext z
  change z ≠ -1 ↔ _
  constructor
  · intro hz
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 := Complex.arg_le_pi (z : ℂ)
    have h3 : Complex.arg (z : ℂ) ≠ Real.pi := fun h ↦
      hz (by rw [← Circle.exp_arg z, h, exp_pi])
    exact ⟨Complex.arg (z : ℂ), ⟨h1, lt_of_le_of_ne h2 h3⟩, Circle.exp_arg z⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ h
    have := Circle.arg_exp ht0 ht1.le
    rw [h, ← exp_pi, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at this
    exact ht1.ne this.symm

/-- Each chart of the two-chart atlas of the circle is preconnected. -/
theorem isPreconnected_mobiusBaseSet (i : Bool) : IsPreconnected (mobiusBaseSet i) := by
  cases i
  · rw [mobiusBaseSet_false]
    exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn
  · rw [mobiusBaseSet_true]
    exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- The only flat section of the Möbius bundle is zero: a section whose representative in each
chart is locally constant vanishes everywhere. -/
theorem mobiusCore_flat_section_eq_zero (s : ∀ z, mobiusCore.Fiber z)
    (hs : ∀ i, ∀ z ∈ mobiusCore.baseSet i, ∀ᶠ y in 𝓝 z,
      mobiusCore.coordChange (mobiusCore.indexAt y) i y (s y) =
        mobiusCore.coordChange (mobiusCore.indexAt z) i z (s z)) (z : Circle) : s z = 0 := by
  set r : Bool → Circle → ℝ :=
    fun i y ↦ mobiusCore.coordChange (mobiusCore.indexAt y) i y (s y) with hr
  have hconst : ∀ i, ∀ x ∈ mobiusBaseSet i, ∀ y ∈ mobiusBaseSet i, r i x = r i y :=
    fun i x hx y hy ↦ eq_of_eventually_eq (hs i) (isPreconnected_mobiusBaseSet i) hx hy
  have hcomp : ∀ y, y ∈ mobiusBaseSet false → y ∈ mobiusBaseSet true →
      r true y = mobiusSign y (r false y) := fun y h0 h1 ↦ by
    have := mobiusCore.coordChange_comp (mobiusCore.indexAt y) false true y
      ⟨⟨mobiusCore.mem_baseSet_at y, h0⟩, h1⟩ (s y)
    simp only [hr, ← this]
    simp [mobiusCore]
  have hp := Real.pi_pos
  set p := Circle.exp (Real.pi / 2)
  set q := Circle.exp (-(Real.pi / 2))
  have hpi : (p : ℂ).im = 1 := by simp [p]
  have hqi : (q : ℂ).im = -1 := by simp [q]
  have mem : ∀ {w : Circle}, (w : ℂ).im ≠ 0 → ∀ i, w ∈ mobiusBaseSet i := fun hw i ↦ by
    cases i <;> rintro rfl <;> simp only [Circle.coe_one, Circle.coe_neg, Complex.neg_im,
      Complex.one_im, neg_zero, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] at hw
  have hp0 := mem (w := p) (by rw [hpi]; norm_num)
  have hq0 := mem (w := q) (by rw [hqi]; norm_num)
  have e1 := hcomp p (hp0 false) (hp0 true)
  have e2 := hcomp q (hq0 false) (hq0 true)
  have e3 := hconst false p (hp0 false) q (hq0 false)
  have e4 := hconst true p (hp0 true) q (hq0 true)
  simp only [mobiusSign, hpi, zero_lt_one, if_true, ContinuousLinearMap.id_apply] at e1
  norm_num [mobiusSign, hqi] at e2
  have hr0 : ∀ i, ∀ x ∈ mobiusBaseSet i, r i x = 0 := by
    intro i x hx
    cases i
    · rw [hconst false x hx p (hp0 false)]; linarith
    · rw [hconst true x hx p (hp0 true)]; linarith
  exact (mobiusCore.coordChange_self _ z (mobiusCore.mem_baseSet_at z) (s z)).symm.trans
    (hr0 _ z (mobiusCore.mem_baseSet_at z))

/-- The constant section `1` of the trivial two-chart bundle over the circle is flat and
nonzero. -/
theorem trivCore_flat_section_one :
    (∀ i, ∀ z ∈ trivCore.baseSet i, ∀ᶠ y in 𝓝 z,
      trivCore.coordChange (trivCore.indexAt y) i y (1 : ℝ) =
        trivCore.coordChange (trivCore.indexAt z) i z (1 : ℝ)) ∧ (1 : ℝ) ≠ 0 :=
  ⟨fun _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl, one_ne_zero⟩

/-- The Möbius transition is `+1` at `i` and `-1` at `-i`, and both points lie in the overlap
of the two charts: the transition is not globally constant on the overlap. -/
theorem mobiusCore_coordChange_I :
    mobiusCore.coordChange false true (Circle.exp (Real.pi / 2)) = ContinuousLinearMap.id ℝ ℝ ∧
    mobiusCore.coordChange false true (Circle.exp (-(Real.pi / 2))) =
      -ContinuousLinearMap.id ℝ ℝ ∧
    Circle.exp (Real.pi / 2) ∈ mobiusCore.baseSet false ∩ mobiusCore.baseSet true ∧
    Circle.exp (-(Real.pi / 2)) ∈ mobiusCore.baseSet false ∩ mobiusCore.baseSet true := by
  have mem : ∀ {w : Circle}, (w : ℂ).im ≠ 0 → ∀ i, w ∈ mobiusBaseSet i := fun hw i ↦ by
    cases i <;> rintro rfl <;> simp only [Circle.coe_one, Circle.coe_neg, Complex.neg_im,
      Complex.one_im, neg_zero, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] at hw
  have hp : (Circle.exp (Real.pi / 2) : ℂ).im ≠ 0 := by
    simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.I_im, ne_eq, one_ne_zero, not_false_eq_true]
  have hq : (Circle.exp (-(Real.pi / 2)) : ℂ).im ≠ 0 := by
    simp only [Circle.exp_neg, Circle.coe_inv, Circle.coe_exp, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I, Complex.neg_im,
      Complex.I_im, ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true]
  refine ⟨by simp [mobiusCore, mobiusSign], by simp [mobiusCore, mobiusSign],
    ⟨mem hp false, mem hp true⟩, ⟨mem hq false, mem hq true⟩⟩

end Canon.Models.FlatMobius
