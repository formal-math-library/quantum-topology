/-
The contact diagram of the product of the two-sphere and the circle with annular pages.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.StatementNotions.ContactElement.AnnulusBook
import Canon.Models.FloerAnalysis.SphereCircleFinger

/-!
# The contact diagram with annular pages

Two opposite annular pages of the open book of `S² × S¹` form the Heegaard torus, and one arc cuts a
page into a disc.  In the height `h` and the angle `t` of the circle the arc is half of the circle
`t = h`, and its push is half of the circle `t = 0`.  So the contact diagram is the diagram of genus
one whose two circles meet twice, and the distinguished generator is the crossing on the page.

## Main results

* `StatementNotions.AnnulusBook.nonempty_homeomorph`: a page cut along the arc is a disc.
* `StatementNotions.AnnulusBook.isContactDiagram`: **the diagram with two crossings is a contact
  diagram** with the crossing on the page as distinguished generator.
-/

open scoped Manifold ContDiff Real
open Set Metric Manifold3.SphereCircle HeegaardFloer HeegaardFloer.SphereCircleModel
open FloerAnalysis FloerAnalysis.SphereCircleFinger

noncomputable section

namespace StatementNotions.AnnulusBook

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The strip about the arc: at `(s, u)` it is the point of height `2 s - 1` of the right half of
the equator, over the angle `2 s - 1 - u`. -/
def strip (q : ℝ × ℝ) : Space :=
  equator (Circle.exp (2 * q.1 - 1 - q.2)) (Circle.exp (Real.arcsin (2 * q.1 - 1)))

/-- The height on the strip. -/
theorem height_strip {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    height (strip (s, u)) = 2 * s - 1 := by
  rw [strip, height_equator, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_arcsin (by linarith [hs.1]) (by linarith [hs.2])]

/-- The first coordinate on the strip. -/
theorem strip_zero (q : ℝ × ℝ) : ((strip q).1 : E3) 0 = √(1 - (2 * q.1 - 1) ^ 2) := by
  rw [strip, coe_equator_fst]
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]

/-- A point of the right half of the Heegaard torus has the arcsine of its height as angle. -/
theorem equator_arcsin {p : Space} (hp : p ∈ lower ∩ upper) (h0 : 0 ≤ (p.1 : E3) 0) :
    equator p.2 (Circle.exp (Real.arcsin (height p))) = p := by
  have h1 := abs_le.1 (abs_height_le p)
  have h2 : (p.1 : E3) 2 = 0 := le_antisymm hp.1 hp.2
  have hsq := Manifold3.sphere_fin_three_sq p.1
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_equator_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.sin_arcsin h1.1 h1.2, Real.cos_arcsin,
    show 1 - height p ^ 2 = (p.1 : E3) 0 ^ 2 by rw [h2] at hsq; simp only [height]; linarith,
    Real.sqrt_sq h0]
  ext i
  fin_cases i
  exacts [rfl, rfl, h2.symm]

/-- A line of the strip is the part of the right half of the torus where the angle is a function of
the height. -/
theorem image_strip (c : ℝ → ℝ) : (fun s => strip (s, c s)) '' Icc 0 1 =
    {p | p ∈ lower ∩ upper ∧ 0 ≤ (p.1 : E3) 0 ∧
      p.2 = Circle.exp (height p - c ((height p + 1) / 2))} := by
  refine Subset.antisymm ?_ fun p ⟨hp, h0, h1⟩ => ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨equator_mem _ _, strip_zero (s, c s) ▸ Real.sqrt_nonneg _, ?_⟩
    rw [height_strip hs, sub_add_cancel, mul_div_cancel_left₀ s two_ne_zero]
    rfl
  · have h := abs_le.1 (abs_height_le p)
    refine ⟨(height p + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [strip]
    rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, ← h1, equator_arcsin hp h0]

/-- The page over `-1`. -/
theorem page_eq : {q | angle q = -1} \ ⋃ i, range (binding i) =
    {p : Space | 0 < (p.1 : E3) 0 ∧ (p.1 : E3) 2 = 0} := by
  ext p
  rw [mem_sdiff, mem_binding_iff, mem_ofPred_eq, angle_eq_neg_one_iff]
  exact and_iff_left_of_imp fun h h' => h.1.ne' h'.1

/-- The strip is embedded, its interior is in the page, and its ends run with the binding. -/
theorem strip_properties : ContinuousOn strip (Icc 0 1 ×ˢ Icc (-1) 1) ∧
    InjOn strip (Icc 0 1 ×ˢ Icc (-1) 1) ∧
    strip '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ {q | angle q = -1} \ ⋃ i, range (binding i) ∧
    IsContactDiagram.RunsWith binding (fun u => strip (1, u)) ∧
    IsContactDiagram.RunsWith binding (fun u => strip (0, -u)) := by
  refine ⟨?_, ?_, ?_, ⟨0, fun u => u - 1, fun _ _ _ _ h => sub_lt_sub_right h 1, fun u _ => ?_⟩,
    ⟨1, fun u => u - 1, fun _ _ _ _ h => sub_lt_sub_right h 1, fun u _ => ?_⟩⟩
  · exact (continuous_equator.comp ((Circle.exp.continuous.comp (by fun_prop)).prodMk
      (Circle.exp.continuous.comp (Real.continuous_arcsin.comp (by fun_prop))))).continuousOn
  · rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨s', u'⟩ ⟨hs', hu'⟩ h
    obtain rfl : s = s' := by
      have := congrArg height h
      rw [height_strip hs, height_strip hs'] at this
      linarith
    have h2 := eq_of_exp_eq (congrArg Prod.snd h) (by
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, Real.pi_gt_three])
    exact Prod.ext rfl (by linarith)
  · rw [page_eq]
    rintro _ ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨?_, (equator_mem _ _).1.antisymm (equator_mem _ _).2⟩
    rw [strip_zero]
    exact Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
  · obtain ⟨h1, h2⟩ := binding_apply 0 (u - 1)
    refine Prod.ext (Subtype.ext ?_) ((congrArg Circle.exp ?_).trans h2.symm)
    · rw [h1]
      refine (coe_equator_fst _ _).trans ?_
      ext i
      fin_cases i <;> norm_num [poleSign]
    · norm_num [poleSign]
  · obtain ⟨h1, h2⟩ := binding_apply 1 (u - 1)
    refine Prod.ext (Subtype.ext ?_) ((congrArg Circle.exp ?_).trans h2.symm)
    · rw [h1]
      refine (coe_equator_fst _ _).trans ?_
      ext i
      fin_cases i <;> norm_num [poleSign]
    · norm_num [poleSign]
      ring

/-- The slope of the line from `1` to a point of the circle. -/
theorem slope_exp {r : ℝ} (hr : Real.cos r ≠ 0) :
    (Circle.exp (π + 2 * r) : ℂ).im / ((Circle.exp (π + 2 * r) : ℂ).re - 1) = Real.tan r := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm,
    Real.sin_add_pi, Real.cos_add_pi, Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- The page cut along the arc is a disc. -/
theorem nonempty_homeomorph : Nonempty (↥{p : Space | (0 < (p.1 : E3) 0 ∧ (p.1 : E3) 2 = 0) ∧
    p.2 ≠ Circle.exp (height p)} ≃ₜ ball (0 : ℂ) 1) := by
  let w : Space → Circle := fun p => p.2 / Circle.exp (height p)
  have hw : Continuous w := continuous_snd.div' (Circle.exp.continuous.comp continuous_height)
  have h0 : Continuous fun p : Space => (p.1 : E3) 0 := by fun_prop
  let g : ℂ → Space := fun c => equator
    (Circle.exp (Real.sin (Real.arctan c.re)) * Circle.exp (π + 2 * Real.arctan c.im))
    (Circle.exp (Real.arctan c.re))
  have hg : ∀ c, height (g c) = Real.sin (Real.arctan c.re) ∧
      ((g c).1 : E3) 0 = Real.cos (Real.arctan c.re) ∧
      w (g c) = Circle.exp (π + 2 * Real.arctan c.im) := fun c => by
    have h1 : height (g c) = Real.sin (Real.arctan c.re) := by
      rw [height_equator, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine ⟨h1, ?_, ?_⟩
    · show (Circle.exp _ : ℂ).re = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · simp only [w, h1]
      rw [equator_snd, mul_div_cancel_left]
  have hne : ∀ p : Space, p.2 ≠ Circle.exp (height p) → w p ≠ 1 := fun p hp h => hp (div_eq_one.1 h)
  have hre : ∀ v : Circle, v ≠ 1 → (v : ℂ).re - 1 ≠ 0 := fun v hv h => hv (Circle.ext (by
    have h1 := Circle.normSq_coe v
    rw [Complex.normSq_apply, sub_eq_zero.1 h] at h1
    exact Complex.ext (sub_eq_zero.1 h) (by simpa using h1)))
  refine ⟨Homeomorph.trans (Y := ℂ)
    { toFun := fun p => ⟨height p.1 / (p.1.1 : E3) 0, (w p.1 : ℂ).im / ((w p.1 : ℂ).re - 1)⟩
      invFun := fun c => ⟨g c, ⟨?_, ?_⟩, ?_⟩
      left_inv := fun p => Subtype.ext ?_
      right_inv := fun c => Complex.ext ?_ ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ } Homeomorph.unitBall⟩
  · exact (hg c).2.1 ▸ Real.cos_arctan_pos _
  · exact (equator_mem _ _).1.antisymm (equator_mem _ _).2
  · refine fun h => absurd ((hg c).2.2.symm.trans (div_eq_one.2 h)) fun h => ?_
    have h' := eq_of_exp_eq (h.trans Circle.exp_zero.symm) (by
      rw [sub_zero, abs_lt]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan c.im, Real.arctan_lt_pi_div_two c.im])
    linarith [Real.neg_pi_div_two_lt_arctan c.im]
  · have hS : p.1 ∈ lower ∩ upper := ⟨p.2.1.2.le, p.2.1.2.ge⟩
    have hsq := Manifold3.sphere_fin_three_sq p.1.1
    have hx := p.2.1.1
    obtain ⟨r, hr, hwr⟩ : ∃ r ∈ Ioo (-(π / 2)) (π / 2), w p.1 = Circle.exp (π + 2 * r) := by
      have h1 := exp_turn (w p.1)
      refine ⟨Complex.arg (-(w p.1 : ℂ)) / 2, ⟨by linarith [Complex.neg_pi_lt_arg (-(w p.1 : ℂ))],
        ?_⟩, by rw [mul_div_cancel₀ _ two_ne_zero, h1]⟩
      refine lt_of_le_of_ne (by linarith [Complex.arg_le_pi (-(w p.1 : ℂ))]) fun h =>
        hne _ p.2.2 ?_
      rw [← h1, SphereCircleFinger.turn, ← mul_div_cancel₀ (Complex.arg _) (two_ne_zero' ℝ), h,
        show π + 2 * (π / 2) = 2 * π by ring, Circle.exp_two_pi]
    rw [p.2.1.2] at hsq
    have hh : height p.1 ^ 2 < 1 := by simp only [height]; nlinarith
    have hh' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hh)
    have ha : Real.arctan (height p.1 / (p.1.1 : E3) 0) = Real.arcsin (height p.1) := by
      rw [Real.arcsin_eq_arctan hh', show 1 - height p.1 ^ 2 = (p.1.1 : E3) 0 ^ 2 by
        simp only [height]; linarith, Real.sqrt_sq hx.le]
    show g ⟨height p.1 / (p.1.1 : E3) 0, (w p.1 : ℂ).im / ((w p.1 : ℂ).re - 1)⟩ = p.1
    simp only [g]
    rw [ha, hwr, slope_exp (Real.cos_pos_of_mem_Ioo hr).ne', Real.arctan_tan hr.1 hr.2, ← hwr,
      Real.sin_arcsin hh'.1.le hh'.2.le, mul_div_cancel, equator_arcsin hS hx.le]
  · show height (g c) / ((g c).1 : E3) 0 = c.re
    rw [(hg c).1, (hg c).2.1, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  · show (w (g c) : ℂ).im / ((w (g c) : ℂ).re - 1) = c.im
    rw [(hg c).2.2, slope_exp (Real.cos_arctan_pos _).ne', Real.tan_arctan]
  · refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ↥{p : Space |
      (0 < (p.1 : E3) 0 ∧ (p.1 : E3) 2 = 0) ∧ p.2 ≠ Circle.exp (height p)} =>
      (height p.1 / (p.1.1 : E3) 0, (w p.1 : ℂ).im / ((w p.1 : ℂ).re - 1))) ?_
    have hwc := Circle.isEmbedding_coe.continuous.comp hw
    exact ((continuous_height.comp continuous_subtype_val).div
      (h0.comp continuous_subtype_val) fun p => p.2.1.1.ne').prodMk
      (((Complex.continuous_im.comp hwc).comp continuous_subtype_val).div
        (((Complex.continuous_re.comp hwc).comp continuous_subtype_val).sub continuous_const)
          fun p => hre _ (hne p p.2.2))
  · exact (continuous_equator.comp (f := fun c : ℂ =>
      (Circle.exp (Real.sin (Real.arctan c.re)) * Circle.exp (π + 2 * Real.arctan c.im),
        Circle.exp (Real.arctan c.re))) (by fun_prop)).subtype_mk _

/-- The half turn and its inverse on the Heegaard torus. -/
theorem turn_pi (p : Space) : ((turn π p).1 : E3) = !₂[-(p.1 : E3) 0, height p, -(p.1 : E3) 2] ∧
    (((turn π).symm p).1 : E3) = !₂[-(p.1 : E3) 0, height p, -(p.1 : E3) 2] := by
  constructor
  · show rotate π p.1 = _
    simp [rotate]
  · show rotate (-π) p.1 = _
    simp [rotate]

/-- A line of the strip and its image under a half turn make the part of the Heegaard torus where
the angle is a function of the height. -/
theorem image_strip_union {f : Space → Space} (hf : ∀ p, (f p).2 = p.2 ∧
      ((f p).1 : E3) = !₂[-(p.1 : E3) 0, height p, -(p.1 : E3) 2]) (c : ℝ → ℝ) :
    (fun s => strip (s, c s)) '' Icc 0 1 ∪ f ⁻¹' ((fun s => strip (s, c s)) '' Icc 0 1) =
      {p | p ∈ lower ∩ upper ∧ p.2 = Circle.exp (height p - c ((height p + 1) / 2))} := by
  rw [image_strip]
  ext p
  obtain ⟨h2, h1⟩ := hf p
  have h0 : ((f p).1 : E3) 0 = -(p.1 : E3) 0 := by rw [h1]; rfl
  have hh : height (f p) = height p := by simp only [height, h1]; rfl
  have ht : ((f p).1 : E3) 2 = -(p.1 : E3) 2 := by rw [h1]; rfl
  have hS : f p ∈ lower ∩ upper ↔ p ∈ lower ∩ upper := by
    simp only [lower, upper, mem_inter_iff, mem_ofPred_eq, ht, neg_nonpos, neg_nonneg]
    exact and_comm
  simp only [mem_union, mem_preimage, mem_ofPred_eq, hS, h0, hh, h2, neg_nonneg]
  constructor
  · rintro (h | h) <;> exact ⟨h.1, h.2.2⟩
  · exact fun h => (le_total 0 ((p.1 : E3) 0)).imp (fun h' => ⟨h.1, h', h.2⟩)
      fun h' => ⟨h.1, h', h.2⟩

/-- **The diagram with two crossings is a contact diagram**: a diagram on the Heegaard torus with
the circles `t = 0` and `t = h`, the basepoint at `t = π` and the crossing on the page as generator
comes from the open book with annular pages. -/
theorem isContactDiagram {D : AnalyticDiagram (-(-orientation))} {x : D.Generator}
    (hg : D.genus = 1) (hU : D.upperBody = upper) (hL : D.lowerBody = lower)
    (hu : ∀ i, D.inclusion '' range (D.upper i) = Manifold3.circleSet upperCircle)
    (hl : ∀ i, D.inclusion '' range (D.lower i) = Manifold3.circleSet lowerCircle)
    (hz : D.inclusion D.basepoint = outerPoint) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : ∀ i, D.inclusion (p i) = equator 1 1) (hx : SymmetricProductSpace.mk p = x.1) :
    IsContactDiagram (-orientation) form D x := by
  have : Subsingleton (Fin (D.genus + 1 - 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  have i₀ : Fin (D.genus + 1 - 1) := ⟨0, by omega⟩
  have hb : ∀ q : Space, (q ∈ ⋃ i, range (binding i)) → (q.1 : E3) 2 = 0 := fun q h =>
    ((mem_binding_iff q).1 h).2
  obtain ⟨h1, h2, h3, h4, h5⟩ := strip_properties
  refine ⟨2, binding, angle, isSupportingOpenBook, ?_, ?_, turn, fun _ => strip, p,
    ⟨continuous_turn, turn_zero, fun t q hq => turn_of_mem_binding t hq,
      fun t q _ => angle_turn t q⟩, ⟨fun _ => ⟨h1, h2, h3, h4, h5⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩, fun i => ?_, fun i => ?_, ?_,
    fun i => ?_, hx⟩
  · rw [hU]
    exact Set.ext fun q => ⟨fun h => .inr ((angle_im q).1.2 h),
      fun h => h.elim (fun h => (hb q h).ge) (angle_im q).1.1⟩
  · rw [hL]
    exact Set.ext fun q => ⟨fun h => .inr ((angle_im q).2.2 h),
      fun h => h.elim (fun h => (hb q h).le) (angle_im q).2.1⟩
  · refine nonempty_homeomorph.map (Homeomorph.trans (.setCongr ?_))
    have : Nonempty (Fin (D.genus + 1 - 1)) := ⟨i₀⟩
    rw [iUnion_const, page_eq, IsContactDiagram.arc, image_strip]
    ext q
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun e => h' ⟨⟨h.2.le, h.2.ge⟩, h.1.le, by rw [e, sub_zero]⟩⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, fun e => h' (by rw [e.2.2, sub_zero])⟩
  · rw [range_comp, hu]
    refine Eq.trans (Set.ext fun q => ?_)
      (image_strip_union (f := turn π) (fun q => ⟨rfl, (turn_pi q).1⟩) fun _ => 0).symm
    rw [mem_ofPred_eq, sub_zero]
    exact ⟨fun h => ⟨mem_torus_of_mem_circles (.inr h),
      (mem_upperCircle (mem_torus_of_mem_circles (.inr h))).1 h⟩,
      fun h => (mem_upperCircle h.1).2 h.2⟩
  · rw [range_comp, hl, (turn π).image_eq_preimage_symm]
    refine Eq.trans (Set.ext fun q => ?_)
      (image_strip_union (f := (turn π).symm) (fun q => ⟨rfl, (turn_pi q).2⟩)
        fun s => 2 * s - 1).symm
    rw [mem_ofPred_eq, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, sub_self,
      Circle.exp_zero]
    exact ⟨fun h => ⟨mem_torus_of_mem_circles (.inl h),
      (mem_lowerCircle (mem_torus_of_mem_circles (.inl h))).1 h⟩,
      fun h => (mem_lowerCircle h.1).2 h.2⟩
  · rw [hz, page_eq]
    refine ⟨⟨by simp [coe_equator_fst], by simp [coe_equator_fst]⟩, ?_⟩
    rw [mem_iUnion]
    rintro ⟨_, ⟨s, u⟩, ⟨hs, hu⟩, h : strip (s, u) = outerPoint⟩
    have h0 := height_strip hs u
    rw [h, height_equator, Circle.coe_one, Complex.one_im] at h0
    have h' := eq_of_exp_eq (congrArg Prod.snd h) (by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hu.1, hu.2, Real.pi_gt_three])
    linarith [hs.1, hs.2, hu.1, hu.2, Real.pi_gt_three]
  · simp only [hp, strip]
    norm_num

end StatementNotions.AnnulusBook
