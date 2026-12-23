/-
The diagram of the open book of `S² × S¹` with annuli for pages.
-/
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness
import Canon.Models.FurtherNotions.AnnulusBook.Contact
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The diagram of the annulus book

The pages of the angles `0` and `π` of the annulus book of `S² × S¹` and the binding form the torus
over a great circle.  One arc, which goes from one end of the annulus to the other and turns once
about the circle on the way, cuts a page into a disc.  The arc and its push, closed in the opposite
page, are the wave and the meridian of the diagram of genus one with two crossings, and the
distinguished generator is the crossing at which the two bigons end.

## Main definitions

* `HeegaardFloer.AnnulusBook.based`: the based manifold, oriented so that the book is positive.
* `HeegaardFloer.AnnulusBook.diagram`: the diagram.

## Main results

* `HeegaardFloer.AnnulusBook.isArcBasis_strip`: the arc is a basis.
* `HeegaardFloer.AnnulusBook.isContactDiagram`: the diagram is that of the open book.
-/

open scoped Manifold ContDiff Real
open Set Metric

noncomputable section

namespace HeegaardFloer.AnnulusBook

open FloerTheory.SphereCircleVertex (torusDiagram)
open FloerAnalysis
open Manifold3.SphereCircle
open SphereCircleModel (Space)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The manifold of the contact structure, oriented so that the standard form is positive. -/
def based : BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := Space
    orientation := -SphereCircleModel.orientation
    basepoint := SphereCircleFinger.outerPoint }

/-- The diagram of genus one of `S² × S¹` with two crossings, for the doubly negated orientation. -/
def diagram : AnalyticDiagram (-(-SphereCircleModel.orientation)) :=
  { torusDiagram with
    isDiagram := by
      rw [Manifold.Orientation.neg_neg]
      exact torusDiagram.isDiagram }

/-- The strip about an arc of the page of angle `π`: the point at the height `2 s - 1`, over the
angle `2 s - 1 - u` of the circle. -/
def strip (q : ℝ × ℝ) : Space :=
  equator (Circle.exp (2 * q.1 - 1 - q.2)) (Circle.exp (Real.arcsin (2 * q.1 - 1)))

/-- The strip is continuous. -/
theorem continuous_strip : Continuous strip :=
  continuous_equator.comp ((Circle.exp.continuous.comp (by fun_prop)).prodMk
    (Circle.exp.continuous.comp (Real.continuous_arcsin.comp (by fun_prop))))

/-- On the torus the function is minus the first coordinate. -/
theorem pageFun_equator (a u : Circle) : pageFun (equator a u) = -(u : ℂ).re := by
  apply Complex.ext <;> simp [pageFun, coe_equator_fst]

/-- The coordinates of a point of an equator at an angle. -/
theorem coord_equator_exp (a : Circle) (t : ℝ) :
    ((equator a (Circle.exp t)).1 : EuclideanSpace ℝ (Fin 3)) 0 = Real.cos t ∧
      ((equator a (Circle.exp t)).1 : EuclideanSpace ℝ (Fin 3)) 1 = Real.sin t := by
  simp [coe_equator_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A point is on the page of angle `π` when it is on the torus and its first coordinate is
positive. -/
theorem mem_page_iff (p : Space) : p ∈ {q | angle q = -1} \ ⋃ i, range (binding i) ↔
    0 < (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ∧ (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  rw [mem_sdiff, mem_binding_iff]
  constructor
  · rintro ⟨h, h0⟩
    have hn : (‖pageFun p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have h1 : pageFun p = -(‖pageFun p‖ : ℂ) := by
      have h : pageFun p / (‖pageFun p‖ : ℂ) = -1 := h
      rw [div_eq_iff hn] at h
      linear_combination h
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp [pageFun] at hre him
    refine ⟨?_, him⟩
    rw [hre]
    exact norm_pos_iff.2 h0
  · rintro ⟨h, h2⟩
    have h1 : pageFun p = -((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) := by
      apply Complex.ext <;> simp [pageFun, h2]
    refine ⟨?_, ?_⟩
    · show pageFun p / (‖pageFun p‖ : ℂ) = -1
      rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg h.le, neg_div,
        div_self (Complex.ofReal_ne_zero.2 h.ne')]
    · rw [h1]
      exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h.ne')

/-- The strip is embedded. -/
theorem strip_injOn : InjOn strip (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨s', u'⟩ ⟨hs', hu'⟩ h
  have h1 : Real.arcsin (2 * s - 1) = Real.arcsin (2 * s' - 1) := by
    have h2 : Circle.exp (Real.arcsin (2 * s - 1)) = Circle.exp (Real.arcsin (2 * s' - 1)) :=
      (angle_equator _ _).symm.trans
        ((congrArg Manifold3.SphereCircle.angle h).trans (angle_equator _ _))
    refine SphereCircleFinger.eq_of_exp_eq h2 ?_
    rw [abs_lt]
    constructor <;> linarith [Real.arcsin_le_pi_div_two (2 * s - 1),
      Real.neg_pi_div_two_le_arcsin (2 * s - 1), Real.arcsin_le_pi_div_two (2 * s' - 1),
      Real.neg_pi_div_two_le_arcsin (2 * s' - 1), Real.pi_pos]
  have h2 := Real.injOn_arcsin ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ h1
  obtain rfl : s = s' := by linarith
  have h3 : 2 * s - 1 - u = 2 * s - 1 - u' :=
    SphereCircleFinger.eq_of_exp_eq (congrArg Prod.snd h) (by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, Real.pi_gt_three])
  exact Prod.ext rfl (by linarith)

/-- The inside of the strip is on the page. -/
theorem strip_mem_page {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    strip q ∈ {q | angle q = -1} \ ⋃ i, range (binding i) := by
  rw [mem_page_iff]
  have h : 0 < Real.cos (Real.arcsin (2 * q.1 - 1)) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith [hq.1, hq.2])
  simpa [strip, coe_equator_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h

/-- The ends of the strip run with the binding and against it. -/
theorem strip_end (u : ℝ) :
    strip (1, u) = binding 1 (u - 1) ∧ strip (0, -u) = binding 0 (u - 1) := by
  constructor
  · refine Prod.ext (Subtype.ext ?_) ?_
    · ext k
      fin_cases k <;> norm_num [strip, coe_equator_fst, binding, bindingFun, pole, sign,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · simp only [strip, equator_snd, binding, bindingFun, sign, if_neg one_ne_zero]
      congr 1
      ring
  · refine Prod.ext (Subtype.ext ?_) ?_
    · ext k
      fin_cases k <;> norm_num [strip, coe_equator_fst, binding, bindingFun, pole, sign,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · simp only [strip, equator_snd, binding, bindingFun, sign, if_pos]
      congr 1
      ring

/-- The ends of the strip run with the binding, the second one backwards. -/
theorem runsWith_strip : IsContactDiagram.RunsWith binding (fun u => strip (1, u)) ∧
    IsContactDiagram.RunsWith binding (fun u => strip (0, -u)) :=
  have h : StrictMonoOn (fun u : ℝ => u - 1) (Icc (-1) 1) := fun _ _ _ _ h => sub_lt_sub_right h 1
  ⟨⟨1, _, h, fun u _ => (strip_end u).1⟩, 0, _, h, fun u _ => (strip_end u).2⟩

/-- A half turn of the pages reflects the equator. -/
theorem turn_pi_equator (a u : Circle) : turn π (equator a u) = equator a (Circle.exp π * u⁻¹) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  ext k
  fin_cases k <;> simp [turn, turnFun, rotate, coe_equator_fst]

/-- Two half turns make none. -/
theorem turn_pi_turn_pi (p : Space) : turn π (turn π p) = p := by
  refine Prod.ext (Subtype.ext ((rotate_add _ _ _).trans ?_)) rfl
  ext k
  fin_cases k <;> simp [rotate, ← two_mul]

/-- The points over the half of the equator on the page, at angles that depend on the height. -/
def halfCurve (a : ℝ → Circle) : Set Space :=
  (fun h => equator (a h) (Circle.exp (Real.arcsin h))) '' Icc (-1) 1

/-- A curve over the whole equator consists of its part on the page and the reflected part. -/
theorem range_eq_halfCurve_union (a : ℝ → Circle) :
    range (fun u : Circle => equator (a (u : ℂ).im) u) =
      halfCurve a ∪ turn π ⁻¹' halfCurve a := by
  have him : ∀ u : Circle, (u : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun u =>
    abs_le.1 ((Complex.abs_im_le_norm u).trans (Circle.norm_coe u).le)
  have hsq : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have hpos : ∀ u : Circle, 0 ≤ (u : ℂ).re →
      Circle.exp (Real.arcsin (u : ℂ).im) = u := fun u hu => by
    apply Circle.ext
    rw [Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, ← Real.sqrt_sq hu]
      congr 1
      linarith [hsq u]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (him u).1 (him u).2]
  have hhalf : ∀ u : Circle, 0 ≤ (u : ℂ).re → equator (a (u : ℂ).im) u ∈ halfCurve a := fun u hu =>
    ⟨(u : ℂ).im, him u, by
      show equator (a (u : ℂ).im) (Circle.exp (Real.arcsin (u : ℂ).im)) = _
      rw [hpos u hu]⟩
  have hr : ∀ u : Circle, ((Circle.exp π * u⁻¹ : Circle) : ℂ) = -(starRingEnd ℂ) u := fun u => by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_inv_eq_conj, neg_one_mul]
  refine Subset.antisymm (range_subset_iff.2 fun u => ?_) ?_
  · rcases le_total 0 (u : ℂ).re with hu | hu
    · exact .inl (hhalf u hu)
    · refine .inr ?_
      have h := hhalf (Circle.exp π * u⁻¹) (by rw [hr]; simpa using hu)
      rw [hr] at h
      rw [mem_preimage, turn_pi_equator]
      simpa using h
  · rintro p (⟨h, hh, rfl⟩ | ⟨h, hh, hp⟩)
    · refine ⟨Circle.exp (Real.arcsin h), ?_⟩
      show equator (a _) _ = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hh.1 hh.2]
    · refine ⟨Circle.exp π * (Circle.exp (Real.arcsin h))⁻¹, ?_⟩
      have h1 : p = turn π (equator (a h) (Circle.exp (Real.arcsin h))) := by
        rw [← turn_pi_turn_pi p]
        exact congrArg _ hp.symm
      rw [h1, turn_pi_equator]
      show equator (a ((Circle.exp π * (Circle.exp (Real.arcsin h))⁻¹ : Circle) : ℂ).im) _ = _
      rw [hr]
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hh.1 hh.2]

/-- The half turn is its own inverse on sets. -/
theorem image_turn_pi (A : Set Space) : turn π '' A = turn π ⁻¹' A := by
  ext p
  exact ⟨fun ⟨q, hq, hp⟩ => by rw [mem_preimage, ← hp, turn_pi_turn_pi]; exact hq, fun h =>
    ⟨_, h, turn_pi_turn_pi p⟩⟩

/-- A reparametrisation of the half curve. -/
theorem halfCurve_eq_image (a : ℝ → Circle) : halfCurve a =
    (fun s => equator (a (2 * s - 1)) (Circle.exp (Real.arcsin (2 * s - 1)))) '' Icc (0 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(h + 1) / 2, ⟨by linarith [hh.1], by linarith [hh.2]⟩, ?_⟩
    show equator (a _) (Circle.exp (Real.arcsin _)) = _
    rw [show 2 * ((h + 1) / 2) - 1 = h by ring]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-- The arc is the half of the wave on the page. -/
theorem arc_strip : IsContactDiagram.arc strip = halfCurve Circle.exp := by
  rw [halfCurve_eq_image]
  exact image_congr fun s _ => by simp [strip]

/-- The push of the arc is the half of the meridian on the page. -/
theorem push_strip : IsContactDiagram.push strip = halfCurve fun _ => 1 := by
  rw [halfCurve_eq_image]
  exact image_congr fun s _ => by simp [strip]

/-- A point of the circle other than `-1` from the tangent of half its angle. -/
theorem exp_two_mul_arctan {w : Circle} (hw : 0 < 1 + (w : ℂ).re) :
    Circle.exp (2 * Real.arctan ((w : ℂ).im / (1 + (w : ℂ).re))) = w := by
  have h1 := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h1
  have hq : 1 + ((w : ℂ).im / (1 + (w : ℂ).re)) ^ 2 = 2 / (1 + (w : ℂ).re) := by
    field_simp
    linear_combination h1
  have hc : Real.cos (Real.arctan ((w : ℂ).im / (1 + (w : ℂ).re))) ^ 2 = (1 + (w : ℂ).re) / 2 := by
    rw [Real.cos_sq_arctan, hq, one_div_div]
  have hs := Real.tan_arctan ((w : ℂ).im / (1 + (w : ℂ).re))
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff (Real.cos_arctan_pos _).ne' hw.ne'] at hs
  apply Circle.ext
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, hc]
    ring
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]
    refine mul_right_cancel₀ hw.ne' ?_
    linear_combination 2 * Real.cos (Real.arctan ((w : ℂ).im / (1 + (w : ℂ).re))) * hs +
      2 * (w : ℂ).im * hc

/-- The page cut along the arc is an open disc. -/
theorem nonempty_cut_page_homeomorph :
    Nonempty (↥(({q | angle q = -1} \ ⋃ i, range (binding i)) \
      ⋃ _i : Fin 1, IsContactDiagram.arc strip) ≃ₜ Metric.ball (0 : ℂ) 1) := by
  set P := ({q | angle q = -1} \ ⋃ i, range (binding i)) \ ⋃ _i : Fin 1, IsContactDiagram.arc strip
  let W : Space → Circle := fun p => Circle.exp π * p.2 * (Circle.exp (height p))⁻¹
  let G : ℂ → Space := fun z => equator
    (Circle.exp (Real.sin (Real.arctan z.re) + π + 2 * Real.arctan z.im))
    (Circle.exp (Real.arctan z.re))
  let H : Space → ℂ := fun p => ⟨height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0,
    (W p : ℂ).im / (1 + (W p : ℂ).re)⟩
  have hpp : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hcoord : ∀ p : Space, 0 < (p.1 : EuclideanSpace ℝ (Fin 3)) 0 →
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 → ∀ u : Circle,
        (u : ℂ).im = height p → 0 < (u : ℂ).re → equator p.2 u = p := by
    intro p h0 h2 u hu hu0
    have h1 := sum_sq p
    have h3 := Circle.normSq_coe u
    rw [Complex.normSq_apply, hu] at h3
    have h4 : (u : ℂ).re = (p.1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      rw [h2] at h1
      nlinarith
    refine Prod.ext (Subtype.ext ?_) rfl
    ext k
    fin_cases k <;> simp [coe_equator_fst, h4, hu, h2]
  have hP : ∀ p, p ∈ P ↔ (0 < (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0) ∧ 0 < 1 + (W p : ℂ).re := by
    intro p
    rw [mem_sdiff, mem_page_iff, iUnion_const, arc_strip]
    refine and_congr_right fun ⟨h0, h2⟩ => ?_
    constructor
    · intro hp
      by_contra hW
      refine hp ?_
      have h1 := Circle.normSq_coe (W p)
      rw [Complex.normSq_apply] at h1
      have hre : (W p : ℂ).re = -1 := by nlinarith [mul_self_nonneg (W p : ℂ).im]
      have him : (W p : ℂ).im = 0 := by
        rw [hre] at h1
        exact mul_self_eq_zero.1 (by linarith)
      have hWp : W p = Circle.exp π := by
        apply Circle.ext
        rw [Circle.coe_exp, Complex.exp_pi_mul_I]
        exact Complex.ext (by simpa using hre) (by simpa using him)
      have h3 : p.2 = Circle.exp (height p) := by
        have h : Circle.exp π * p.2 * (Circle.exp (height p))⁻¹ = Circle.exp π := hWp
        rw [mul_inv_eq_iff_eq_mul] at h
        exact mul_left_cancel h
      have h4 := sum_sq p
      rw [h2] at h4
      have h5 : height p ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
        show (p.1 : EuclideanSpace ℝ (Fin 3)) 1 * _ ≤ 1; nlinarith))
      refine ⟨height p, h5, ?_⟩
      show equator (Circle.exp (height p)) _ = p
      rw [← h3]
      refine hcoord p h0 h2 _ ?_ ?_
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin h5.1 h5.2]
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
        exact Real.sqrt_pos.2 (by show 0 < 1 - (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2; nlinarith)
    · rintro hW ⟨h, hh, rfl⟩
      have h3 : height (equator (Circle.exp h) (Circle.exp (Real.arcsin h))) = h := by
        simp [height, coe_equator_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Real.sin_arcsin hh.1 hh.2]
      have h4 : W (equator (Circle.exp h) (Circle.exp (Real.arcsin h))) = Circle.exp π := by
        show Circle.exp π * Circle.exp h * (Circle.exp (height _))⁻¹ = _
        rw [h3, mul_inv_cancel_right]
      rw [h4, Circle.coe_exp, Complex.exp_pi_mul_I] at hW
      norm_num at hW
  have hG : ∀ z, ((G z).1 : EuclideanSpace ℝ (Fin 3)) 0 = Real.cos (Real.arctan z.re) ∧
      height (G z) = Real.sin (Real.arctan z.re) ∧ ((G z).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
        W (G z) = Circle.exp (2 * Real.arctan z.im) := by
    intro z
    have h1 : height (G z) = Real.sin (Real.arctan z.re) := (coord_equator_exp _ _).2
    refine ⟨(coord_equator_exp _ _).1, h1, by simp [G, coe_equator_fst], ?_⟩
    · show Circle.exp π * Circle.exp _ * (Circle.exp (height (G z)))⁻¹ = _
      rw [h1, Circle.exp_add, Circle.exp_add, mul_inv_eq_iff_eq_mul, mul_comm _ (Circle.exp π),
        ← mul_assoc, ← mul_assoc, hpp, one_mul, mul_comm]
  have hcos : ∀ t : ℝ, 0 < 1 + ((Circle.exp (2 * Real.arctan t) : Circle) : ℂ).re := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
    have := Real.cos_arctan_pos t
    nlinarith
  have hmem : ∀ z, G z ∈ P := fun z => (hP _).2 ⟨⟨(hG z).1 ▸ Real.cos_arctan_pos _, (hG z).2.2.1⟩,
    (hG z).2.2.2 ▸ hcos _⟩
  have hHG : ∀ z, H (G z) = z := by
    intro z
    obtain ⟨h1, h2, -, h3⟩ := hG z
    apply Complex.ext
    · show height (G z) / _ = _
      rw [h1, h2, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    · show (W (G z) : ℂ).im / (1 + (W (G z) : ℂ).re) = _
      have h4 := Real.cos_arctan_pos z.im
      rw [h3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.sin_two_mul, Real.cos_two_mul]
      conv_rhs => rw [← Real.tan_arctan z.im, Real.tan_eq_sin_div_cos]
      field_simp
      ring
  have hGH : ∀ p ∈ P, G (H p) = p := by
    intro p hp
    obtain ⟨⟨h0, h2⟩, hW⟩ := (hP p).1 hp
    have h1 := sum_sq p
    rw [h2] at h1
    have hq : 1 + (height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 =
        1 / (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 := by
      field_simp
      show _ + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1
      linarith
    have hc : Real.cos (Real.arctan (height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0)) =
        (p.1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      rw [Real.cos_arctan, hq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h0.le,
        one_div_one_div]
    have hs : Real.sin (Real.arctan (height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0)) =
        height p := by
      have := Real.tan_arctan (height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0)
      rw [Real.tan_eq_sin_div_cos, hc, div_left_inj' h0.ne'] at this
      exact this
    have h3 : (G (H p)).2 = p.2 := by
      show Circle.exp (Real.sin (Real.arctan (height p / _)) + π +
        2 * Real.arctan ((W p : ℂ).im / (1 + (W p : ℂ).re))) = _
      rw [Circle.exp_add, exp_two_mul_arctan hW, hs, Circle.exp_add]
      show Circle.exp (height p) * Circle.exp π *
        (Circle.exp π * p.2 * (Circle.exp (height p))⁻¹) = _
      rw [mul_assoc, ← mul_assoc (Circle.exp π), ← mul_assoc (Circle.exp π), hpp, one_mul,
        mul_comm p.2, ← mul_assoc, mul_inv_cancel, one_mul]
    have h4 : G (H p) = equator p.2 (Circle.exp (Real.arctan
        (height p / (p.1 : EuclideanSpace ℝ (Fin 3)) 0))) := Prod.ext rfl h3
    rw [h4]
    refine hcoord p h0 h2 _ ?_ ?_
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc]
      exact h0
  have hHc : ContinuousOn H P := by
    have hk : ∀ k : Fin 3, Continuous fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) k :=
      fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    have hWc : Continuous fun p => (W p : ℂ) := continuous_subtype_val.comp
      ((continuous_const.mul continuous_snd).mul (Circle.exp.continuous.comp (hk 1)).inv)
    have h1 : ContinuousOn (fun p => (H p).re) P := (hk 1).continuousOn.div (hk 0).continuousOn
      fun p hp => ((hP p).1 hp).1.1.ne'
    have h2 : ContinuousOn (fun p => (H p).im) P :=
      (Complex.continuous_im.comp hWc).continuousOn.div
        (continuous_const.add (Complex.continuous_re.comp hWc)).continuousOn
          fun p hp => ((hP p).1 hp).2.ne'
    exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk h2)).congr
      fun p _ => rfl
  have hGc : Continuous G := continuous_equator.comp
    ((Circle.exp.continuous.comp (by fun_prop)).prodMk (Circle.exp.continuous.comp
      (Real.continuous_arctan.comp Complex.continuous_re)))
  let e : ↥P ≃ₜ ℂ :=
    { toFun := fun x => H x
      invFun := fun z => ⟨G z, hmem z⟩
      left_inv := fun x => Subtype.ext (hGH x x.2)
      right_inv := hHG
      continuous_toFun := hHc.domRestrict
      continuous_invFun := hGc.subtype_mk _ }
  exact ⟨e.trans Homeomorph.unitBall⟩

/-- The strip is a basis of arcs of the page. -/
theorem isArcBasis_strip : IsContactDiagram.IsArcBasis binding
    ({q | angle q = -1} \ ⋃ i, range (binding i)) fun _ : Fin 1 => strip :=
  ⟨fun _ => ⟨continuous_strip.continuousOn, strip_injOn,
      image_subset_iff.2 fun _ hq => strip_mem_page hq.1, runsWith_strip.1, runsWith_strip.2⟩,
    fun i j h => absurd (Subsingleton.elim i j) h, nonempty_cut_page_homeomorph⟩

/-- A half of the book is the half of the product where the last coordinate has the same sign as
the imaginary part of the angle. -/
theorem mem_binding_or_iff (p : Space) (P : ℝ → Prop) (h0 : P 0)
    (hP : ∀ {r x : ℝ}, 0 < r → (P (x / r) ↔ P x)) :
    p ∈ (⋃ i, range (binding i)) ∨ P (angle p).im ↔ P ((p.1 : EuclideanSpace ℝ (Fin 3)) 2) := by
  have him : (angle p).im = (p.1 : EuclideanSpace ℝ (Fin 3)) 2 / ‖pageFun p‖ := by
    rw [angle, Complex.div_ofReal_im]
    rfl
  rw [mem_binding_iff, him]
  by_cases h : pageFun p = 0
  · have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
    rw [h2]
    simp [h, h0]
  · rw [or_iff_right h, hP (norm_pos_iff.2 h)]

/-- **The diagram with two crossings is that of the open book**, and its distinguished generator is
the crossing at which the two bigons end. -/
theorem isContactDiagram {x : diagram.Generator}
    (hx : x.1 = SineBigon.finishGenerator.1) :
    IsContactDiagram (-SphereCircleModel.orientation) form diagram x := by
  have hinc : SphereCircleFinger.inclusion
      (AngleTorus.mk SphereCircleFinger.half 1) = strip (1 / 2, 0) := by
    simp [SphereCircleFinger.inclusion, AngleTorus.mk,
      SphereCircleFinger.half_mul_half, strip]
  refine ⟨2, binding, angle, isSupportingOpenBook, ?_, ?_, turn, fun _ => strip,
    fun _ => AngleTorus.mk SphereCircleFinger.half 1, isPageTurn_turn,
    isArcBasis_strip, fun i => ?_, fun i => ?_, ⟨?_, ?_⟩, fun i => hinc, ?_⟩
  · ext p
    exact (mem_binding_or_iff p (fun r => 0 ≤ r) le_rfl fun h => ⟨fun hx => by
      simpa [div_mul_cancel₀ _ h.ne'] using mul_nonneg hx h.le, fun hx => div_nonneg hx h.le⟩).symm
  · ext p
    exact (mem_binding_or_iff p (fun r => r ≤ 0) le_rfl fun h => ⟨fun hx => by
      simpa [div_mul_cancel₀ _ h.ne'] using mul_nonpos_of_nonpos_of_nonneg hx h.le,
        fun hx => div_nonpos_of_nonpos_of_nonneg hx h.le⟩).symm
  · rw [arc_strip, ← range_eq_halfCurve_union]
    exact congrArg range (SphereCircleFinger.inclusion_comp_upperCurve i)
  · rw [push_strip, image_turn_pi, ← range_eq_halfCurve_union]
    exact congrArg range (SphereCircleFinger.inclusion_comp_lowerCurve i)
  · show SphereCircleFinger.inclusion SphereCircleFinger.torusBasepoint ∈ _
    rw [SphereCircleFinger.inclusion_torusBasepoint, mem_page_iff]
    simp [coe_equator_fst]
  · show SphereCircleFinger.inclusion SphereCircleFinger.torusBasepoint ∉ _
    rw [SphereCircleFinger.inclusion_torusBasepoint, mem_iUnion]
    rintro ⟨_, ⟨s, u⟩, ⟨hs, hu⟩, h⟩
    have h1 : Circle.exp (Real.arcsin (2 * s - 1)) = Circle.exp 0 :=
      ((angle_equator _ _).symm.trans ((congrArg Manifold3.SphereCircle.angle h).trans
        (angle_equator _ _))).trans Circle.exp_zero.symm
    have h2 := SphereCircleFinger.eq_of_exp_eq h1 (by
      rw [abs_lt]
      constructor <;> linarith [Real.arcsin_le_pi_div_two (2 * s - 1),
        Real.neg_pi_div_two_le_arcsin (2 * s - 1), Real.pi_pos])
    rw [Real.arcsin_eq_zero_iff] at h2
    have h3 := SphereCircleFinger.eq_of_exp_eq (congrArg Prod.snd h) (by
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2, Real.pi_gt_three])
    linarith [hu.1, Real.pi_gt_three]
  · rw [hx]
    rfl

end HeegaardFloer.AnnulusBook

end
