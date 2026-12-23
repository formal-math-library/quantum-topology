/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The meridian of the once-punctured torus

The circle at angle `π` cuts the torus without one point into a plane without two points, a pair
of pants.

* `Surface.nonempty_meridianCompl_homeomorph`: the complement is a plane without two points.
* `Surface.meridian_cuts_pants`: the circle is simple, its complement has type `(0, 0, 3)`, and
  the punctured torus has type `(1, 0, 1)`.
-/

noncomputable section

namespace Surface

open Topology PointPush Set Filter

/-- What is left of the punctured torus without the circle at angle `π`. -/
def meridianCompl : Set puncturedTorus := {w | w.1.2 ≠ Circle.exp Real.pi}

/-- It is a plane without two points. -/
theorem nonempty_meridianCompl_homeomorph : Nonempty (twicePuncturedPlane ≃ₜ meridianCompl) := by
  have hpi : ∀ t : ℝ, 2 * Real.arctan t ∈ Set.Ioo (-Real.pi) Real.pi := fun t =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩
  have harg : ∀ t : ℝ, Complex.arg (Circle.exp (2 * Real.arctan t) : ℂ) = 2 * Real.arctan t :=
    fun t => Circle.arg_exp (hpi t).1 (hpi t).2.le
  let dir : twicePuncturedPlane → Circle := fun u =>
    ⟨(u : ℂ) / (‖(u : ℂ)‖ : ℝ), mem_sphere_zero_iff_norm.2 (by
      simp [(mem_twicePuncturedPlane.1 u.2).1])⟩
  let f : twicePuncturedPlane → Circle × Circle := fun u =>
    (dir u, Circle.exp (2 * Real.arctan (Real.log ‖(u : ℂ)‖)))
  have hf1 : ∀ u, f u ≠ 1 := fun u h => by
    obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 u.2
    have hl := congrArg (fun w : Circle × Circle => Complex.arg (w.2 : ℂ)) h
    simp only [f, harg, Prod.snd_one, Circle.coe_one, Complex.arg_one] at hl
    have hn : ‖(u : ℂ)‖ = 1 := by
      rw [← Real.exp_log (norm_pos_iff.2 h0)]
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Real.arctan_eq_zero_iff] at hl
      rw [hl, Real.exp_zero]
    refine h1 ?_
    have hd := congrArg (fun w : Circle × Circle => (w.1 : ℂ)) h
    simpa [f, dir, hn] using hd
  have hf2 : ∀ u, (f u).2 ≠ Circle.exp Real.pi := fun u h => by
    have hl := congrArg (fun w : Circle => Complex.arg (w : ℂ)) h
    simp only [f, harg] at hl
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at hl
    exact (hpi _).2.ne hl
  have hw : ∀ w : meridianCompl, Complex.arg (w.1.1.2 : ℂ) < Real.pi := fun w =>
    (Complex.arg_le_pi _).lt_of_ne fun h => w.2 (by rw [← h, Circle.exp_arg])
  have hhalf : ∀ w : meridianCompl, Complex.arg (w.1.1.2 : ℂ) / 2 ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun w =>
    ⟨by linarith [Complex.neg_pi_lt_arg (w.1.1.2 : ℂ)], by linarith [hw w]⟩
  let g : meridianCompl → ℂ := fun w =>
    (w.1.1.1 : ℂ) * (Real.exp (Real.tan (Complex.arg (w.1.1.2 : ℂ) / 2)) : ℝ)
  have hgn : ∀ w, ‖g w‖ = Real.exp (Real.tan (Complex.arg (w.1.1.2 : ℂ) / 2)) := fun w => by
    simp [g, -Complex.ofReal_exp, abs_of_pos (Real.exp_pos _), Circle.norm_coe]
  have hg : ∀ w, g w ∈ twicePuncturedPlane := fun w =>
    mem_twicePuncturedPlane.2 ⟨fun h => Real.exp_ne_zero (Real.tan (Complex.arg (w.1.1.2 : ℂ) / 2))
      (by rw [← hgn, h, norm_zero]),
      fun h => by
        have h0 : Real.tan (Complex.arg (w.1.1.2 : ℂ) / 2) = 0 :=
          (Real.exp_eq_one_iff _).1 (by rw [← hgn, h, norm_one])
        have ha : Complex.arg (w.1.1.2 : ℂ) / 2 = 0 :=
          Real.injOn_tan (hhalf w) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by rw [h0, Real.tan_zero])
        have h2 : w.1.1.2 = 1 := by
          rw [← Circle.exp_arg w.1.1.2, show Complex.arg (w.1.1.2 : ℂ) = 0 by linarith,
            Circle.exp_zero]
        have h1 : (w.1.1.1 : ℂ) = 1 := by
          have h' : (w.1.1.1 : ℂ) *
              (Real.exp (Real.tan (Complex.arg (w.1.1.2 : ℂ) / 2)) : ℝ) = 1 := h
          simpa only [h0, Real.exp_zero, Complex.ofReal_one, mul_one] using h'
        exact w.1.2 (Prod.ext (Circle.ext h1) h2)⟩
  refine ⟨⟨⟨fun u => ⟨⟨f u, hf1 u⟩, hf2 u⟩, fun w => ⟨g w, hg w⟩, fun u => ?_, fun w => ?_⟩,
    ?_, ?_⟩⟩
  · refine Subtype.ext ?_
    have h0 := (mem_twicePuncturedPlane.1 u.2).1
    have hne : ((‖(u : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp [h0]
    simp only [g, f, harg, dir]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan, Real.exp_log (norm_pos_iff.2 h0),
      div_mul_cancel₀ _ hne]
  · refine Subtype.ext (Subtype.ext (Prod.ext (Circle.ext ?_) ?_))
    · show g w / (‖g w‖ : ℝ) = _
      rw [hgn]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast (Real.exp_pos _).ne')
    · show Circle.exp (2 * Real.arctan (Real.log ‖g w‖)) = _
      rw [hgn, Real.log_exp, Real.arctan_tan (hhalf w).1 (hhalf w).2,
        mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
  · have hne : ∀ u : twicePuncturedPlane, (‖(u : ℂ)‖ : ℝ) ≠ 0 := fun u =>
      norm_ne_zero_iff.2 (mem_twicePuncturedPlane.1 u.2).1
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact Continuous.subtype_mk (continuous_subtype_val.div
        (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun u =>
          Complex.ofReal_ne_zero.2 (hne u)) _
    · exact Circle.exp.continuous.comp ((Real.continuous_arctan.comp
        (continuous_subtype_val.norm.log hne)).const_mul 2)
  · refine Continuous.subtype_mk ?_ _
    have hv1 : Continuous fun w : meridianCompl => (w.1.1.1 : ℂ) := by fun_prop
    have hv2 : Continuous fun w : meridianCompl => (w.1.1.2 : ℂ) := by fun_prop
    refine hv1.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_iff_continuousAt.2 fun w => ?_)))
    refine (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo (hhalf w)).ne').comp
      (f := fun v : meridianCompl => Complex.arg (v.1.1.2 : ℂ) / 2) ?_
    refine ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
      ⟨(hw w).ne, Circle.coe_ne_zero _⟩)).comp
      (f := fun v : meridianCompl => (v.1.1.2 : ℂ)) hv2.continuousAt).div_const 2

/-- The circle at angle `π` is a pants decomposition of the once-punctured torus. -/
theorem meridian_cuts_pants (c : C(Circle, puncturedTorus))
    (hc : ∀ z, (c z).1 = (z, Circle.exp Real.pi)) :
    IsEmbedding c ∧
      (∀ y ∈ (⋃ _ : Unit, Set.range c)ᶜ,
        IsOfType (connectedComponentIn (⋃ _ : Unit, Set.range c)ᶜ y) 0 0 3) ∧
      IsOfType puncturedTorus 1 0 1 := by
  obtain ⟨e⟩ := nonempty_meridianCompl_homeomorph
  have hset : (⋃ _ : Unit, Set.range c)ᶜ = meridianCompl := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, exists_const, meridianCompl,
      Set.mem_ofPred_eq]
    exact not_congr ⟨fun ⟨z, hz⟩ => hz ▸ congrArg Prod.snd (hc z),
      fun h => ⟨w.1.1, Subtype.ext ((hc _).trans (Prod.ext rfl h.symm))⟩⟩
  refine ⟨(c.continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding, fun y hy => ?_, ?_⟩
  · have e := congrArg (fun w : puncturedTorus => w.1.1) h
    simpa only [hc] using e
  · rw [hset] at hy ⊢
    have hp : IsPreconnected meridianCompl := isPreconnected_iff_preconnectedSpace.2
      (e.surjective.denseRange.preconnectedSpace e.continuous)
    rw [Set.Subset.antisymm (connectedComponentIn_subset _ _) (hp.subset_connectedComponentIn hy
      subset_rfl)]
    exact (TwicePuncturedPlane.isPuncturedSurface_toSphere.isOfType).of_homeomorph e
  · have hr : (Set.range (Subtype.val : puncturedTorus → Circle × Circle))ᶜ = {1} := by
      ext z
      simp [puncturedTorus]
    have h : IsPuncturedSurface (Subtype.val : puncturedTorus → Circle × Circle) 1 1 :=
      ⟨isOfType_of_homeomorph_standard torusHomeomorphStandard,
        puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
        by rw [hr]; exact Set.finite_singleton _, by rw [hr, Set.ncard_singleton]⟩
    exact h.isOfType

end Surface

end
