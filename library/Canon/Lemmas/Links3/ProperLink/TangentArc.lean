/-
An arc in a strip that touches the boundary at its end points.
-/
import Canon.Lemmas.Clasper.StrandFan

/-!
# An arc tangent to the boundary  The arc `t ↦ (t, 3t² - 2t³)` in the strip `ℝ × [0, 1]` is smooth, has
nowhere vanishing velocity and meets the boundary exactly in its end points, but is tangent to the
boundary there.

* `Published3.ProperLink.tangentArc`: the arc, as a curve system.
* `Published3.ProperLink.mfderiv_comp_tangentArc`: smooth functions vanishing on the boundary have
  derivative zero along the arc at the starting point.
-/

open scoped Manifold ContDiff
open Clasper

namespace Published3.ProperLink

/-- The map `t ↦ 3t² - 2t³` of the interval to itself. -/
def cubicStep (t : unitInterval) : unitInterval :=
  ⟨3 * (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 3, by
    have h := t.2
    constructor <;> nlinarith [mul_nonneg h.1 h.1, sq_nonneg ((t : ℝ) - 1), h.1, h.2,
      mul_nonneg (mul_nonneg h.1 h.1) (sub_nonneg.2 h.2)]⟩

/-- The arc `t ↦ (t, 3t² - 2t³)` in the strip `ℝ × [0, 1]`, as a curve system with one arc. -/
def tangentArc : CurveParam 1 0 → ℝ × unitInterval :=
  Sum.elim (fun p => ((p.2 : ℝ), cubicStep p.2)) fun p => p.1.elim0

/-- The arc respects the identification of parameters, which is trivial for arcs. -/
theorem tangentArc_eq_of_sameParam (x y : CurveParam 1 0) (h : SameParam x y) :
    tangentArc x = tangentArc y := by
  rcases x with p | p <;> rcases y with q | q
  · rw [sameParam_inl_inl.1 h]
  · exact q.1.elim0
  · exact p.1.elim0
  · exact p.1.elim0

/-- The map `t ↦ 3t² - 2t³` of the interval to itself is smooth. -/
theorem contMDiff_cubicStep : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ cubicStep := by
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · have h : ContDiff ℝ ∞ fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3 := by fun_prop
    exact h.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The arc is smooth. -/
theorem contMDiff_tangentArc (i : Fin 1) :
    ContMDiff (𝓡∂ 1) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      fun t : Set.Icc (0 : ℝ) 1 => tangentArc (Sum.inl (i, t)) :=
  contMDiff_subtypeVal_Icc.prodMk contMDiff_cubicStep

/-- The velocity of the arc vanishes nowhere. -/
theorem velocity_tangentArc_ne_zero (x : CurveParam 1 0) :
    velocity (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) tangentArc x ≠ 0 := by
  rcases x with ⟨i, t⟩ | p
  · have hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => (s : ℝ)) t :=
      contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
    have h := mfderiv_prodMk hf (contMDiff_cubicStep.mdifferentiableAt (x := t) (by simp))
    intro h0
    change mfderiv (𝓡∂ 1) (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
      (fun s : unitInterval => ((s : ℝ), cubicStep s)) t 1 = 0 at h0
    rw [h] at h0
    exact one_ne_zero (α := ℝ) ((mfderiv_subtypeVal_Icc_one t).symm.trans (congrArg Prod.fst h0))
  · exact p.1.elim0

/-- The arc meets the boundary of the strip exactly in its end points. -/
theorem tangentArc_mem_boundary_iff (i : Fin 1) (t : Set.Icc (0 : ℝ) 1) :
    tangentArc (Sum.inl (i, t)) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × unitInterval) ↔
      (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have h0 := t.2.1
  have h1 := t.2.2
  have key : tangentArc (Sum.inl (i, t)) ∈
        (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × unitInterval) ↔
      3 * (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 3 = 0 ∨ 3 * (t : ℝ) ^ 2 - 2 * (t : ℝ) ^ 3 = 1 := by
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨fun h => h.2.imp (congrArg Subtype.val) (congrArg Subtype.val),
      fun h => ⟨trivial, h.imp Subtype.ext Subtype.ext⟩⟩
  rw [key]
  constructor
  · rintro (h | h)
    · have h2 : (t : ℝ) ^ 2 * (3 - 2 * t) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h3)
      · linarith
    · have h2 : ((t : ℝ) - 1) ^ 2 * (2 * t + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inr (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
      · linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- A smooth function that vanishes on the boundary of the strip has derivative zero along the arc
at its starting point: the arc is tangent to the boundary there. -/
theorem mfderiv_comp_tangentArc {f : ℝ × unitInterval → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : ∀ x ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × unitInterval), f x = 0) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (tangentArc (Sum.inl (0, s)))) (0 : unitInterval) = 0 := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => (s : ℝ)) 0 :=
    contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
  have hstep : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) cubicStep 0 :=
    contMDiff_cubicStep.mdifferentiableAt (by simp)
  have hconst : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (fun _ : unitInterval => cubicStep 0)
      (0 : unitInterval) := mdifferentiableAt_const
  have hd : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) 0 ((0 : unitInterval) : ℝ) :=
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2)).congr_deriv (by norm_num)
  have hd0 : mfderiv (𝓡∂ 1) (𝓡∂ 1) cubicStep (0 : unitInterval) = 0 :=
    mfderiv_Icc_eq_zero_of_deriv_eq_zero hstep (fun _ => rfl) hd.differentiableAt hd.deriv
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f
      (((0 : unitInterval) : ℝ), cubicStep 0) := hf.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (0 : unitInterval) hfd (hval.prodMk hstep)
  have h2 := mfderiv_comp (0 : unitInterval) hfd (hval.prodMk hconst)
  have h3 : mfderiv (𝓡∂ 1) (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
      (fun s : unitInterval => ((s : ℝ), cubicStep s)) 0 =
      mfderiv (𝓡∂ 1) (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
        (fun s : unitInterval => ((s : ℝ), cubicStep 0)) 0 := by
    rw [mfderiv_prodMk hval hstep, mfderiv_prodMk hval hconst, hd0, mfderiv_const]
  have h4 : f ∘ (fun s : unitInterval => ((s : ℝ), cubicStep 0)) = fun _ => (0 : ℝ) := by
    funext s
    refine h0 _ ?_
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    refine ⟨trivial, Or.inl (Subtype.ext ?_)⟩
    change 3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3 = 0
    norm_num
  change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    (f ∘ fun s : unitInterval => ((s : ℝ), cubicStep s)) 0 = 0
  rw [h1, h3, ← h2, h4, mfderiv_const]
  rfl

end Published3.ProperLink
