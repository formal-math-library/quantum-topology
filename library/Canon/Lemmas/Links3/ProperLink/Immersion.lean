/-
Curve systems used to test proper immersions: single closed curves, single arcs, graphs.
-/
import Canon.Lemmas.Clasper.FigureEight
import Canon.Lemmas.Clasper.MulAbs
import Canon.Lemmas.Clasper.StrandFan

/-!
# Closed curves and arcs as curve systems

* `Published3.ProperLink.closedCurve_eq_of_sameParam_iff`: a closed curve is well defined on the
  circle exactly when it is periodic.
* `Published3.ProperLink.unitSegment`: a segment of the real line, as a curve system with one arc.
* `Published3.ProperLink.roughGraph`, `Published3.ProperLink.not_contMDiff_roughGraph`: a graph
  over the interval that is continuously differentiable but not smooth.
-/

open scoped Manifold ContDiff
open Clasper

namespace Published3.ProperLink

/-- A closed curve takes the same value on parameters standing for the same point of the circle
exactly when it has the period `2π`. -/
theorem closedCurve_eq_of_sameParam_iff {X : Type*} (g : ℝ → X) :
    (∀ x y, SameParam x y → closedCurve g x = closedCurve g y) ↔
      Function.Periodic g (2 * Real.pi) := by
  constructor
  · intro h s
    exact h (Sum.inr (0, s + 2 * Real.pi)) (Sum.inr (0, s)) (sameParam_add_two_pi 0 s)
  · rintro h (p | ⟨i, s⟩) (q | ⟨j, t⟩) hs
    · exact p.1.elim0
    · exact p.1.elim0
    · exact q.1.elim0
    · obtain ⟨-, n, hn⟩ := sameParam_inr_inr.1 hs
      have h1 : s = t + n * (2 * Real.pi) := by
        simp only at hn
        linarith
      change g s = g t
      rw [h1]
      exact h.int_mul n t

/-- The segment from `0` to `1` of the real line, as a curve system with one arc. -/
def unitSegment : CurveParam 1 0 → ℝ :=
  Sum.elim (fun p => p.2) fun p => p.1.elim0

/-- The segment respects the identification of parameters, which is trivial for arcs. -/
theorem unitSegment_eq_of_sameParam (x y : CurveParam 1 0) (h : SameParam x y) :
    unitSegment x = unitSegment y := by
  rcases x with p | p <;> rcases y with q | q
  · rw [sameParam_inl_inl.1 h]
  · exact q.1.elim0
  · exact p.1.elim0
  · exact p.1.elim0

/-- The velocity of the segment vanishes nowhere. -/
theorem velocity_unitSegment_ne_zero (x : CurveParam 1 0) : velocity 𝓘(ℝ, ℝ) unitSegment x ≠ 0 := by
  rcases x with p | p
  · rw [velocity_inl]
    have h := mfderiv_comp_subtypeVal_Icc_one_of_normedSpace (g := fun s : ℝ => s) p.2
      differentiableAt_id
    rw [deriv_id''] at h
    exact fun h0 => one_ne_zero (α := ℝ) (h.symm.trans h0)
  · exact p.1.elim0

/-- The graph over the interval of the function `t ↦ 1/2 + (t - 1/2)/2 + (t - 1/2) |t - 1/2|`, as
a curve system with one arc. -/
noncomputable def roughGraph : CurveParam 1 0 → ℝ × unitInterval :=
  graphSystem fun _ t => 1 / 2 + (t - 1 / 2) / 2 + (t - 1 / 2) * |t - 1 / 2|

/-- The arc of the graph `roughGraph` is not smooth. -/
theorem not_contMDiff_roughGraph :
    ¬ ContMDiff (𝓡∂ 1) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      fun t : Set.Icc (0 : ℝ) 1 => roughGraph (Sum.inl (0, t)) := by
  intro h
  set g : ℝ → ℝ := fun u => 1 / 2 + (u - 1 / 2) / 2 + (u - 1 / 2) * |u - 1 / 2| with hg
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun s : Set.Icc (0 : ℝ) 1 => g s := contMDiff_fst.comp h
  have h2 : ContDiffOn ℝ ∞ g (Set.Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((h1.comp_contMDiffOn (contMDiffOn_projIcc (x := (0 : ℝ))
      (y := 1))).congr fun u hu => by
        rw [Function.comp_apply, Set.projIcc_of_mem _ hu])
  have h3 : ContDiffOn ℝ 1 (deriv g) (Set.Ioo 0 1) :=
    (h2.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (WithTop.coe_le_coe.2 le_top)
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h4 : DifferentiableAt ℝ (deriv g) (1 / 2) :=
    (h3.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have h5 : deriv g = fun u => 1 / 2 + 2 * |u - 1 / 2| := funext fun u =>
    (hasDerivAt_mul_abs_arc u).deriv
  rw [h5] at h4
  have h4' : DifferentiableAt ℝ (fun u : ℝ => 1 / 2 + 2 * |u - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
    rwa [zero_add]
  have h6 := ((h4'.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2 : ℝ))).sub_const
    (1 / 2 : ℝ)).div_const 2
  refine not_differentiableAt_abs_zero (h6.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
  intro v
  simp only [Function.comp_apply, id_eq, add_sub_cancel_right, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]

end Published3.ProperLink
