/-
Three segments of the plane through one point.
-/
import Canon.Lemmas.Skein.CrossArcs

/-!
# Three segments through one point

The six points `±1`, `±i` and `±(1 + i)` are marked; the segments between opposite ones meet
pairwise at `0` only, with different tangent lines.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.ThreeSegments

open HomotopicMulticurves

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-- The tips of the segments. -/
def starTip (k : Fin 3) : ℂ := ![1, Complex.I, 1 + Complex.I] k

/-- The marked points. -/
def starMarked : Set ℂ := range starTip ∪ range fun k => -starTip k

/-- A segment. -/
def starArc (k : Fin 3) : MarkedCurve 𝓘(ℝ, ℂ) ℂ starMarked :=
  PlaneMarkedCurve.arc starMarked (fun t : ℝ => (Complex.ofRealCLM (2 * t - 1)) * starTip k)
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      contDiff_const)
    (fun t _ => by
      rw [CrossArcs.deriv_segment]
      fin_cases k <;> simp [starTip, Complex.ext_iff])
    (Or.inr ⟨k, by simp⟩) (Or.inl ⟨k, by norm_num⟩)
    (fun t ht h => by
      simp only [starMarked, mem_union, mem_range] at h
      rcases h with ⟨j, h⟩ | ⟨j, h⟩ <;> fin_cases k <;> fin_cases j <;>
        simp [starTip, Complex.ext_iff] at h <;> linarith [ht.1, ht.2])

/-- The points of a segment. -/
theorem starArc_apply (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (starArc k).toFun t = ((2 * t - 1 : ℝ) : ℂ) * starTip k :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- The middle of each segment is `0`. -/
theorem starArc_half (k : Fin 3) : (starArc k).toFun (1 / 2) = 0 := by
  rw [starArc_apply k ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The tangent line of a segment. -/
theorem span_outward_starArc (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Submodule.span ℝ {(starArc k).outward t} = Submodule.span ℝ {(2 : ℂ) * starTip k} := by
  have h : (starArc k).outward t =
      if t = 1 then -((2 : ℂ) * starTip k) else (2 : ℂ) * starTip k := by
    have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq (c := starArc k)
      (γ := fun t : ℝ => (Complex.ofRealCLM (2 * t - 1)) * starTip k) rfl
      (fun u hu => PlaneMarkedCurve.arc_toFun_of_mem hu)
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        contDiff_const) ht
    rw [CrossArcs.deriv_segment] at key
    by_cases h1 : t = 1
    · exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (if_pos h1).symm)
    · exact (if_neg h1).trans (key.trans (if_neg h1).symm)
  rw [h]
  split_ifs
  · rw [← neg_one_smul ℝ ((2 : ℂ) * starTip k)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  · rfl

/-- Two segments through one point at their parameters: one segment at one parameter, or two at
`0` with different tangent lines. -/
theorem starArc_meet {j k : Fin 3} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (starArc j).toFun t = (starArc k).toFun u) :
    (j = k ∧ t = u) ∨ ((starArc j).toFun t = 0 ∧
      Submodule.span ℝ {(starArc j).outward t} ≠ Submodule.span ℝ {(starArc k).outward u}) := by
  rw [span_outward_starArc j ht, span_outward_starArc k hu]
  rw [starArc_apply j ht, starArc_apply k hu] at h
  rw [starArc_apply j ht]
  rcases eq_or_ne j k with rfl | hjk
  · refine Or.inl ⟨rfl, ?_⟩
    have := Complex.ofReal_inj.1 (mul_right_cancel₀ (by
      fin_cases j <;> simp [starTip, Complex.ext_iff]) h)
    linarith
  · refine Or.inr ⟨?_, fun hs => ?_⟩
    · fin_cases j <;> fin_cases k <;> simp [starTip, Complex.ext_iff] at h hjk ⊢ <;> linarith
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (hs ▸ Submodule.mem_span_singleton_self ((2 : ℂ) * starTip j))
      fin_cases j <;> fin_cases k <;> simp [starTip, Complex.ext_iff] at hc hjk <;>
        linarith [hc.1, hc.2]

end

end Skein.ThreeSegments
