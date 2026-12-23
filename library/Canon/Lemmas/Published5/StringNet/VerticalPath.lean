import Canon.Lemmas.FurtherTheorems.AnnularNets.TwoBars
import Canon.Published5.StringNet.Across
import Canon.Published5.StringNet.CircleValue

/-!
# Vertical paths on the cylinder

## Main results

* `Published5.StringNet.injOn_vertical`: vertical paths are embedded.
* `Published5.StringNet.disjoint_vertical`: vertical paths at different points of the circle do not
  meet.
* `Published5.StringNet.leavesAcross_vertical`: vertical paths across a circle of the annulus.
-/

open Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets

namespace Published5.StringNet

variable {x a b : ℝ}

/-- The points of a vertical path. -/
theorem proj_lineMap (x a b t : ℝ) :
    proj (AffineMap.lineMap ⟨x, a⟩ ⟨x, b⟩ t) = proj ⟨x, a + t * (b - a)⟩ :=
  congrArg proj (Complex.ext (by rw [lineMap_re]; simp) (lineMap_im _ _ _))

/-- Vertical paths are embedded. -/
theorem injOn_vertical (hab : a ≠ b) :
    InjOn (fun t : ℝ => proj (AffineMap.lineMap ⟨x, a⟩ ⟨x, b⟩ t)) (Icc 0 1) := fun s _ t _ h => by
  have h : (AffineMap.lineMap _ _ s : ℂ).im = (AffineMap.lineMap _ _ t : ℂ).im :=
    congrArg Prod.snd h
  rw [lineMap_im, lineMap_im, add_right_inj] at h
  exact mul_right_cancel₀ (sub_ne_zero.2 hab.symm) h

/-- Vertical paths at different points of the circle do not meet. -/
theorem disjoint_vertical {C : Type*} (V : CircleValue C) (a b : ℝ) :
    V.points.Pairwise fun p q =>
      Disjoint ((fun t : ℝ => proj (AffineMap.lineMap ⟨p.1, a⟩ ⟨p.1, b⟩ t)) '' Icc 0 1)
        ((fun t : ℝ => proj (AffineMap.lineMap ⟨q.1, a⟩ ⟨q.1, b⟩ t)) '' Icc 0 1) := by
  refine V.pairwise.imp_of_mem fun {p q} hp hq hpq => disjoint_left.2 ?_
  rintro _ ⟨s, -, rfl⟩ ⟨t, -, h⟩
  simp only [proj_lineMap] at h
  exact proj_ne_of_lt hpq
    (by change q.1 < p.1 + 1; linarith [(V.mem p hp).1, (V.mem q hq).2]) h.symm

/-- **A vertical path across a circle of the annulus** leaves the annulus, and every part of it that
contains the path up to the circle. -/
theorem leavesAcross_vertical {U : Set Cylinder} (hU : U ⊆ {x | x.2 ∈ Ioo (0 : ℝ) 1})
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, proj ⟨x, y⟩ ∈ U) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b < 0 ∨ 1 < b) :
    LeavesAcross U fun t => proj (AffineMap.lineMap ⟨x, a⟩ ⟨x, b⟩ t) := by
  have hcl : closure U ⊆ {x | x.2 ∈ Icc (0 : ℝ) 1} :=
    closure_minimal (fun y hy => Ioo_subset_Icc_self (hU hy)) (isClosed_Icc.preimage continuous_snd)
  have hc : Continuous fun t : ℝ => proj (AffineMap.lineMap ⟨x, a⟩ ⟨x, b⟩ t) :=
    isLocalHomeomorph_proj.continuous.comp (AffineMap.lineMap_continuous)
  rcases hb with hb | hb
  · have hab : 0 < a - b := by linarith [ha.1]
    refine .of_continuousOn hc.continuousOn (t := a / (a - b))
      ⟨div_pos ha.1 hab, (div_lt_one hab).2 (by linarith)⟩ (fun t ht => ?_) fun t ht hm => ?_
    · have := (lt_div_iff₀ hab).1 ht.2
      rw [proj_lineMap]
      exact h _ ⟨by linarith, by nlinarith [ht.1, ha.2]⟩
    · have := (div_lt_iff₀ hab).1 ht.1
      have h0 : 0 ≤ (AffineMap.lineMap _ _ t : ℂ).im := (hcl hm).1
      rw [lineMap_im] at h0
      linarith
  · have hab : 0 < b - a := by linarith [ha.2]
    refine .of_continuousOn hc.continuousOn (t := (1 - a) / (b - a))
      ⟨div_pos (by linarith [ha.2]) hab, (div_lt_one hab).2 (by linarith)⟩ (fun t ht => ?_)
      fun t ht hm => ?_
    · have := (lt_div_iff₀ hab).1 ht.2
      rw [proj_lineMap]
      exact h _ ⟨by nlinarith [ht.1, ha.1], by linarith⟩
    · have := (div_lt_iff₀ hab).1 ht.1
      have h1 : (AffineMap.lineMap _ _ t : ℂ).im ≤ 1 := (hcl hm).2
      rw [lineMap_im] at h1
      linarith

end Published5.StringNet
