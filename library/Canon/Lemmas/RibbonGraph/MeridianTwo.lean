/-
A flat disc across one of two stacked round annuli which the other annulus crosses: it is not a
meridian disc.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# A disc crossed by a second ribbon

A stack of two round annuli is a ribbon diagram with two ribbons: the horizontal circles of
radius `1/4` around the axis of the cube at the heights `1/4` and `3/4`.  The flat disc with
centre `(1/4, 1/2, 1/4)`, a point of the lower circle, and radii `(1/8, 0, 0)` and
`(0, 0, ± 5/8)` meets the lower circle in its centre only, and its boundary misses both circles;
but the upper circle crosses it, at the point `(1/4, 1/2, 3/4)`.

* `RibbonGraphB.Diagram.mem_support_iff_of_isStack_roundAnnulus`: the points of a stack of two
  round annuli.
* `RibbonGraphB.Diagram.eq_zero_of_mem_lower_of_isStack_roundAnnulus`,
  `RibbonGraphB.Diagram.notMem_support_of_isStack_roundAnnulus`: the disc meets the lower annulus
  in its centre only, and its boundary misses the diagram.
* `RibbonGraphB.Diagram.not_isMeridianDisc_of_isStack_roundAnnulus`: the disc is not a meridian
  disc of any ribbon.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {X Y : C} {d e : Bool} {H : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The points of a stack of two round annuli are the points of the horizontal circles of radius
`1/4` around the axis of the cube at the heights `1/4` and `3/4`. -/
theorem mem_support_iff_of_isStack_roundAnnulus
    (hH : (roundAnnulus X d).IsStack (roundAnnulus Y e) H) {q : ℝ × ℝ × ℝ} :
    q ∈ H.support ↔ ∃ s : ℝ, q.1 = 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s) ∧
      q.2.1 = 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) ∧ (q.2.2 = 1 / 4 ∨ q.2.2 = 3 / 4) := by
  rw [hH.support_eq, roundAnnulus_support, roundAnnulus_support]
  constructor
  · rintro (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨s, rfl, rfl, Or.inl (by simp [squeeze, roundStrand, level]; norm_num)⟩
    · exact ⟨s, rfl, rfl, Or.inr (by simp [squeeze, roundStrand, level]; norm_num)⟩
  · rintro ⟨s, h1, h2, h3 | h3⟩
    · refine Or.inl ⟨roundStrand s, ⟨s, rfl⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · exact h1.symm
      · exact h2.symm
      · rw [h3]
        simp [squeeze, roundStrand, level]
        norm_num
    · refine Or.inr ⟨roundStrand s, ⟨s, rfl⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · exact h1.symm
      · exact h2.symm
      · rw [h3]
        simp [squeeze, roundStrand, level]
        norm_num

/-- A point of the flat disc with centre `(1/4, 1/2, 1/4)` and radii `(1/8, 0, 0)`, `(0, 0, c)`
that lies on one of the two circles of a stack of two round annuli has the coordinate `x = 0` in
the disc. -/
theorem fst_eq_zero_of_isStack_roundAnnulus
    (hH : (roundAnnulus X d).IsStack (roundAnnulus Y e) H) {c x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (hmem : ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, c) ∈
      H.support) : x = 0 := by
  obtain ⟨s, h1, h2, -⟩ := (mem_support_iff_of_isStack_roundAnnulus hH).1 hmem
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero] at h1 h2
  have hs : Real.sin (2 * Real.pi * s) = 0 := by linarith
  have hc : Real.cos (2 * Real.pi * s) = x / 2 - 1 := by linarith
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [hs, hc] at hcs
  have hx : x ≤ 1 := by nlinarith [sq_nonneg y]
  have h4 : x * (x - 4) = 0 := by nlinarith
  rcases mul_eq_zero.1 h4 with h | h
  · exact h
  · linarith

/-- The flat disc with centre `(1/4, 1/2, 1/4)` and radii `(1/8, 0, 0)`, `(0, 0, ± 5/8)` meets the
lower circle of a stack of two round annuli, the circle at the height `1/4`, in its centre
only. -/
theorem eq_zero_of_mem_lower_of_isStack_roundAnnulus
    (hH : (roundAnnulus X d).IsStack (roundAnnulus Y e) H) (σ : Bool) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (hmem : ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
      y • (0, 0, outward σ * (5 / 8)) ∈ H.support)
    (hlow : (((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
      y • (0, 0, outward σ * (5 / 8))).2.2 = 1 / 4) : x = 0 ∧ y = 0 := by
  refine ⟨fst_eq_zero_of_isStack_roundAnnulus hH hxy hmem, ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero] at hlow
  cases σ <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hlow <;> linarith

/-- The boundary of the flat disc with centre `(1/4, 1/2, 1/4)` and radii `(1/8, 0, 0)`,
`(0, 0, ± 5/8)` misses every stack of two round annuli. -/
theorem notMem_support_of_isStack_roundAnnulus
    (hH : (roundAnnulus X d).IsStack (roundAnnulus Y e) H) (σ : Bool) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 = 1) :
    ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, outward σ * (5 / 8)) ∉
      H.support := by
  intro hmem
  have hx := fst_eq_zero_of_isStack_roundAnnulus hH hxy.le hmem
  obtain ⟨s, -, -, h3⟩ := (mem_support_iff_of_isStack_roundAnnulus hH).1 hmem
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero] at h3
  rw [hx] at hxy
  have hy : y = 1 ∨ y = -1 := by
    have h4 : (y - 1) * (y + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  cases σ <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h3 <;>
    rcases hy with rfl | rfl <;> rcases h3 with h3 | h3 <;> norm_num at h3

/-- **A disc crossed by a second ribbon is not a meridian disc.**  The flat disc with centre
`(1/4, 1/2, 1/4)` and radii `(1/8, 0, 0)`, `(0, 0, ± 5/8)` is not a meridian disc of any ribbon
of a stack of two round annuli: the upper annulus crosses it at the point `(1/4, 1/2, 3/4)`. -/
theorem not_isMeridianDisc_of_isStack_roundAnnulus
    (hH : (roundAnnulus X d).IsStack (roundAnnulus Y e) H) (ρ : Fin H.graph.ribbons) (σ : Bool) :
    ¬ H.IsMeridianDisc ρ (1 / 4, 1 / 2, 1 / 4) (1 / 8, 0, 0) (0, 0, outward σ * (5 / 8)) := by
  rintro ⟨s, -, -, hdisc, -⟩
  have hmem : ((1 / 4, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) + (0 : ℝ) • (1 / 8, 0, 0) +
      (outward σ * (4 / 5)) • (0, 0, outward σ * (5 / 8)) ∈ H.support := by
    refine (mem_support_iff_of_isStack_roundAnnulus hH).2 ⟨1 / 2, ?_, ?_, Or.inr ?_⟩
    · have e : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      rw [e, Real.cos_pi]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
      norm_num
    · have e : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      rw [e, Real.sin_pi]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
      cases σ <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;> norm_num
  have hle : (0 : ℝ) ^ 2 + (outward σ * (4 / 5)) ^ 2 ≤ 1 := by
    cases σ <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;> norm_num
  have h := (hdisc 0 (outward σ * (4 / 5)) hle hmem).2
  cases σ <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h <;> norm_num at h

end Diagram

end RibbonGraphB

end
