/-
Tail systems that follow a moving diagram keep the conditions of a cutting.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.Tail.Follow

/-!
# Following tail systems and the conditions of a cutting

A tail system that follows a tail system `τ` of a diagram `D` in a diagram on the graph of `D`
(`RibbonGraphB.Diagram.TailSystem.Follows`) has the columns, widths and shifts of `τ`, hence
the same intervals of feet. So its feet lie to the right of the points of the bottom, and the
coupons are listed in the order of their feet, when this holds for `τ`. Its rows are level when
those of `τ` are and the blends keep the margins and vanish below twice the margins, as the
blends `RibbonGraphB.Diagram.Tail.keepBlend` do.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B A' B' : Boundary V} {D : Diagram A B} {D' : Diagram A' B'}

namespace TailSystem.Follows

variable {τ' : D'.TailSystem} {τ : D.TailSystem} {β : ∀ c, (τ c).Blend}
  {e : D'.graph = D.graph}

/-- A system of tails that follows another one has the same left ends of the intervals that hold the
feet of the coupons. -/
theorem footLeft (h : τ'.Follows τ β e) (c : Fin D.graph.coupons) :
    τ'.footLeft (Fin.cast (congrArg coupons e.symm) c) = τ.footLeft c := by
  unfold TailSystem.footLeft
  rw [h.shift, h.column, h.halfWidth]

/-- A system of tails that follows another one has the same right ends of the intervals that hold
the feet of the coupons. -/
theorem footRight (h : τ'.Follows τ β e) (c : Fin D.graph.coupons) :
    τ'.footRight (Fin.cast (congrArg coupons e.symm) c) = τ.footRight c := by
  unfold TailSystem.footRight
  rw [h.shift, h.column, h.halfWidth]

/-- The feet of a following system lie to the right of the points of the bottom, if the two
diagrams have the same points on the bottom and this holds for the followed system. -/
theorem isRightFooted (h : τ'.Follows τ β e) (hA : A'.pts = A.pts) (hτ : τ.IsRightFooted) :
    τ'.IsRightFooted := by
  intro a ha c'
  obtain ⟨c, rfl⟩ : ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  rw [h.footLeft]
  exact hτ a (hA ▸ ha) c

/-- A list of the coupons in the order of the feet of the followed system is one for the
following system. -/
theorem isFootOrder (h : τ'.Follows τ β e) {σ : List (Fin D.graph.coupons)}
    (hσ : τ.IsFootOrder σ) :
    τ'.IsFootOrder (σ.map (Fin.cast (congrArg coupons e.symm))) := by
  refine ⟨fun c' => List.mem_map.2 ⟨Fin.cast (congrArg coupons e) c', hσ.1 _, rfl⟩, ?_⟩
  rw [List.pairwise_map]
  refine hσ.2.imp fun {c c'} hcc => ?_
  rw [h.footRight, h.footLeft]
  exact hcc

/-- **Level rows are kept.** If the blends keep the margins of the tails and their steps vanish
below twice the margins, the rows of a following system are level when those of the followed
system are. -/
theorem isLevel (h : τ'.Follows τ β e) (hm : ∀ c, (β c).margin = (τ c).margin)
    (hβ : ∀ c t, t ≤ -(2 * (τ c).margin) → (β c).step t = 0) (hτ : ∀ c, (τ c).IsLevel)
    (c' : Fin D'.graph.coupons) : (τ' c').IsLevel := by
  obtain ⟨c, rfl⟩ : ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  intro q hq
  rw [h.margin, hm] at hq
  rw [h.chart, (τ c).fderiv_followChart_fst (β c)
    ((D'.plaque_contDiff _).differentiable (by simp) q), hβ c _ hq, zero_smul, add_zero]
  exact hτ c q hq

end TailSystem.Follows

end Diagram

end RibbonGraphB

end
