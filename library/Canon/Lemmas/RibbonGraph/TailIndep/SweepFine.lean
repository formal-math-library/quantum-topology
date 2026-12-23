/-
The splicing widths of a window of times of a generic sweep.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepCut
import Canon.Lemmas.RibbonGraph.TailIndep.SweepJunction

/-!
# The splicing widths of a sweep

A diagram is cut along a system of tails with a splicing width `δ` that is fine for the system
(`RibbonGraphB.Diagram.TailSystem.IsFine`). For a generic sweep of the core of a ruled tail of a
clear system of tails, and for every small squeeze factor, one bound on the widths serves the
system, the levels at which the legs of the coupon are spliced, and the systems of all the times
of a bounded window: `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_forall_isFine`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The splicing widths of a window of times of a generic sweep**: for every small squeeze
factor and every bounded window of times, all small widths are fine for the system of tails and
for the systems of the sweep at the times of the window, and the legs of the coupon are spliced
above the heights at which the sweep moves the tail. -/
theorem IsGeneric.exists_forall_isFine (hτ : τ.IsClear)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁)) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ a b : ℝ, ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁,
      (∃ η, τ.IsFine δ η) ∧
      (∀ ℓ : D.graph.Leg, ℓ.coupon = c → S.z₁ ≤ τ.legLevel ℓ (2 * δ)) ∧
      ∀ s ∈ Icc a b, ∃ η, (S.system μ₀ s).IsFine δ η := by
  obtain ⟨ε₀, hε₀, hjun⟩ := S.exists_forall_ne_legPath hτ hgen
  obtain ⟨η, -, hfine⟩ := exists_isFine hτ.isSeparated
  have hlev := eventually_le_legLevel τ c
    (show S.z₁ < (τ c).depth by linarith [S.z₁_lt, S.isRuled.lt_zero])
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1
    (hfine.and hlev)
  refine ⟨min ε₀ S.bound, lt_min hε₀ S.bound_pos, fun μ₀ hμ₀ a b => ?_⟩
  obtain ⟨δ₃, hδ₃, hsys⟩ := S.exists_forall_isFine_system hτ.isSeparated hμ₀.1
    (hμ₀.2.trans (min_le_right _ _)) (isCompact_Icc (a := a) (b := b))
    fun s _ => hjun μ₀ ⟨hμ₀.1, hμ₀.2.trans (min_le_left _ _)⟩ s
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun δ hδ => ?_⟩
  obtain ⟨h1, h2⟩ := hδ₂' ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  exact ⟨⟨η, h1⟩, h2, fun s hs => hsys s hs δ ⟨hδ.1, hδ.2.le.trans (min_le_right _ _)⟩⟩

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
