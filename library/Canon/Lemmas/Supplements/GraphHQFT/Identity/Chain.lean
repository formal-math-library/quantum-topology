/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Beads
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Refined

/-!
# A coloured cobordism with coupons at the marked points of a surface

Coupons are inserted, one after the other, in all arcs that end on a surface.  The result represents
the same morphism.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_refined`
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph (square_subset line_subset)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {r : M.marks → ℝ} {o : Bool}

/-- The new coupons keep off the base points. -/
theorem Beaded.disjoint_points {hr : M.AreSizes fun a => 3 * r a} {P : ColouredXGraph S φ}
    {f : M.EndIso P o} {c : f.Collar fun a => M.tile a (r a)} {A : Finset M.marks}
    (B : Beaded hr c A) : Disjoint P.points B.graph.support := by
  refine disjoint_left.2 fun w hw => ?_
  have hw' := (P.point_mem w hw).1
  rintro (h | h)
  · obtain ⟨d, p, hp, rfl⟩ := mem_iUnion.1 h
    rcases B.exists_coupon d with ⟨d, rfl⟩ | ⟨a, -, hd⟩
    · rw [B.coupon_old] at hw'
      exact hw' (.inl (mem_iUnion.2 ⟨d, p, hp, rfl⟩))
    · rw [hd] at hw
      exact beadBox_notMem_points hr c a (square_subset hp) hw
  · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 h
    rcases B.exists_arc b with ⟨b, rfl⟩ | ⟨a, -, hb⟩
    · rw [B.arc_core] at hw'
      exact hw' (.inr (mem_iUnion.2 ⟨b, (p.1, B.height b p.2.1, p.2.2),
        ⟨hp.1, B.height_mem hp.2.1, hp.2.2⟩, rfl⟩))
    · rw [hb] at hw'
      have h : fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1 ∈ Icc (0 : ℝ) 1 :=
        (stub_mem c a (line_subset hp)).2.1
      exact hw' (.inr (mem_iUnion.2 ⟨_, (p.1, fromTip (f.tip a).2 (c.height ∘ stubHeight) p.2.1,
        p.2.2), ⟨hp.1, h, hp.2.2⟩, rfl⟩))

/-- **Coupons at the marked points** are inserted one after the other. -/
theorem exists_refined (hr : M.AreSizes fun a => 3 * r a) {N N' : ColouredSurface S φ}
    (P : ColouredCobordism N N') {f : M.EndIso P.toColouredXGraph o}
    (c : f.Collar fun a => M.tile a (r a)) (A : Finset M.marks) :
    ∃ B : Beaded hr c A, Nonempty (P.Refined B.graph) := by
  induction A using Finset.cons_induction with
  | empty => exact ⟨.base hr c, ⟨.refl P⟩⟩
  | cons a A ha h =>
    obtain ⟨B, ⟨F⟩⟩ := h
    exact ⟨B.cons ha, ⟨F.stabilise (B.place ha).insertion (B.cons ha).disjoint_points⟩⟩

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
