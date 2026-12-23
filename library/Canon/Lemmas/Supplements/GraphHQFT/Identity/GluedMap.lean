/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Push

/-!
# The glued map of a coloured cobordism pushed off a collar

The slide along the lines of a collar keeps off the graph and does not move the base points, so
that a map off the graph, composed with it, stays in its class.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Collar.Push.exists_glued`: a map in the class of
  the cobordism, after the slide, is in the same class off every larger graph.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT Manifold
open FurtherTheorems.GraphHQFT (inward)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o}
  {T : M.marks → ℝ × ℝ → M.M}

/-- A line of the collar that meets the graph lies in it. -/
theorem Collar.mem_support_of_mem (c : f.Collar T) {t t' : EuclideanHalfSpace 1} {m : M.M}
    (h : c.map (t', m) ∈ P.graph.support) : c.map (t, m) ∈ P.graph.support := by
  rcases h with h | h
  · obtain ⟨d, p, hp, h⟩ := mem_iUnion.1 h
    exact (c.notMem_coupon t' m d ⟨p, ⟨hp.1, hp.2.1, by simp [show p.2.2 = 0 from hp.2.2]⟩, h⟩).elim
  · obtain ⟨b, ⟨s, u, z⟩, ⟨rfl, hu, rfl⟩, h⟩ := mem_iUnion.1 h
    obtain ⟨a, -, rfl, -⟩ := c.exists_of_map_eq t' m b (1 / 2, u, 0)
      ⟨by norm_num, hu, by norm_num⟩ h.symm
    refine .inr (mem_iUnion.2 ⟨(f.tip a).1,
      (1 / 2, inward (f.tip a).2 (c.height (halfLineCoord t)), 0), ⟨rfl, ?_, rfl⟩,
      (c.map_square a (1 / 2, 0) ⟨by norm_num, by norm_num⟩ t).symm⟩)
    have h₀ : 0 ≤ c.height (halfLineCoord t) := c.height_zero.symm.trans_le
      ((strictMono_of_deriv_pos c.deriv_height_pos).monotone (halfLineCoord_nonneg t))
    have h₁ := c.height_lt (halfLineCoord t)
    cases (f.tip a).2 <;> exact ⟨by simp [inward]; linarith, by simp [inward]; linarith⟩

namespace Collar.Push

variable {c : f.Collar T} (D : c.Push)

/-- The slide keeps off the graph. -/
theorem slide_notMem_support (s : I) {w : P.space.W} (hw : w ∉ P.graph.support) :
    D.slide (s, w) ∉ P.graph.support := by
  by_cases h : w ∈ range c.map
  · obtain ⟨⟨t, m⟩, rfl⟩ := h
    obtain ⟨t', -, h⟩ := D.slide_map s t m
    rw [h]
    exact fun h' => hw (c.mem_support_of_mem h')
  · rwa [D.slide_of_notMem s w h]

/-- The slide does not move the base points. -/
theorem slide_of_mem_points (s : I) {w : P.space.W} (hw : w ∈ boundaryPoints P.space ∪ P.points) :
    D.slide (s, w) = w := by
  by_cases h : w ∈ range c.map
  · obtain ⟨⟨t, m⟩, rfl⟩ := h
    rcases hw with hw | hw
    · have hb : c.map (t, m) ∈ (𝓡∂ (2 + 1)).boundary P.space.W := P.space.range_union.subset
        (hw.imp (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h)
      have h₀ := halfLineCoord_eq_zero_of_mem_boundary c.isLocalDiffeomorph hb
      obtain ⟨t', ht', h⟩ := D.slide_map s t m
      rw [h, show t' = t from halfLine_ext
        (h₀ ▸ (ht'.trans_eq h₀).antisymm (halfLineCoord_nonneg t'))]
    · exact (c.notMem_points t m hw).elim
  · exact D.slide_of_notMem s w h

/-- **The glued map**: a map in the class of `P`, after the slide, is in the same class off every
larger graph `Γ`. -/
theorem exists_glued {Γ : RibbonGraph P.space} (h : P.graph.support ⊆ Γ.support)
    (g : P.mapClass.Rep) :
    ∃ g' : (P.mapClass.comap (⟨fun w : ↥Γ.supportᶜ =>
        (⟨w, fun hw => w.2 (h hw)⟩ : ↥P.graph.supportᶜ), by fun_prop⟩) fun _ hw => hw).Rep,
      ∀ (w : ↥Γ.supportᶜ) (v : ↥P.graph.supportᶜ), (v : P.space.W) = D.slide (0, w) →
        g'.1.1 w = g.1.1 v := by
  let F : C(I × ↥Γ.supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun p => ⟨D.slide (p.1, p.2), D.slide_notMem_support p.1 fun hw => p.2.2 (h hw)⟩,
      (D.continuous_slide.comp (by fun_prop)).subtype_mk _⟩
  have hF : ∀ (s : I) (w : ↥Γ.supportᶜ), (w : P.space.W) ∈ boundaryPoints P.space ∪ P.points →
      (F (s, w) : P.space.W) = w := fun s w hw => D.slide_of_mem_points s hw
  refine ⟨⟨⟨g.1.1.comp (F.comp (.prodMk (.const _ 0) (.id _))), fun w hw =>
    g.1.2 (F (0, w)) (mem_preimage.2 (mem_of_eq_of_mem (hF 0 w hw) hw))⟩, ?_⟩,
      fun w v hv => congrArg g.1.1 (Subtype.ext hv.symm)⟩
  refine Eq.trans (Quotient.sound ⟨⟨⟨g.1.1.comp F, fun _ => rfl, fun w => ?_⟩, fun s w hw => ?_⟩⟩)
    (congrArg (BasedMap.HomotopyClass.comap _ fun _ hw => hw) g.2)
  · exact congrArg g.1.1 (Subtype.ext (D.slide_one w))
  · exact congrArg g.1.1 (Subtype.ext ((hF s w hw).trans (hF 0 w hw).symm))

end Collar.Push

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
