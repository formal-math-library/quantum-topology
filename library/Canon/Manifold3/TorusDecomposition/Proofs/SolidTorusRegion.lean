/-
The region of a solid torus off its boundary torus.
-/
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The region of a solid torus

An open embedding of `S¹ × ℂ` carries the closed solid torus to a compact region which is open
and connected off its boundary torus, and a connected set off that torus lies in the region or
misses it.

## Main results

* `NormalSurfaces.TorusUniqueness.subset_of_isPreconnected_disjoint`
* `NormalSurfaces.TorusUniqueness.solidTorus_region`
-/

open Set Metric Topology Function

namespace NormalSurfaces.TorusUniqueness

/-- A connected set off the frontier of a region that meets the region lies in it. -/
theorem subset_of_isPreconnected_disjoint {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {V F S : Set Z} (hV : IsCompact V) (hVo : IsOpen (V \ F)) (hS : IsPreconnected S)
    (hSF : Disjoint S F) (hne : (S ∩ V).Nonempty) : S ⊆ V := by
  refine (hS.subset_left_of_subset_union hVo hV.isClosed.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' hy.1) (fun y hy => ?_) ?_).trans sdiff_subset
  · exact (em (y ∈ V)).imp (fun h => ⟨h, disjoint_left.1 hSF hy⟩) id
  · obtain ⟨y, hy, hyV⟩ := hne
    exact ⟨y, hy, hyV, disjoint_left.1 hSF hy⟩

/-- The closed solid torus of an open embedding of `S¹ × ℂ` is a compact region, open and
connected off its boundary torus, which is in the closure of the rest. -/
theorem solidTorus_region {X : Type*} [TopologicalSpace X] [T2Space X] {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) :
    IsCompact (f '' (univ ×ˢ closedBall 0 1)) ∧
    IsOpen (f '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ sphere 0 1)) ∧
    IsPreconnected (f '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ sphere 0 1)) ∧
    f '' (univ ×ˢ sphere 0 1) ⊆
      closure (f '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ sphere 0 1)) ∧
    ∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ ↥(f '' (univ ×ˢ closedBall 0 1)),
      ∀ p, (φ p : X) ∈ f '' (univ ×ˢ sphere 0 1) ↔ ‖(p.1 : ℂ)‖ = 1 := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hc : IsCompact (f '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous
  have hdiff : f '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ sphere 0 1) =
      f '' (univ ×ˢ ball (0 : ℂ) 1) := by
    rw [← image_sdiff hf.injective, ← ball_union_sphere, prod_union, union_sdiff_right]
    exact congrArg (f '' ·) (sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' =>
      (mem_ball.1 hz.2).ne (mem_sphere.1 hz'.2)))
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · rw [hdiff]
    exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  · rw [hdiff]
    exact (isPreconnected_univ.prod (convex_ball _ _).isPreconnected).image _
      hf.continuous.continuousOn
  · rw [hdiff]
    rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    refine hf.continuous.continuousWithinAt.mem_closure_image ?_
    rw [closure_prod_eq, closure_ball _ one_ne_zero]
    exact ⟨subset_closure trivial, sphere_subset_closedBall hw.2⟩
  · let j : closedBall (0 : ℂ) 1 × Circle → X := fun p => f (p.2, (p.1 : ℂ))
    have hj : IsEmbedding j := by
      refine ((hf.continuous.comp (by fun_prop)).isClosedEmbedding fun p q h => ?_).isEmbedding
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hf.injective h)
      exact Prod.ext (Subtype.ext h2) h1
    have hjr : range j = f '' (univ ×ˢ closedBall 0 1) := by
      ext y
      exact ⟨fun ⟨p, hp⟩ => ⟨(p.2, p.1), ⟨trivial, p.1.2⟩, hp⟩,
        fun ⟨q, hq, h⟩ => ⟨(⟨q.2, hq.2⟩, q.1), h⟩⟩
    refine ⟨hj.toHomeomorph.trans (Homeomorph.setCongr hjr), fun p => ?_⟩
    show j p ∈ _ ↔ _
    rw [hf.injective.mem_set_image]
    simp

end NormalSurfaces.TorusUniqueness
