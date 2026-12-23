/-
Closed cochains of an infinite cyclic covering near a missing flat sphere.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.CoverPhase
import Canon.Lemmas.Duality.GermExact
import Canon.Lemmas.TopologicalTheories.CG.Anchor.ContractibleTube
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover

/-!
# Closed cochains near a missing flat sphere

Let `X` be the complement of a flat sphere in a four-dimensional space, and let a map from `X` to
the circle have winding number one on loops near every point of the sphere.  Then the 1-cochains of
the infinite cyclic covering of `X` that are closed near the sphere are exact nearer to it: the
covering is contractible over small tubes, and the sphere is made of two discs that meet in a
connected set.

## Main results

* `MixedLemmas.HalfSolvable.LineCover.liftPath_eq_vadd`: lifts of loops.
* `MixedLemmas.HalfSolvable.exists_cocyclesOn_le_of_flat`: closed cochains near the sphere.
-/

open AlgebraicTopology FarTopology.CG Function Knot.CassonGordon Metric Set SingularSimplex
  TopManifold Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Circle)}

/-- A loop with winding number `k` lifts to a path from a point to its translate by `k`. -/
theorem LineCover.liftPath_eq_vadd (y : LineCover f) (c : Path y.1.1 y.1.1) {k : ℤ}
    (h : phaseCochain f (ofPath c) = k) :
    (LineCover.isAddQuotientCoveringMap f).isCoveringMap.liftPath c y c.source 1 = k +ᵥ y := by
  have hp := LineCover.isAddQuotientCoveringMap f
  let γ := hp.isCoveringMap.liftPath c y c.source
  have hγ : ∀ t, (γ t).1.1 = c t := congrFun (hp.isCoveringMap.liftPath_lifts c y c.source)
  have h1 := (phaseCochain_ofPath_eq_iff f c rfl ((LineCover.height f).comp γ) (fun t => by
    rw [← hγ t]
    exact (γ t).2.symm) k).1 h
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    show γ 0 = y from hp.isCoveringMap.liftPath_zero _ _ _] at h1
  exact Subtype.ext (Prod.ext ((hγ 1).trans c.target) h1)

/-- **Closed cochains near a flat sphere are exact.**  Let `X` be the complement of a flat surface
made of two discs with connected intersection.  If a map from `X` to the circle has winding number
one on loops near every point of the surface, then the 1-cochains of the covering of `X` that are
closed over a neighbourhood of the surface are exact over a smaller one. -/
theorem exists_cocyclesOn_le_of_flat [T2Space Y] {i : C(X, Y)} (hi : IsOpenEmbedding i)
    (j k : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y)) (hj : Injective j) (hk : Injective k)
    (hjk : IsPreconnected (range j ∩ range k)) (hS : (range i)ᶜ = range j ∪ range k)
    (hflat : ∀ x ∈ (range i)ᶜ, HasFlatChartAt 4 2 (range i)ᶜ x)
    (hloop : ∀ x ∈ (range i)ᶜ, ∀ U ∈ 𝓝 x, ∃ (y : X) (γ : Path y y),
      (∀ t, i (γ t) ∈ U) ∧ phaseCochain f (ofPath γ) = 1)
    {N : Set Y} (hN : N ∈ 𝓝ˢ (range i)ᶜ) :
    ∃ N' ∈ 𝓝ˢ (range i)ᶜ, cocyclesOn ((fun z : LineCover f => i z.1.1) ⁻¹' N) 1 ≤
      coboundariesOn ((fun z : LineCover f => i z.1.1) ⁻¹' N') 1 := by
  have hf := LineCover.isAddQuotientCoveringMap f
  let e : X ≃ₜ ↥(range i)ᶜᶜ := hi.toIsEmbedding.toHomeomorph.trans (.setCongr (compl_compl _).symm)
  rw [hS] at hN ⊢
  refine exists_cocyclesOn_le_range_union_range (i.continuous.comp hf.continuous) j k hj hk hjk
    (fun x hx U hU hxU => ?_) hN
  rw [← hS] at hx
  refine exists_isOpen_contractibleSpace_preimage (hf.homeomorph_comp e) hx (hflat x hx)
    (fun V hV => ?_) hU hxU
  obtain ⟨x, γ, hγ, h1⟩ := hloop x hx V hV
  obtain ⟨y, rfl⟩ := hf.surjective x
  let Γ := hf.isCoveringMap.liftPath γ y γ.source
  have hΓ : ∀ t, (Γ t).1.1 = γ t := congrFun (hf.isCoveringMap.liftPath_lifts γ y γ.source)
  refine ⟨y, ⟨Γ, hf.isCoveringMap.liftPath_zero _ _ _, LineCover.liftPath_eq_vadd y γ h1⟩,
    fun t => ?_⟩
  show i (Γ t).1.1 ∈ V
  rw [hΓ]
  exact hγ t

end MixedLemmas.HalfSolvable
