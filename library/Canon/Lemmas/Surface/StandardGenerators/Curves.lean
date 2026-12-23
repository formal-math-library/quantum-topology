/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Surface.StandardGenerators.Existence

/-!
# Standard generators of a surface group from simple curves

A compact oriented surface of genus `g` with `r` boundary circles has, at every base point, standard
generators that come from simple loops and simple arcs to the boundary circles with only their ends
in common; without boundary, the chain of their relation represents the fundamental class.

## Main statements

* `Surface.CompactOriented.exists_standardCurves`: the generators and the curves.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Standard generators from simple curves.**  The fundamental group of a compact oriented surface
of genus `g` with `r` boundary circles is presented by elements `aᵢ`, `bᵢ`, `cⱼ` with the relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1` which come, along a path `q` from the base point to a point `y`, from simple
loops `αᵢ`, `βᵢ` at `y` and simple arcs `pⱼ` from `y` to the boundary circles, no two of which have
more than their ends in common: `cⱼ` goes along `pⱼ` to the `j`-th circle, once round it in the
direction of the boundary orientation, and back.  If there is no boundary, the chain of the relation
represents the fundamental class. -/
theorem CompactOriented.exists_standardCurves {g r : ℕ} (σ : CompactOriented S g r) (x : S) :
    ∃ (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x),
      IsPresentedBySurfaceRelation a b c ∧
      (∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle σ.orientation (γ j)) ∧
        (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
        (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
        ∃ (y : S) (q : Path x y) (α β : Fin g → Path y y) (p : ∀ j, Path y (γ j 0)),
          (let τ : (Fin g ⊕ Fin g) ⊕ Fin r → unitInterval → S :=
            Sum.elim (Sum.elim (fun i => α i) fun i => β i) fun j => p j
          (∀ k l s t, τ k s = τ l t → k = l ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
            ∀ k s, τ k s ∈ (𝓡∂ 2).boundary S → k.isRight ∧ s = 1) ∧
          (∀ i, a i = FundamentalGroup.Concat.mk (q.trans ((α i).trans q.symm)) ∧
            b i = FundamentalGroup.Concat.mk (q.trans ((β i).trans q.symm))) ∧
          ∀ j, ∃ l : Path (γ j 0) (γ j 0), (∀ t : unitInterval, l t = γ j t) ∧
            c j = FundamentalGroup.Concat.mk
              ((q.trans (p j)).trans (l.trans (q.trans (p j)).symm))) ∧
      (r = 0 → Goldman.IsFundamentalGroupCycle σ.orientation x (Goldman.relatorChain a b c)) := by
  obtain ⟨a, b, c, hp, hγ⟩ := σ.exists_simpleGenerators x
  rcases r with _ | r
  · have := σ.isOfType.t2Space
    have := σ.isOfType.compactSpace
    have := σ.isOfType.connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨γ, h₁, h₂, hU, y, q, α, β, p, ⟨hτ, hbd⟩, hab, hc⟩ := hγ
    have : BoundarylessManifold (𝓡∂ 2) S :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty (by simpa using hU.symm)
    rcases hp.isFundamentalGroupCycle_relatorChain_or_rev σ.orientation (by simp) with h | h
    · exact ⟨a, b, c, hp, ⟨γ, h₁, h₂, hU, y, q, α, β, p, ⟨hτ, hbd⟩, hab, hc⟩, fun _ => h⟩
    let π : (Fin g ⊕ Fin g) ⊕ Fin 0 → (Fin g ⊕ Fin g) ⊕ Fin 0 :=
      Sum.map (fun i => (i.map Fin.rev Fin.rev).swap) id
    have hπ : Injective π := (Sum.swap_leftInverse.injective.comp
      (Fin.rev_injective.sumMap Fin.rev_injective)).sumMap injective_id
    refine ⟨_, _, c, hp.rev, ⟨γ, h₁, h₂, hU, y, q, fun i => β i.rev, fun i => α i.rev, p,
      ⟨fun k l s t h => (hτ (π k) (π l) s t ?_).imp_left (And.imp_left fun h => hπ h),
        fun k s h => ?_⟩, fun i => ⟨(hab _).2, (hab _).1⟩, hc⟩, fun _ => h⟩
    · rcases k with (k | k) | k <;> rcases l with (l | l) | l <;> exact h
    · rw [← hU] at h
      simp at h
  · exact ⟨a, b, c, hp, hγ, fun h => absurd h (by simp)⟩

end Surface
