/-
Standard systems of generators: existence, presentation and boundary loops.
-/
import Canon.Lemmas.Surface.StandardGenerators.Curves
import Canon.Lemmas.Surface.StandardGenerators.Generation

/-!
# Standard systems of generators

## Main results

* `Surface.IsStandardGeneratorSystem.isPresentedBySurfaceRelation`: the relation of a standard
  system is the only one.
* `Surface.IsStandardGeneratorSystem.exists_boundaryLoops`: each further generator goes to a
  boundary circle, once round it and back.
* `Surface.CompactOriented.exists_isStandardGeneratorSystem`: every compact oriented surface has a
  standard system at every point.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {g r : ℕ}
  {a b : Fin g → FundamentalGroup.Concat S x} {c : Fin r → FundamentalGroup.Concat S x}

/-- **The presentation.**  The relation of a standard system of generators is the only one. -/
theorem IsStandardGeneratorSystem.isPresentedBySurfaceRelation
    (h : IsStandardGeneratorSystem o x a b c) : IsPresentedBySurfaceRelation a b c := by
  obtain ⟨a', b', c', h', -⟩ :=
    (⟨o, h.1.1⟩ : CompactOriented S g r).exists_presentedBySurfaceRelation_boundary x
  exact h'.of_closure_eq_top h.1.2.1 h.1.2.2

/-- **The boundary loops.**  The element `cⱼ` goes along a path to the `j`-th of the boundary
circles, once round it in the direction of the boundary orientation, and back. -/
theorem IsStandardGeneratorSystem.exists_boundaryLoops (h : IsStandardGeneratorSystem o x a b c) :
    ∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧
          c j = FundamentalGroup.Concat.mk (p.trans (l.trans p.symm)) := by
  obtain ⟨γ, hγ, hd, hU, _, q, _, _, p, -, -, hc⟩ := h.2.1
  exact ⟨γ, hγ, hd, hU, fun j => ⟨q.trans (p j), hc j⟩⟩

/-- **Existence.**  A compact oriented surface has a standard system of generators at every
point. -/
theorem CompactOriented.exists_isStandardGeneratorSystem (σ : CompactOriented S g r) (x : S) :
    ∃ (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x),
      IsStandardGeneratorSystem σ.orientation x a b c := by
  obtain ⟨a, b, c, h, hcurves, hcycle⟩ := σ.exists_standardCurves x
  exact ⟨a, b, c, ⟨σ.isOfType, h.closure_eq_top, Goldman.commutatorPrefix_self a b ▸ h.relation⟩,
    hcurves, hcycle⟩

end Surface
