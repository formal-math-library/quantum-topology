import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking

/-!
# Sweeps along paths and linking cocycles

Along paths off a link the sweep of a chain bounded by a component and minus the linking cocycle
agree up to the difference of one potential at the two ends, as they agree on cycles.

## Main results

* `Canon.FieldDegree.exists_potential_sweepDegree`
-/

noncomputable section

open Set Metric Topology

namespace Canon.FieldDegree

variable {A : Set (EuclideanSpace ℝ (Fin 3))} {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}

/-- The sweep along a path with ends off the chain is minus the linking cocycle, up to the
difference of a potential at the ends. -/
theorem exists_potential_sweepDegree (L : Link) (i : Fin L.numComponents)
    (hS : S ∈ chainsWithin A 2)
    (hSL : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        (curveEdge (L.curve i) (L.smooth i).continuous).toChain) :
    ∃ δ : ↥L.complement → ℤ, ∀ {a b : ↥L.complement}, (a : (EuclideanSpace ℝ (Fin 3))) ∉ A →
        (b : (EuclideanSpace ℝ (Fin 3))) ∉ A →
      ∀ p : Path a b,
        sweepDegree S (pushChain (subtypeInclusion L.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
          -L.linkingCocycle i (Hurewicz.pathSimplex (p.map L.complementMap.continuous)) +
            (δ b - δ a) := by
  classical
  by_cases h : ∃ y : ↥L.complement, (y : (EuclideanSpace ℝ (Fin 3))) ∉ A
  swap
  · exact ⟨0, fun {a _} ha => absurd ⟨a, ha⟩ h⟩
  obtain ⟨y, hy⟩ := h
  have : PathConnectedSpace ↥L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  let w : ∀ {a b : ↥L.complement}, Path a b → singularChains ↥L.complement 1 := fun p =>
    (SingularSimplex.toChain (Hurewicz.pathSimplex p))
  let f : singularChains ↥L.complement 1 →+ ℤ :=
    (sweepDegree S).comp (pushChain (subtypeInclusion L.complement) 1) +
      (evalChain (L.linkingCocycle i)).comp (pushChain L.complementMap 1)
  refine ⟨fun b => f (w (PathConnectedSpace.somePath y b)), fun {a b} ha hb p => ?_⟩
  have hbd : ∀ {a b : ↥L.complement} (p : Path a b), singularBoundary _ 0 (w p) =
      SingularSimplex.toChain (ContinuousMap.const _ b) -
        SingularSimplex.toChain (ContinuousMap.const _ a) := fun {a b} p => by
    have e : ∀ j : Fin 2, SingularSimplex.face (Hurewicz.pathSimplex p) j =
        ContinuousMap.const _ (Hurewicz.pathSimplex p (stdSimplex.vertex (j.succAbove 0))) :=
      fun j => ContinuousMap.ext fun t => by
        rw [Subsingleton.elim t (stdSimplex.vertex 0)]
        simp [SingularSimplex.face, stdSimplex.map_vertex]
    simp only [w, singularBoundary_toChain, e]
    simp [Hurewicz.pathSimplex, stdSimplex.vertex, sub_eq_add_neg]
  let z := w (PathConnectedSpace.somePath y a) + w p - w (PathConnectedSpace.somePath y b)
  have hz0 : singularBoundary _ 0 z = 0 := by
    simp only [z, map_add, map_sub, hbd]
    abel
  let P := chainsOf fun e : SingularSimplex ↥L.complement 1 =>
    (e (stdSimplex.vertex 0) : (EuclideanSpace ℝ (Fin 3))) ∉ A ∧
        (e (stdSimplex.vertex 1) : (EuclideanSpace ℝ (Fin 3))) ∉ A
  have hmem : ∀ {a b : ↥L.complement} (p : Path a b), (a : (EuclideanSpace ℝ (Fin 3))) ∉ A →
      (b : (EuclideanSpace ℝ (Fin 3))) ∉ A → w p ∈ P :=
    fun p ha hb => toChain_mem_chainsOf
      ⟨by simpa [Hurewicz.pathSimplex, stdSimplex.vertex] using ha,
        by simpa [Hurewicz.pathSimplex, stdSimplex.vertex] using hb⟩
  have hz : f z = 0 := by
    simp only [f, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      sweepDegree_eq_neg_linkingCocycle L i hS hSL hz0
        (sub_mem (add_mem (hmem _ hy ha) (hmem p ha hb)) (hmem _ hy hb)), neg_add_cancel]
  have hfp : f (w p) = sweepDegree S (pushChain (subtypeInclusion L.complement) 1
      (SingularSimplex.toChain (Hurewicz.pathSimplex p))) +
        L.linkingCocycle i (Hurewicz.pathSimplex (p.map L.complementMap.continuous)) := by
    simp only [f, w, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
    congr 1
    rw [pushChain_toChain, evalChain_toChain]
    rfl
  simp only [z, map_add, map_sub, hfp] at hz
  linarith

end Canon.FieldDegree

end
