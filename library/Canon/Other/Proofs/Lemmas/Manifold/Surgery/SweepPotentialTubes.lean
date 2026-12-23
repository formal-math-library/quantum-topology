import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Potential
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain

/-!
# Sweeps of spanning chains bounded in thin tubes

A chain bounded by a longitude and meridians of a tube becomes, with chains in the closed tubes,
one bounded by the component. So its sweep on paths outside these tubes is minus the linking
cocycle, changed by a potential.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_potential_sweepDegree_tubeBoundary`
-/

noncomputable section

open Set Function

namespace Canon.Link.IsOpenTubeFamily

open FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

/-- On paths outside the closed tubes of a radius, with ends off the chains, chains bounded by
longitudes with meridians of that radius sweep minus the linking cocycles, up to the difference of
a potential at the ends. -/
theorem exists_potential_sweepDegree_tubeBoundary (hτ : L.IsOpenTubeFamily τ) {r : ℝ} (hr : 0 < r)
    {A : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
        {S : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : ∀ i, S i ∈ chainsWithin (A i) 2)
    {cf : Fin L.numComponents → Fin L.numComponents → ℤ}
    (hSb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) = tubeBoundary hτ i (cf i) r) :
    ∃ δ : ↥L.complement → Fin L.numComponents → ℤ,
      ∀ {z w : ↥L.complement} (p : Path z w) (i : Fin L.numComponents),
        (z : (EuclideanSpace ℝ (Fin 3))) ∉ A i → (w : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
            (∀ t, (p t : (EuclideanSpace ℝ (Fin 3))) ∉ closedTubes τ r) →
          sweepDegree (S i) (pushChain (subtypeInclusion L.complement) 1
              (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
            -L.linkingCocycle i (Hurewicz.pathSimplex (p.map L.complementMap.continuous)) +
              (δ w i - δ z i) := by
  choose P hP hPb using fun i => exists_boundary_eq_tubeLongitudeChain_sub hτ i hr
  choose Q hQ hQb using fun j => exists_boundary_eq_tubeMeridianChain hτ j hr
  set D := fun i => -P i - ∑ j, cf i j • Q j
  have hD : ∀ i, D i ∈ chainsWithin (closedTubes τ r) 2 := fun i =>
    sub_mem (neg_mem (hP i)) (sum_mem fun j _ => zsmul_mem (hQ j) _)
  have hSD : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i + D i) =
      (curveEdge (L.curve i) (L.smooth i).continuous).toChain := fun i => by
    simp only [D, map_add, map_sub, map_neg, map_sum, map_zsmul, hSb, hPb, hQb, tubeBoundary]
    abel
  have hSV : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) ∈ chainsWithin
      (closedTubes τ r) 1 := fun i => by
    have h : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) =
        (curveEdge (L.curve i) (L.smooth i).continuous).toChain -
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (D i) := by
      rw [← hSD, map_add, add_sub_cancel_right]
    rw [h]
    refine sub_mem (chainsWithin_mono (range_subset_iff.2 fun t => ?_) (curveEdge_mem _))
      (singularBoundary_mem_chainsWithin (hD i))
    exact hτ.core i t ▸ mem_closedTubes_tube i (by simpa using hr.le)
  have hS₁ : ∀ i, S i ∈ chainsWithin (A i ∪ closedTubes τ r) 2 := fun i =>
    chainsWithin_mono subset_union_left (hS i)
  have hD₁ : ∀ i, D i ∈ chainsWithin (A i ∪ closedTubes τ r) 2 := fun i =>
    chainsWithin_mono subset_union_right (hD i)
  choose δ hδ using fun i =>
    exists_potential_sweepDegree L i (add_mem (hS₁ i) (hD₁ i)) (hSD i)
  refine ⟨fun z i => δ i z, fun {z w} p i hz hw hV => ?_⟩
  have hzV : (z : (EuclideanSpace ℝ (Fin 3))) ∉ closedTubes τ r := by simpa using hV 0
  have hwV : (w : (EuclideanSpace ℝ (Fin 3))) ∉ closedTubes τ r := by simpa using hV 1
  have hp : pushChain (subtypeInclusion L.complement) 1
      (SingularSimplex.toChain (Hurewicz.pathSimplex p)) ∈
      chainsOf (IsSweepEdge (A i ∪ closedTubes τ r) (closedTubes τ r)) := by
    rw [pushChain_toChain]
    refine toChain_mem_chainsOf ⟨?_, ?_, fun t => hV _⟩
    · simpa [Hurewicz.pathSimplex, stdSimplex.vertex, subtypeInclusion] using
        fun h : (z : (EuclideanSpace ℝ (Fin 3))) ∈ A i ∪ closedTubes τ r => h.elim hz hzV
    · simpa [Hurewicz.pathSimplex, stdSimplex.vertex, subtypeInclusion] using
        fun h : (w : (EuclideanSpace ℝ (Fin 3))) ∈ A i ∪ closedTubes τ r => h.elim hw hwV
  have h := hδ i (fun h => h.elim hz hzV) (fun h => h.elim hw hwV) p
  rwa [sweepDegree_add_left (hS₁ i) (hSV i) (hD₁ i) (singularBoundary_mem_chainsWithin (hD i)) hp,
    sweepDegree_eq_zero_of_avoid (hD i) hp, add_zero] at h

end Canon.Link.IsOpenTubeFamily

end
