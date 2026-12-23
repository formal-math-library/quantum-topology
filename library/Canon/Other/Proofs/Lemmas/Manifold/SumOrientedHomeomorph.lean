import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Orientation-preserving maps into and out of disjoint unions

Preserving orientation in the topological sense is tested on the two summands of a disjoint union,
and does not change when the target is enlarged by a summand.

## Main results

* `Canon.isTopologicallyOrientationPreserving_sum_iff`
* `Canon.isTopologicallyOrientationPreserving_inl_comp_iff`,
  `Canon.isTopologicallyOrientationPreserving_inr_comp_iff`
* `Canon.AreOrientedHomeomorphic.disjointUnion`: orientation-preserving homeomorphisms can be
  applied to the two summands.
* `Canon.AreOrientedHomeomorphic.disjointUnion_empty`: an empty summand can be omitted.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {n : ℕ} {M M' N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) 1 M']
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) M'}
  {p : ManifoldOrientation (𝓡 n) N}

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 M'] in
private lemma extChartAt_inl_apply (x z : M) :
    extChartAt (𝓡 n) (Sum.inl x : M ⊕ M') (Sum.inl z) = extChartAt (𝓡 n) x z := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 M'] in
private lemma extChartAt_inr_apply (x z : M') :
    extChartAt (𝓡 n) (Sum.inr x : M ⊕ M') (Sum.inr z) = extChartAt (𝓡 n) x z := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 M'] in
private lemma extChartAt_inl_symm (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) (Sum.inl x : M ⊕ M')).symm v = Sum.inl ((extChartAt (𝓡 n) x).symm v) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 M'] in
private lemma extChartAt_inr_symm (x : M') (v : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) (Sum.inr x : M ⊕ M')).symm v = Sum.inr ((extChartAt (𝓡 n) x).symm v) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

/-- A map out of a disjoint union preserves orientation if and only if both restrictions do. -/
theorem isTopologicallyOrientationPreserving_sum_iff {f : M ⊕ M' → N} :
    IsTopologicallyOrientationPreserving (o.sum o') p f ↔
      IsTopologicallyOrientationPreserving o p (f ∘ Sum.inl) ∧
        IsTopologicallyOrientationPreserving o' p (f ∘ Sum.inr) := by
  refine ⟨fun ⟨hc, h⟩ => ⟨⟨hc.comp continuous_inl, fun x _ => ?_⟩,
    ⟨hc.comp continuous_inr, fun x _ => ?_⟩⟩, fun ⟨⟨hc, h⟩, hc', h'⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨L, hL, hd⟩ := h (.inl x) BoundarylessManifold.isInteriorPoint
    simp only [extChartAt_inl_apply, extChartAt_inl_symm] at hd
    exact ⟨L, hL, hd⟩
  · obtain ⟨L, hL, hd⟩ := h (.inr x) BoundarylessManifold.isInteriorPoint
    simp only [extChartAt_inr_apply, extChartAt_inr_symm] at hd
    exact ⟨L, hL, hd⟩
  · exact (Sum.elim_comp_inl_inr f).symm ▸ hc.sumElim hc'
  · rintro (x | x) -
    · obtain ⟨L, hL, hd⟩ := h x BoundarylessManifold.isInteriorPoint
      refine ⟨L, hL, ?_⟩
      simp only [extChartAt_inl_apply, extChartAt_inl_symm]
      exact hd
    · obtain ⟨L, hL, hd⟩ := h' x BoundarylessManifold.isInteriorPoint
      refine ⟨L, hL, ?_⟩
      simp only [extChartAt_inr_apply, extChartAt_inr_symm]
      exact hd

/-- A map into the left summand preserves orientation as a map into the disjoint union. -/
theorem isTopologicallyOrientationPreserving_inl_comp_iff {f : N → M} :
    IsTopologicallyOrientationPreserving p (o.sum o') (Sum.inl ∘ f) ↔
      IsTopologicallyOrientationPreserving p o f := by
  refine and_congr Topology.IsEmbedding.inl.continuous_iff.symm
    (forall₂_congr fun x _ => exists_congr fun L => ?_)
  simp only [Function.comp_apply, extChartAt_inl_apply, ManifoldOrientation.sum_orient_inl]

/-- A map into the right summand preserves orientation as a map into the disjoint union. -/
theorem isTopologicallyOrientationPreserving_inr_comp_iff {f : N → M'} :
    IsTopologicallyOrientationPreserving p (o.sum o') (Sum.inr ∘ f) ↔
      IsTopologicallyOrientationPreserving p o' f := by
  refine and_congr Topology.IsEmbedding.inr.continuous_iff.symm
    (forall₂_congr fun x _ => exists_congr fun L => ?_)
  simp only [Function.comp_apply, extChartAt_inr_apply, ManifoldOrientation.sum_orient_inr]

section ClosedOriented

open scoped ContDiff

/-- Orientation-preservingly homeomorphic summands give orientation-preservingly homeomorphic
disjoint unions. -/
theorem AreOrientedHomeomorphic.disjointUnion {X X' Y Y' : ClosedOrientedManifold 3}
    (h : AreOrientedHomeomorphic X.orientation X'.orientation)
    (h' : AreOrientedHomeomorphic Y.orientation Y'.orientation) :
    AreOrientedHomeomorphic (X.disjointUnion Y).orientation (X'.disjointUnion Y').orientation := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.sumCongr g, isTopologicallyOrientationPreserving_sum_iff.2
    ⟨isTopologicallyOrientationPreserving_inl_comp_iff.2 hf,
      isTopologicallyOrientationPreserving_inr_comp_iff.2 hg⟩⟩

/-- An empty summand can be omitted. -/
theorem AreOrientedHomeomorphic.disjointUnion_empty (X : ClosedOrientedManifold 3) :
    AreOrientedHomeomorphic (X.disjointUnion (ClosedOrientedManifold.empty 3)).orientation
      X.orientation :=
  AreOrientedHomeomorphic.symm
    ⟨(Homeomorph.sumEmpty X.carrier (ClosedOrientedManifold.empty 3).carrier).symm,
      isTopologicallyOrientationPreserving_inl_comp_iff.2
        (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
          (isOrientationPreserving_id X.orientation))⟩

end ClosedOriented

end Canon

end
