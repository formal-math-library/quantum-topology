/-
Curve systems of a surface: the curve system of a smooth multicurve, and the points of an
edge-transverse curve system on the edges of an ideal triangulation.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Skein.Cut.Segments

/-!
# Curve systems

First facts on the vocabulary of normal position (`Canon.Lemmas.Surface.NormalCurve`).

## Main results

* `Surface.IsSmoothMulticurve.exists_isCurveSystem`: a smooth multicurve is the union of the
  images of the curves of a curve system.
* `Surface.IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet`: the curves of a curve
  system which cross the edges of an ideal triangulation transversally meet the edges in
  finitely many points.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- A smooth multicurve is swept out by a curve system: it is the union of the images of
finitely many smooth closed curves of period `1` which form a curve system. -/
theorem IsSmoothMulticurve.exists_isCurveSystem [T2Space S] {C : Set S}
    (hC : IsSmoothMulticurve C) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧ C = ⋃ i, range (γ i) := by
  obtain ⟨n, c, hc, hdisj, rfl⟩ := hC
  choose γ hsm hper hinj heq hint hrange using fun i => (hc i).1
  refine ⟨n, γ, ⟨hsm, hper, fun i t h0 => ?_, fun i j t t' h => ?_, hint⟩,
    iUnion_congr fun i => (hrange i).symm⟩
  · have h1 := hinj i t
    rw [h0] at h1
    exact one_ne_zero (α := ℝ) (h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, heq i t t' h⟩
    · have h1 : γ i t ∈ c i := hrange i ▸ mem_range_self t
      have h2 : γ i t ∈ c j := h ▸ hrange j ▸ mem_range_self t'
      exact (Set.disjoint_left.1 (hdisj hij) h1 h2).elim

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves of an edge-transverse curve system meet the edges of the ideal triangulation in
finitely many points. -/
theorem finite_iUnion_range_inter_iUnion_edgeSet {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i)) :
    ((⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e).Finite := by
  have := lam.finite_edges
  have hsub : (⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e ⊆
      ⋃ j, ⋃ e, γ j '' {τ ∈ Icc (0 : ℝ) 1 | γ j τ ∈ lam.edgeSet e} := by
    rintro _ ⟨hx, he⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨e, he⟩ := mem_iUnion.1 he
    have hfr : γ j (Int.fract t) = γ j t := by
      have h := (hγ.periodic j).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at h
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨e, Int.fract t,
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hfr ▸ he⟩, hfr⟩⟩
  refine (Set.finite_iUnion fun j => Set.finite_iUnion fun e => Set.Finite.image _ ?_).subset hsub
  exact Skein.finite_setOf_mem_of_isTransverseAtB (lam.isClosed_edgeSet e)
    (hγ.contMDiff j).continuous.continuousOn fun τ _ h => ht j τ e h

end IdealTriangulation

end Surface
