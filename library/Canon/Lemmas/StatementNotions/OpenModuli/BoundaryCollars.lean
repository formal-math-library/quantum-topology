/-
Collars of the boundary circles of a compact oriented surface.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Collars of the boundary circles

The boundary of a compact oriented surface is a finite disjoint union of circles, and these have
disjoint collars `[0, ∞) × S¹`.

## Main results

* `StatementNotions.OpenModuli.exists_circle_collars`.
-/

open Set Function Topology Manifold TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [T2Space S] in
/-- A compact surface has finitely many boundary components. -/
theorem finite_connectedComponents_boundary :
    Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  exact finite_of_compact_of_discrete

/-- **Collars of the boundary circles.** -/
theorem exists_circle_collars (o : Orientation (𝓡∂ 2) S) :
    ∃ c : ConnectedComponents ((𝓡∂ 2).boundary S) → EuclideanHalfSpace 1 × Circle → S,
      (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c i)) ∧ (∀ i, Injective (c i)) ∧
      Pairwise (Disjoint on fun i => range (c i)) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, ∃ i y, c i (halfLineMk 0, y) = x := by
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨C, hC, hCinj, hC0, -, -⟩ := exists_collar_boundary (F := S)
  obtain ⟨oM, -⟩ := exists_orientation_boundary_of_sign
    (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S) o
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation)
    (((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation)
  let U : ConnectedComponents ((𝓡∂ 2).boundary S) → Opens ((𝓡∂ 2).boundary S) := fun i =>
    ⟨connectedComponent (Quot.out i), isOpen_connectedComponent⟩
  have hU : ∀ i x, x ∈ U i ↔ (x : ConnectedComponents ((𝓡∂ 2).boundary S)) = i := fun i x => by
    have h1 : ((Quot.out i : (𝓡∂ 2).boundary S) : ConnectedComponents ((𝓡∂ 2).boundary S)) = i :=
      Quot.out_eq i
    conv_rhs => rw [← h1, ConnectedComponents.coe_eq_coe']
    rfl
  have : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ i, ConnectedSpace (U i) := fun i =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose φ hφ using fun i =>
    exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin (oM.restrictOpens (U i))
  have hval : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞
      fun y => (φ i y : (𝓡∂ 2).boundary S) := fun i y =>
    IsLocalDiffeomorphAt.comp _ _ ((φ i).isLocalDiffeomorph y)
      (isLocalDiffeomorph_subtype_val (U i) (φ i y))
  refine ⟨fun i z => C (z.1, φ i z.2), fun i z => ?_, fun i z z' h => ?_, fun i j hij => ?_,
    fun x hx => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (f := fun z : EuclideanHalfSpace 1 × Circle =>
      ((z.1, (φ i z.2 : (𝓡∂ 2).boundary S)) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S)) _ _
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap (hval i)) z)
      (hC _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hCinj h)
    exact Prod.ext h1 ((φ i).injective (Subtype.ext h2))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj (hCinj h)
    exact hij (((hU i _).1 (φ i z.2).2).symm.trans ((congrArg _ h2.symm).trans
      ((hU j _).1 (φ j z'.2).2)))
  · set i : ConnectedComponents ((𝓡∂ 2).boundary S) := ((⟨x, hx⟩ : (𝓡∂ 2).boundary S) :)
    refine ⟨i, (φ i).symm ⟨⟨x, hx⟩, (hU i _).2 rfl⟩, ?_⟩
    change C (halfLineMk 0, (φ i ((φ i).symm _) : (𝓡∂ 2).boundary S)) = x
    rw [(φ i).apply_symm_apply]
    exact hC0 ⟨x, hx⟩

end StatementNotions.OpenModuli
