/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Manifold.CollarPaths
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Topology.ClosedCurves
import Canon.Surface.StandardGenerators

/-!
# A neighbourhood of the boundary of a surface

The boundary of a compact surface has a neighbourhood with one component for each boundary circle,
where every loop runs round the circle a number of times.

## Main results

* `FundamentalGroup.mem_zpowers_of_forall_mem_range`: the loops in a simple closed curve.
* `Surface.exists_boundaryNeighbourhood`: the neighbourhood of the boundary.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- A loop in a simple closed curve is homotopic to a power of the curve. -/
theorem FundamentalGroup.mem_zpowers_of_forall_mem_range {X : Type*} [TopologicalSpace X]
    [T2Space X] {γ : ℝ → X} (hγ : Continuous γ) (hp : Periodic γ 1) (hi : InjOn γ (Ico 0 1))
    {l : Path (γ 0) (γ 0)} (hl : ∀ t : unitInterval, l t = γ t) {p : Path (γ 0) (γ 0)}
    (hpr : ∀ t, p t ∈ range γ) :
    fromPath (Path.Homotopic.Quotient.mk p) ∈
      Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk l)) := by
  let L : C(UnitAddCircle, X) := ⟨hp.lift, hγ.quotient_liftOn' _⟩
  have hL : IsClosedEmbedding L := L.continuous.isClosedEmbedding (hp.injective_lift hi)
  have hmem : ∀ t, p t ∈ range L := fun t => by
    obtain ⟨s, hs⟩ := hpr t
    exact ⟨s, hs⟩
  let p' : Path ((0 : ℝ) : UnitAddCircle) (0 : ℝ) :=
    { toFun := fun t => hL.isEmbedding.toHomeomorph.symm ⟨p t, hmem t⟩
      continuous_toFun := hL.isEmbedding.toHomeomorph.symm.continuous.comp
        (p.continuous.subtype_mk hmem)
      source' := (Homeomorph.symm_apply_eq _).2 (Subtype.ext p.source)
      target' := (Homeomorph.symm_apply_eq _).2 (Subtype.ext p.target) }
  refine mem_zpowers_of_lift L (AddCircle.loop 1 0 1) (fun a => ?_) l (fun t => ?_) p p' fun t =>
    congrArg Subtype.val (hL.isEmbedding.toHomeomorph.apply_symm_apply ⟨p t, hmem t⟩)
  · refine ⟨(AddCircle.fundamentalGroupEquiv 1 _ a).toAdd,
      (AddCircle.fundamentalGroupEquiv 1 _).injective ?_⟩
    beta_reduce
    rw [map_zpow, AddCircle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  · rw [hl]
    show γ (0 + ((1 : ℤ) : ℝ) * t * 1) = γ t
    rw [Int.cast_one, one_mul, mul_one, zero_add]

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {r : ℕ} {γ : Fin r → ℝ → S}

/-- **A neighbourhood of the boundary.**  The boundary of a compact surface has an open
neighbourhood where every point is joined to exactly one boundary circle, and every loop is
homotopic to a power of that circle. -/
theorem exists_boundaryNeighbourhood [CompactSpace S] [T2Space S]
    (hγ : ∀ j, IsPositiveBoundaryCircle o (γ j))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hU : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S) :
    ∃ N, IsOpen N ∧ (𝓡∂ 2).boundary S ⊆ N ∧ (∀ y ∈ N, ∃! j, JoinedIn N (γ j 0) y) ∧
      ∀ j (l : Path (γ j 0) (γ j 0)), (∀ t : unitInterval, l t = γ j t) →
        ∀ p : Path (γ j 0) (γ j 0), (∀ t, p t ∈ N) →
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈
            Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  obtain ⟨c, hc, hinj, h0, -⟩ := Manifold.exists_collar_boundary (F := S)
  have hce : IsOpenEmbedding c := hc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  -- paths between boundary points slide to the boundary
  have hslide : ∀ {i j} (p : Path (γ i 0) (γ j 0)), (∀ t, p t ∈ range c) →
      ∃ q : Path (γ i 0) (γ j 0), (∀ t, q t ∈ range (γ i)) ∧ p.Homotopic q := fun {i j} p hp => by
    obtain ⟨τ, ⟨F⟩⟩ := Manifold.exists_homotopic_bottom hce.isEmbedding
      (x := ⟨γ i 0, (hγ i).2.2.2.1⟩) (y := ⟨γ j 0, (hγ j).2.2.2.1⟩) (p.cast (h0 _) (h0 _)) hp
    exact ⟨τ.map continuous_subtype_val, fun t => (hγ i).2.2.2.2.1.ge
      ((isPreconnected_range (τ.map continuous_subtype_val).continuous).subset_connectedComponentIn
        ⟨0, Path.source _⟩ (range_subset_iff.2 fun t => (τ t).2) (mem_range_self t)),
      ⟨{ toFun := F
         continuous_toFun := F.continuous
         map_zero_left := F.apply_zero
         map_one_left := fun t => (F.apply_one t).trans (h0 _)
         prop' := F.prop' }⟩⟩
  refine ⟨range c, hce.isOpen_range, fun b hb => ⟨(Manifold.halfLineMk 0, ⟨b, hb⟩), h0 _⟩,
    fun y hy => ?_, fun j l hl p hp => ?_⟩
  · obtain ⟨⟨t, b⟩, rfl⟩ := hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.ge b.2)
    have hbN : range (γ j) ⊆ range c := fun z hz =>
      ⟨(Manifold.halfLineMk 0, ⟨z, hU.le (mem_iUnion_of_mem j hz)⟩), h0 _⟩
    have h1 : JoinedIn (range c) (γ j 0) b :=
      ((isPathConnected_range (hγ j).1.continuous).joinedIn _ (mem_range_self 0) _ hj).mono hbN
    have h2 : JoinedIn (range c) (b : S) (c (t, b)) := by
      have h : JoinedIn (range c) (c (Manifold.halfLineMk 0, b)) _ :=
        ⟨Manifold.collarSegment hce.continuous (Manifold.halfLineCoord t) b,
          fun s => mem_range_self _⟩
      rwa [h0, Manifold.halfLineMk_coord] at h
    refine ⟨j, h1.trans h2, fun i hi => ?_⟩
    obtain ⟨p, hp⟩ := hi.trans (h1.trans h2).symm
    obtain ⟨q, hq, -⟩ := hslide p hp
    by_contra hne
    exact disjoint_left.1 (hd hne) (q.target ▸ hq 1) (mem_range_self 0)
  · obtain ⟨q, hq, hpq⟩ := hslide p hp
    rw [Path.Homotopic.Quotient.eq.2 hpq]
    exact FundamentalGroup.mem_zpowers_of_forall_mem_range (hγ j).1.continuous (hγ j).2.1
      (hγ j).2.2.1 hl hq

end Surface
