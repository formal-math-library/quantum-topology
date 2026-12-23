/-
The smooth collar of the boundary of a compact manifold with boundary.
-/
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# The smooth collar of the boundary of a compact manifold with boundary

The boundary of a compact smooth manifold over the half-space, with the restricted charts, has a
collar: an open embedding of `[0, ∞) × ∂M` that is a local diffeomorphism, is the inclusion on the
bottom and sends the positive levels to the interior.

## Main results

* `Manifold.exists_collar_boundary_halfSpace`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The boundary of a compact smooth manifold with boundary has a collar: with the restricted
charts on the boundary, there is an open embedding `c` of `[0, ∞) × ∂M` into `M` that is a local
diffeomorphism, with `c (0, x) = x` and `c (t, x)` interior for `t > 0`. -/
theorem exists_collar_boundary_halfSpace :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
      BoundaryChart.boundaryChartedSpace (m + 1) M
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Topology.IsOpenEmbedding c ∧
      (∀ x, c (halfLineMk 0, x) = x) ∧
      ∀ t x, 0 < halfLineCoord t → (𝓡∂ (m + 1)).IsInteriorPoint (c (t, x)) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace (m + 1) M
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.isManifold_boundary (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c₀, hs₀, h0, -, hbij₀, -⟩ :=
    exists_contMDiff_bijective_mfderiv_boundary (n := m + 1) (M := M) cs hcs
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ := hs₀
  have hbij : ∀ x, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀ (halfLineMk 0, x)) := hbij₀
  have hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞
      (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) :=
    BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  have hjd : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) x) := fun x => by
    have hι : HasMFDerivAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
        (fun y : (𝓡∂ (m + 1)).boundary M => (halfLineMk 0, y)) x _ :=
      (hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓡∂ 1) (halfLineMk 0) x).prodMk
        (hasMFDerivAt_id (I := 𝓡 m) x)
    have hcomp := ((hs _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hι
    rw [show c₀ ∘ (fun y => (halfLineMk 0, y)) = (Subtype.val : _ → M) from funext h0] at hcomp
    intro v w hvw
    rw [hcomp.mfderiv] at hvw
    exact congrArg Prod.snd ((hbij x).1 hvw)
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding (m := m) hj Subtype.val_injective
    (fun x => x.2) hjd
  refine ⟨c, hc, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous
    hci hc.isOpenMap, hc0, fun t x ht => ?_⟩
  by_contra h
  rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h
  have h2 : halfLineMk 0 = t := congrArg Prod.fst (hci (hc0 ⟨c (t, x), h⟩))
  rw [← h2, halfLineCoord_mk_of_nonneg le_rfl] at ht
  exact lt_irrefl _ ht

end Manifold
