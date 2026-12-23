/-
The surface of a balanced diagram is not empty when there is a suture.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Sutured.Diagram

/-!
# The surface of a balanced diagram is not empty

The height of a balanced diagram is `1` above a suture and `-1` below it.  As the interior of the
manifold is dense and near every boundary point connected, the height vanishes somewhere in the
interior, that is, on the surface.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Every point has a neighbourhood whose interior points form a connected set. -/
theorem exists_nhds_isPreconnected_inter_interior (p : M) :
    ∃ W ∈ 𝓝 p, IsPreconnected (W ∩ (𝓡∂ 3).interior M) := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) p)
  set B := Metric.ball (extChartAt (𝓡∂ 3) p p) ε
  set O := B ∩ interior (range (𝓡∂ 3))
  have hO : O ⊆ (extChartAt (𝓡∂ 3) p).target := fun z hz => hb ⟨hz.1, interior_subset hz.2⟩
  have hsrc : ∀ q, q ∈ (extChartAt (𝓡∂ 3) p).source ↔
      q ∈ (chartAt (EuclideanHalfSpace 3) p).source := fun q => by rw [extChartAt_source]
  refine ⟨(extChartAt (𝓡∂ 3) p).source ∩ extChartAt (𝓡∂ 3) p ⁻¹' B,
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_⟩
  have hconv : Convex ℝ O := (convex_ball _ _).inter (𝓡∂ 3).convex_range.interior
  have he : ((extChartAt (𝓡∂ 3) p).source ∩ extChartAt (𝓡∂ 3) p ⁻¹' B) ∩ (𝓡∂ 3).interior M =
      (extChartAt (𝓡∂ 3) p).symm '' O := by
    ext q
    constructor
    · rintro ⟨⟨hq, hqB⟩, hqi⟩
      refine ⟨extChartAt (𝓡∂ 3) p q, ⟨hqB, ?_⟩, (extChartAt (𝓡∂ 3) p).left_inv hq⟩
      exact interior_mono (((chartAt _ p).extend_target_subset_range))
        (((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ p) ((hsrc q).1 hq)).1 hqi)
    · rintro ⟨z, hz, rfl⟩
      have hq := (extChartAt (𝓡∂ 3) p).map_target (hO hz)
      have hr : extChartAt (𝓡∂ 3) p ((extChartAt (𝓡∂ 3) p).symm z) = z :=
        (extChartAt (𝓡∂ 3) p).right_inv (hO hz)
      refine ⟨⟨hq, by rw [mem_preimage, hr]; exact hz.1⟩, ?_⟩
      refine ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ p) ((hsrc _).1 hq)).2 ?_
      rw [show (chartAt _ p).extend (𝓡∂ 3) ((extChartAt (𝓡∂ 3) p).symm z) = z from hr]
      exact interior_maximal hO (Metric.isOpen_ball.inter isOpen_interior) hz
  rw [he]
  exact hconv.isPreconnected.image _ ((continuousOn_extChartAt_symm p).mono hO)

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A balanced diagram of a sutured manifold with a suture has a non-empty surface. -/
theorem nonempty_surface_of_numAnnuli_pos (hγ : 0 < γ.numAnnuli) (D : BalancedDiagram γ) :
    Nonempty D.Surface := by
  by_contra hne
  have hf : Continuous D.height := D.isGradientLike.2.1.continuous
  have h0 : ∀ q ∈ (𝓡∂ 3).interior M, D.height q ≠ 0 := fun q hq e => by
    obtain ⟨x, -⟩ := D.range_inclusion.symm.subset (show q ∈ {q | _ ∧ _} from ⟨hq, e⟩)
    exact hne ⟨x⟩
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set P := closure ((𝓡∂ 3).interior M ∩ {q | 0 < D.height q})
  set N := closure ((𝓡∂ 3).interior M ∩ {q | D.height q < 0})
  have hPN : ∀ q : M, q ∈ P ∪ N := fun q => by
    rw [show P ∪ N = closure _ from closure_union.symm]
    refine closure_mono (fun r hr => ?_) ((𝓡∂ 3).dense_interior q)
    exact (lt_or_gt_of_ne (h0 r hr)).symm.imp (fun h => ⟨hr, h⟩) (fun h => ⟨hr, h⟩)
  have hdis : ∀ q, q ∈ P → q ∈ N → False := fun q hP hN => by
    obtain ⟨W, hW, hWc⟩ := exists_nhds_isPreconnected_inter_interior q
    obtain ⟨a, haW, hai, ha⟩ := mem_closure_iff_nhds.1 hP W hW
    obtain ⟨b, hbW, hbi, hb⟩ := mem_closure_iff_nhds.1 hN W hW
    obtain ⟨r, hr, hr0⟩ := hWc.intermediate_value ⟨hbW, hbi⟩ ⟨haW, hai⟩ hf.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hb.le, ha.le⟩)
    exact h0 r hr.2 hr0
  set i : Fin γ.numAnnuli := ⟨0, hγ⟩
  set c : ℝ → M := fun t => γ.collar i (1, t)
  have hc : Continuous c :=
    (γ.collar i).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : D.height (c 2) = 1 :=
    D.isGradientLike.2.2.2.2.2.2.1.2.2.1 _ ((γ.mem_rPlus_iff i (1, 2)).2 (by norm_num))
  have h2 : D.height (c (-2)) = -1 :=
    D.isGradientLike.2.2.2.2.2.2.1.2.1 _ ((γ.mem_rMinus_iff i (1, -2)).2 (by norm_num))
  have hle : ∀ q ∈ P, 0 ≤ D.height q := fun q hq =>
    closure_minimal (fun r hr => show (0 : ℝ) ≤ D.height r from le_of_lt hr.2)
      (isClosed_le continuous_const hf) hq
  have hge : ∀ q ∈ N, D.height q ≤ 0 := fun q hq =>
    closure_minimal (fun r hr => show D.height r ≤ 0 from le_of_lt hr.2)
      (isClosed_le hf continuous_const) hq
  obtain ⟨q, -, hqP, hqN⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hc) P N
    isClosed_closure isClosed_closure (fun q _ => hPN q)
    ⟨c 2, mem_range_self _, (hPN _).resolve_right fun h => by linarith [hge _ h]⟩
    ⟨c (-2), mem_range_self _, (hPN _).resolve_left fun h => by linarith [hle _ h]⟩
  exact hdis q hqP hqN

end Sutured.BalancedDiagram
