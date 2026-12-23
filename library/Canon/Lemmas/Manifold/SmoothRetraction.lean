/-
Closed manifolds as smooth retracts of open sets of Euclidean spaces.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract

/-!
# Smooth retractions onto closed manifolds

A nonempty compact Hausdorff manifold with model `ℝⁿ` embeds in a Euclidean space, and the map to
a nearest point of the image is smooth on an open set around it and left inverse to the
embedding.  No orientation is needed.

## Main results

* `Manifold.exists_smooth_retraction_of_embedding`: the retraction onto an embedded manifold.
* `Manifold.exists_smooth_retraction`: the embedding and the retraction.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- An embedded nonempty compact manifold of a Euclidean space is a smooth retract of an open
set around it. -/
theorem exists_smooth_retraction_of_embedding {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [T2Space M] [Nonempty M] {ι : M → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 n) (𝓡 N) ∞ ι) (hinj : Function.Injective ι)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 n) (𝓡 N) ι y)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M),
      IsOpen U ∧ ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U ∧ (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
  have hmin : ∀ x, ∃ y, ∀ y', ‖x - ι y‖ ≤ ‖x - ι y'‖ := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y => ‖x - ι y‖) (continuous_const.sub hι.continuous).norm.continuousOn
    exact ⟨y, fun y' => hy (mem_univ y')⟩
  choose r hr using hmin
  have hloc : ∀ y₀, ∀ᶠ x in 𝓝 (ι y₀), ContMDiffAt (𝓡 N) (𝓡 n) ∞ r x := by
    intro y₀
    have hT : IsOpen (extChartAt (𝓡 n) y₀).target := isOpen_extChartAt_target y₀
    have hu₀ := mem_extChartAt_target (I := 𝓡 n) y₀
    have hφ : ContDiffOn ℝ ∞ (ι ∘ (extChartAt (𝓡 n) y₀).symm) (extChartAt (𝓡 n) y₀).target :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
    have hA : Function.Injective
        (fderiv ℝ (ι ∘ (extChartAt (𝓡 n) y₀).symm) (extChartAt (𝓡 n) y₀ y₀)) := by
      have h := hd y₀
      rw [(hι.mdifferentiableAt (by simp)).mfderiv] at h
      simp [writtenInExtChartAt, chartAt_self_eq] at h
      exact h
    obtain ⟨V, C, hV, hC, hy₀V, hy₀C, hCT, σ, hσ⟩ :=
      BordismConstruction.NearestPoint.analytic _ _ hT _ hu₀ hφ hA
    obtain ⟨δ, hδ, hnear⟩ := BordismConstruction.NearestPoint.near ι hι.continuous
      hinj y₀
      _ ((continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) hC)
      ⟨mem_extChartAt_source y₀, hy₀C⟩
    have hgood : ∀ x ∈ V ∩ Metric.ball (ι y₀) δ,
        r x = (extChartAt (𝓡 n) y₀).symm (σ x) ∧ ContDiffAt ℝ ∞ σ x ∧
          σ x ∈ (extChartAt (𝓡 n) y₀).target := by
      intro x hx
      obtain ⟨hs, hC'⟩ := hnear x hx.2 (r x) (hr x)
      obtain ⟨h1, h2⟩ := hσ x hx.1 _ hC'
        (BordismConstruction.NearestPoint.grad_eq_zero _ _ hT x _ (hCT hC')
          ((hφ.contDiffAt (hT.mem_nhds (hCT hC'))).differentiableAt (by simp)) fun v _ => by
            simp only [Function.comp_apply, (extChartAt (𝓡 n) y₀).left_inv hs]
            exact hr x _)
      rw [h1, (extChartAt (𝓡 n) y₀).left_inv hs]
      exact ⟨rfl, h2, hCT hC'⟩
    have hnhds : V ∩ Metric.ball (ι y₀) δ ∈ 𝓝 (ι y₀) := by
      refine (hV.inter Metric.isOpen_ball).mem_nhds ⟨?_, Metric.mem_ball_self hδ⟩
      simpa using hy₀V
    filter_upwards [hnhds] with x hx
    obtain ⟨-, hσx, hσT⟩ := hgood x hx
    refine (((contMDiffOn_extChartAt_symm y₀).contMDiffAt (hT.mem_nhds hσT)).comp x
      hσx.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hV.inter Metric.isOpen_ball).mem_nhds hx] with z hz
    exact (hgood z hz).1
  refine ⟨interior {x | ContMDiffAt (𝓡 N) (𝓡 n) ∞ r x}, r, isOpen_interior,
    fun x hx => (interior_subset hx : _).contMDiffWithinAt,
    fun y => mem_interior_iff_mem_nhds.2 (hloc y), fun y => hinj ?_⟩
  have h := hr (ι y) y
  rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at h

/-- A nonempty compact Hausdorff manifold with model `ℝⁿ` is a smooth retract of an open subset
of a Euclidean space. -/
theorem exists_smooth_retraction {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [T2Space M] [Nonempty M] :
    ∃ (N : ℕ) (ι : M → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → M), ContMDiff (𝓡 n) (𝓡 N) ∞ ι ∧ IsOpen U ∧
        ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U ∧ (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
  obtain ⟨N, ι, hι, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, r, hU, hr, hmem, hinv⟩ := exists_smooth_retraction_of_embedding hι hemb.injective hd
  exact ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩

end Manifold
