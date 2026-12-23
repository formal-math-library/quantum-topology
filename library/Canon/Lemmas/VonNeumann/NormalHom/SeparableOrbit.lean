import Canon.Lemmas.VonNeumann.NormalMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Orbits of normal maps of a separably acting algebra

The unit ball of a von Neumann algebra on a separable Hilbert space is separable for the weak
operator topology, and a weak limit of vectors lies in their closed span. So a normal linear map
of such an algebra takes every vector into a separable set, on whatever space it acts.

## Main results

* `VonNeumannAlgebra.exists_countable_toWOT_dense`: a countable weakly dense part of the ball.
* `VonNeumannAlgebra.IsNormalMap.isSeparable_range_apply`: orbits are separable.
-/

universe u

open Filter Topology TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- On a separable space the unit ball of an algebra has a countable subset from which every
element of the ball is reached by a weakly convergent sequence. -/
theorem exists_countable_toWOT_dense [SeparableSpace H] (M : VonNeumannAlgebra H) :
    ∃ D : Set M.toStarSubalgebra, D.Countable ∧ (∀ d ∈ D, ‖(d : H →L[ℂ] H)‖ ≤ 1) ∧
      ∀ x : M.toStarSubalgebra, ‖(x : H →L[ℂ] H)‖ ≤ 1 → ∃ d : ℕ → M.toStarSubalgebra,
        (∀ n, d n ∈ D) ∧ Tendsto (fun n => toWOT (d n)) atTop (𝓝 (toWOT x)) := by
  let e : ℕ → H := denseSeq H
  let Φ : M.toStarSubalgebra → ℕ × ℕ → ℂ := fun x p => ⟪e p.1, (x : H →L[ℂ] H) (e p.2)⟫_ℂ
  let S : Set M.toStarSubalgebra := {x | ‖(x : H →L[ℂ] H)‖ ≤ 1}
  obtain ⟨c, hcS, hc, hdense⟩ :=
    (IsSeparable.of_separableSpace (Φ '' S)).exists_countable_dense_subset
  choose g hgS hg using fun z (hz : z ∈ c) => hcS hz
  have : Countable c := hc.to_subtype
  refine ⟨Set.range fun z : c => g z.1 z.2, Set.countable_range _,
    fun _ ⟨z, hz⟩ => hz ▸ hgS z.1 z.2, fun x hx => ?_⟩
  obtain ⟨z, hzc, hz⟩ := mem_closure_iff_seq_limit.1 (hdense ⟨x, hx, rfl⟩)
  refine ⟨fun n => g (z n) (hzc n), fun n => ⟨⟨z n, hzc n⟩, rfl⟩, ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  show Tendsto (fun n => ⟪w, (g (z n) (hzc n) : H →L[ℂ] H) v⟫_ℂ) atTop
    (𝓝 ⟪w, (x : H →L[ℂ] H) v⟫_ℂ)
  have hcoord : ∀ i j, Tendsto (fun n => ⟪e i, (g (z n) (hzc n) : H →L[ℂ] H) (e j)⟫_ℂ) atTop
      (𝓝 ⟪e i, (x : H →L[ℂ] H) (e j)⟫_ℂ) := fun i j =>
    ((tendsto_pi_nhds.1 hz (i, j)).congr fun n => (congrFun (hg (z n) (hzc n)) (i, j)).symm)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := min 1 (ε / (4 * (‖v‖ + ‖w‖ + 2))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq H).exists_dist_lt w hδ0
  obtain ⟨j, hj⟩ := (denseRange_denseSeq H).exists_dist_lt v hδ0
  filter_upwards [Metric.tendsto_nhds.1 (hcoord i j) (ε / 4) (by positivity)] with n hn
  have key : ∀ T : H →L[ℂ] H, ‖T‖ ≤ 1 →
      dist ⟪w, T v⟫_ℂ ⟪e i, T (e j)⟫_ℂ ≤ ε / 4 := by
    intro T hT
    have hT' : ∀ u, ‖T u‖ ≤ ‖u‖ := fun u =>
      (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hT)
    have hej : ‖T (e j)‖ ≤ ‖v‖ + 1 := by
      refine (hT' _).trans ?_
      have h := norm_le_norm_add_norm_sub' (e j) v
      rw [← dist_eq_norm, dist_comm] at h
      linarith [hj.le.trans (min_le_left _ _ : δ ≤ 1)]
    rw [dist_eq_norm, show ⟪w, T v⟫_ℂ - ⟪e i, T (e j)⟫_ℂ =
      ⟪w, T (v - e j)⟫_ℂ + ⟪w - e i, T (e j)⟫_ℂ by
        rw [map_sub, inner_sub_right, inner_sub_left]; ring]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖⟪w, T (v - e j)⟫_ℂ‖ ≤ ‖w‖ * δ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))
      refine (hT' _).trans ?_
      rw [← dist_eq_norm]
      exact hj.le
    have h2 : ‖⟪w - e i, T (e j)⟫_ℂ‖ ≤ δ * (‖v‖ + 1) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hej (norm_nonneg _) hδ0.le)
      rw [← dist_eq_norm]
      exact hi.le
    have h3 : δ * (4 * (‖v‖ + ‖w‖ + 2)) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [hδ0, norm_nonneg v, norm_nonneg w]
  calc dist ⟪w, (g (z n) (hzc n) : H →L[ℂ] H) v⟫_ℂ ⟪w, (x : H →L[ℂ] H) v⟫_ℂ
      ≤ dist ⟪w, (g (z n) (hzc n) : H →L[ℂ] H) v⟫_ℂ
            ⟪e i, (g (z n) (hzc n) : H →L[ℂ] H) (e j)⟫_ℂ +
          dist ⟪e i, (g (z n) (hzc n) : H →L[ℂ] H) (e j)⟫_ℂ ⟪e i, (x : H →L[ℂ] H) (e j)⟫_ℂ +
          dist ⟪e i, (x : H →L[ℂ] H) (e j)⟫_ℂ ⟪w, (x : H →L[ℂ] H) v⟫_ℂ := dist_triangle4 _ _ _ _
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        gcongr
        · exact key _ (hgS _ _)
        · exact dist_comm ⟪w, _⟫_ℂ _ ▸ key _ hx
    _ < ε := by linarith

/-- A normal linear map of an algebra on a separable space takes each vector into a separable
set. -/
theorem IsNormalMap.isSeparable_range_apply [SeparableSpace H] {M : VonNeumannAlgebra H}
    (σ : M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K)) (hσ : IsNormalMap fun x => σ x) (v : K) :
    IsSeparable (Set.range fun x => σ x v) := by
  obtain ⟨D, hD, hD1, hlim⟩ := exists_countable_toWOT_dense M
  set V := (Submodule.span ℂ ((fun d => σ d v) '' D)).topologicalClosure with hV
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine IsSeparable.mono (s := (V : Set K)) ?_ ?_
  · rw [hV, Submodule.topologicalClosure_coe, isSeparable_closure]
    exact (hD.image _).isSeparable.span
  rintro _ ⟨x, rfl⟩
  suffices h : ∀ y : M.toStarSubalgebra, ‖(y : H →L[ℂ] H)‖ ≤ 1 → σ y v ∈ V by
    obtain ⟨c, hc, hc1, -⟩ := exists_scale 0 x
    have h1 := V.smul_mem c⁻¹ (h (c • x) hc1)
    rwa [map_smul, smul_apply, inv_smul_smul₀ hc] at h1
  intro y hy
  obtain ⟨d, hdD, hd⟩ := hlim y hy
  rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro η hη
  refine tendsto_nhds_unique (IsNormalMap.tendsto σ hσ
    (Eventually.of_forall fun n => hD1 _ (hdD n)) hd v η) ?_
  have h0 : ∀ n, ⟪η, σ (d n) v⟫_ℂ = 0 := fun n =>
    Submodule.inner_left_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (Submodule.subset_span
        (Set.mem_image_of_mem (fun z => σ z v) (hdD n)))) hη
  simp only [h0, tendsto_const_nhds]

end VonNeumannAlgebra
