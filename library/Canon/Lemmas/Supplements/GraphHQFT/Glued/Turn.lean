/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SurfaceTiles

/-!
# Turning the tiles of a surface through small ones

Two families of disjoint tiles of a surface, with the same middles, signs and tangent directions,
are matched by an isotopy.  Here it shrinks the tiles first, so that half-way they are in a given
neighbourhood of their middles.

## Main results

* `Supplements.GraphHQFT.exists_isotopy_through`: the isotopy.
-/

open Set Function Filter Topology Clasper Manifold HQFT
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheorems.GraphHQFT (IsTile unitTile planeOrientation)
open FurtherTheorems.GraphHQFT.Thickening (KeepsRay exists_isotopy_isTile)

/-- Shrinking the plane towards the middle of the unit tile. -/
def shrinkTile (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2, 0) + r • (q - (1 / 2, 0))

theorem shrinkTile_middle (r : ℝ) : shrinkTile r (1 / 2, 0) = (1 / 2, 0) := by
  simp [shrinkTile]

theorem hasFDerivAt_shrinkTile (r : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (shrinkTile r) (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
  (((hasFDerivAt_id q).sub_const _).const_smul r).const_add _

theorem contDiff_shrinkTile (r : ℝ) : ContDiff ℝ ∞ (shrinkTile r) := by
  unfold shrinkTile
  fun_prop

theorem mapsTo_shrinkTile {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    MapsTo (shrinkTile r) unitTile unitTile := by
  intro q hq
  have h : (1 - r) • ((1 / 2, 0) : ℝ × ℝ) + r • q ∈ unitTile :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      ⟨by norm_num, by norm_num⟩ hq (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel _ _)
  convert h using 1
  unfold shrinkTile
  module

variable {M : PointedClosedManifold.{0} 2}

/-- A tile that is shrunk towards its middle is one. -/
theorem isTile_comp_shrinkTile {ε : Bool} {T : ℝ × ℝ → M.M} (hT : IsTile M ε T) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) : IsTile M ε (T ∘ shrinkTile r) := by
  obtain ⟨U, hU, hTU, hs, hi, ho⟩ := hT
  refine ⟨shrinkTile r ⁻¹' U, hU.preimage (contDiff_shrinkTile r).continuous,
    fun q hq => hTU (mapsTo_shrinkTile hr hq),
    hs.comp (contDiff_shrinkTile r).contMDiff.contMDiffOn fun _ h => h, fun p hp q hq h => ?_,
    fun q hq => ?_⟩
  · simpa [shrinkTile, hr.1.ne'] using hi hp hq h
  · refine Orientation.PreservesAt.comp (ho _ hq) (Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
      (hasFDerivAt_shrinkTile r q).differentiableAt.mdifferentiableAt
    rw [(hasFDerivAt_shrinkTile r q).fderiv]
    have : 0 < r ^ 2 := by have := hr.1; positivity
    simpa [ContinuousLinearMap.det] using this

variable {ι : Type*} [Finite ι] {σ : ι → Bool} {T T' : ι → ℝ × ℝ → M.M}

/-- **Families of disjoint tiles** with the same middles, signs and tangent directions `d` are
matched by an isotopy of the surface that keeps the middles with their directions.  Half-way it
carries the tiles into a given neighbourhood `O` of the middles. -/
theorem exists_isotopy_through (hT : ∀ j, IsTile M (σ j) (T j)) (hT' : ∀ j, IsTile M (σ j) (T' j))
    (hm : ∀ j, T j (1 / 2, 0) = T' j (1 / 2, 0)) {d : ι → EuclideanSpace ℝ (Fin 2)}
    (hd₀ : ∀ j, d j ≠ 0)
    (hv : ∀ j, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0) ((0, 1) : ℝ × ℝ)) (d j))
    (hv' : ∀ j, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T' j) (1 / 2, 0) ((0, 1) : ℝ × ℝ)) (d j))
    (hd : Pairwise fun i j => Disjoint (T i '' unitTile) (T j '' unitTile))
    (hd' : Pairwise fun i j => Disjoint (T' i '' unitTile) (T' j '' unitTile)) {O : Set M.M}
    (hO : IsOpen O) (hTO : ∀ j, T j (1 / 2, 0) ∈ O) :
    ∃ Ψ : SupportedIsotopy (𝓡 2) M.M, (∀ t ≤ 1 / 8, ∀ m, Ψ.toFun t m = m) ∧
      (∀ j, ∀ᶠ q in 𝓝ˢ unitTile, (∀ t ∈ Icc (3 / 8) (5 / 8), Ψ.toFun t (T j q) ∈ O) ∧
        ∀ t ≥ 7 / 8, Ψ.toFun t (T j q) = T' j q) ∧
      ∀ j t, KeepsRay (𝓡 2) (Ψ.toFun t) (T j (1 / 2, 0)) (d j) := by
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  have hTd : ∀ j, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0) := fun j => by
    obtain ⟨U, hU, hTU, hs, -⟩ := hT j
    exact (hs.contMDiffAt (hU.mem_nhds (hTU hc))).mdifferentiableAt (by simp)
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ q : ℝ × ℝ, dist q (1 / 2, 0) < ε → ∀ j, T j q ∈ O :=
    Metric.eventually_nhds_iff.1 <| eventually_all.2 fun j =>
      (hTd j).continuousAt.eventually_mem (hO.mem_nhds (hTO j))
  have hr : min 1 (ε / 2) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  set r : ℝ := min 1 (ε / 2)
  have hrO : ∀ j, ∀ᶠ q in 𝓝ˢ unitTile, T j (shrinkTile r q) ∈ O := fun j => by
    refine mem_of_superset ((isOpen_lt ((contDiff_shrinkTile r).continuous.dist continuous_const)
      continuous_const).mem_nhdsSet.2 fun q hq => ?_) fun q hq => hεO _ hq j
    have h : dist q (1 / 2, 0) ≤ 1 := max_le (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
      (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    calc dist (shrinkTile r q) (1 / 2, 0) = r * dist q (1 / 2, 0) := by
          rw [shrinkTile, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le,
            dist_eq_norm]
      _ ≤ ε / 2 * 1 := by gcongr; exact min_le_right _ _
      _ < ε := by linarith
  have hS := fun j => isTile_comp_shrinkTile (hT j) hr
  have hSm : ∀ j, (T j ∘ shrinkTile r) (1 / 2, 0) = T j (1 / 2, 0) := fun j =>
    congrArg (T j) (shrinkTile_middle r)
  have hSv : ∀ j, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j ∘ shrinkTile r) (1 / 2, 0) ((0, 1) : ℝ × ℝ)) (d j) :=
    fun j => by
      let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0)
      have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j ∘ shrinkTile r) (1 / 2, 0)
          (A.comp (r • ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
        HasMFDerivAt.comp _ (by rw [shrinkTile_middle]; exact (hTd j).hasMFDerivAt)
          (hasFDerivAt_shrinkTile r _).hasMFDerivAt
      have h' : SameRay ℝ (r • A (0, 1)) (d j) := (hv j).pos_smul_left hr.1
      rw [← map_smul] at h'
      rw [h.mfderiv]
      exact h'
  have hSi : ∀ j, (T j ∘ shrinkTile r) '' unitTile ⊆ T j '' unitTile := fun j => by
    rw [image_comp]
    exact image_mono (mapsTo_shrinkTile hr).image_subset
  have hSd : Pairwise fun i j =>
      Disjoint ((T i ∘ shrinkTile r) '' unitTile) ((T j ∘ shrinkTile r) '' unitTile) :=
    fun i j hij => (hd hij).mono (hSi i) (hSi j)
  obtain ⟨ψ, hψ, hψd, -⟩ := exists_isotopy_isTile hT hS (fun j => (hSm j).symm) hd₀ hv hSv hd hSd
    isClosed_empty (fun _ => disjoint_empty _) fun _ => disjoint_empty _
  obtain ⟨φ, hφ, hφd, -⟩ := exists_isotopy_isTile hS hT' (fun j => (hSm j).trans (hm j)) hd₀ hSv hv'
    hSd hd' isClosed_empty (fun _ => disjoint_empty _) fun _ => disjoint_empty _
  have hs : ∀ a : ℝ, ContDiff ℝ ∞ fun t => Real.smoothTransition (4 * t - a) := fun a =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨(ψ.reparam (hs (1 / 2)) (Real.smoothTransition.zero_of_nonpos (by norm_num))).trans
    (φ.reparam (hs (5 / 2)) (Real.smoothTransition.zero_of_nonpos (by norm_num))),
    fun t ht m => ?_, fun j => ?_, fun j t => ?_⟩
  · simp only [SupportedIsotopy.trans_toFun, SupportedIsotopy.reparam_toFun]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), ψ.map_zero, φ.map_zero]
  · filter_upwards [hψ j, hφ j, hrO j] with q h₁ h₂ h₃
    simp only [SupportedIsotopy.trans_toFun, SupportedIsotopy.reparam_toFun]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * t - 5 / 2) (by linarith [ht.2]),
        Real.smoothTransition.one_of_one_le (by linarith [ht.1]), φ.map_zero, h₁]
      exact h₃
    · rw [Real.smoothTransition.one_of_one_le (x := 4 * t - 5 / 2) (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), h₁, h₂]
  · exact (hSm j ▸ hφd j _).comp (hψd j _)

end Supplements.GraphHQFT

end
