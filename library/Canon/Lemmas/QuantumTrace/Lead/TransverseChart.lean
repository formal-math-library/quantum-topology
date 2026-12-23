/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Skein.ShearEmbedding

/-!
# Transversality to the boundary, read in a chart

An arc of a surface which ends on the boundary meets the boundary transversally there
(`Skein.IsTransverseEnd`) as soon as, in an orientation-preserving chart at the boundary, its
distance from the boundary line has a nonzero derivative at the end: the chart is a local
diffeomorphism at the boundary point, and the first coordinate of its local inverse is a function
whose zero set is the boundary.  So the images of the straight paths across the bigon under an
embedding of the bigon are transversal to the boundary at both ends, and so is the image of the
standard curve around a boundary puncture under a chart at the puncture.

## Main statements

* `Skein.IsOrientedHalfDisc.isTransverseEnd_of_coords`: transversality from the coordinates of
  the arc in a chart at the boundary.
* `Skein.Bigon.isTransverseEnd_comp_path`: the images of the straight paths across the bigon
  under an embedding of the bigon.
* `Skein.IsOrientedCorner.isTransverseEnd_arch`: the standard curve around a boundary puncture.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Transversality to the boundary at a parameter of `[0, 1]` only depends on the arc on
`[0, 1]`. -/
theorem IsTransverseEnd.congr {γ γ' : ℝ → S} {t : ℝ} (h : IsTransverseEnd γ t)
    (hγ : EqOn γ γ' (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) : IsTransverseEnd γ' t := by
  obtain ⟨U, hU, φ, hφ, hbd, d, hd, hder⟩ := h
  refine ⟨U, hγ ht ▸ hU, φ, hφ, hbd, d, hd, ?_⟩
  exact hder.congr (fun τ hτ => congrArg φ (hγ hτ).symm) (congrArg φ (hγ ht).symm)

/-- **Transversality from the coordinates in a chart at the boundary.**  Let the arc `γ` be,
near the parameter `t` of `[0, 1]`, the image under an orientation-preserving chart `ψ` at the
boundary of the curve `(X, Y)` of the half-plane, with `X t = 0`.  If `X` has a nonzero
derivative at `t` within `[0, 1]`, the arc meets the boundary transversally at `t`. -/
theorem IsOrientedHalfDisc.isTransverseEnd_of_coords {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {γ : ℝ → S} {X Y : ℝ → ℝ} {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : HasDerivWithinAt X d (Icc 0 1) t) (hY : ContinuousWithinAt Y (Icc 0 1) t)
    (hX0 : X t = 0) (hd : d ≠ 0)
    (hγ : ∀ᶠ τ in 𝓝[Icc 0 1] t, 0 ≤ X τ ∧ γ τ = ψ (halfPlanePt (X τ) (Y τ))) :
    IsTransverseEnd γ t := by
  obtain ⟨Φ, hx₀, hΦ⟩ := hψ.isLocalDiffeomorphAt (halfPlanePt (X t) (Y t))
  have hγt : γ t = ψ (halfPlanePt (X t) (Y t)) := (hγ.self_of_nhdsWithin ht).2
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y : EuclideanHalfSpace 2 => y.val 0) :=
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.contMDiff).comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  -- the points of the chart near the end
  have hsrc : ∀ᶠ τ in 𝓝[Icc 0 1] t, halfPlanePt (X τ) (Y τ) ∈ Φ.source := by
    have hcont : ContinuousWithinAt (fun τ => halfPlanePt (X τ) (Y τ)) (Icc 0 1) t :=
      continuous_halfPlanePt.continuousAt.comp_continuousWithinAt
        (hX.continuousWithinAt.prodMk hY)
    exact hcont.eventually (Φ.open_source.mem_nhds hx₀)
  have hval : ∀ τ, 0 ≤ X τ → γ τ = ψ (halfPlanePt (X τ) (Y τ)) →
      halfPlanePt (X τ) (Y τ) ∈ Φ.source → (Φ.invFun (γ τ)).val 0 = X τ := by
    intro τ h0 hτ hs
    rw [hτ, hΦ hs]
    have e : Φ.invFun (Φ.toPartialEquiv (halfPlanePt (X τ) (Y τ))) = halfPlanePt (X τ) (Y τ) :=
      Φ.left_inv hs
    rw [e, halfPlanePt_val_zero, max_eq_left h0]
  refine ⟨Φ.target, ?_, fun z => (Φ.invFun z).val 0, ?_, ?_, d, hd, ?_⟩
  · rw [hγt, hΦ hx₀]
    exact Φ.open_target.mem_nhds (Φ.map_source hx₀)
  · exact hc.comp_contMDiffOn Φ.contMDiffOn_invFun
  · ext z
    have key : z ∈ Φ.target → (z ∈ (𝓡∂ 2).boundary S ↔ (Φ.invFun z).val 0 = 0) := by
      intro hz
      have e : ψ (Φ.invFun z) = z := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
      rw [← hψ.2.2.2 (Φ.invFun z), e]
    exact ⟨fun h => ⟨h.2, (key h.2).1 h.1⟩, fun h => ⟨(key h.1).2 h.2, h.1⟩⟩
  · have hev : (fun z => (Φ.invFun z).val 0) ∘ γ =ᶠ[𝓝[Icc 0 1] t] X := by
      filter_upwards [hγ, hsrc] with τ h1 h2
      exact hval τ h1.1 h1.2 h2
    exact hX.congr_of_eventuallyEq hev (hval t hX0.ge hγt hx₀)

/-- **The straight paths across the bigon under an embedding.**  The image of the straight path
across the bigon at a level `y` under an embedding of the bigon in an oriented surface meets the
boundary of the surface transversally at both ends. -/
theorem Bigon.isTransverseEnd_comp_path {P : Set (Icc (0 : ℝ) 1 × ℝ)} {P' : Set S}
    {j : Icc (0 : ℝ) 1 × ℝ → S} (hj : IsMarkedEmbedding Bigon.orientation o P P' j) (y : ℝ)
    (e : Bool) : IsTransverseEnd (fun t => j (Bigon.path y t)) (endParam e) := by
  cases e
  · -- the left end, in the chart of the bigon at its left edge
    show IsTransverseEnd (fun t => j (Bigon.path y t)) 0
    have hψ : IsOrientedHalfDisc o (j ∘ Bigon.leftChart 1 y) :=
      IsOrientedHalfDisc.mapEmbedding hj (Bigon.isOrientedHalfDisc_leftChart one_pos y)
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hX : HasDerivWithinAt (fun τ : ℝ => τ / (1 - τ)) 1 (Icc 0 1) 0 := by
      have h : HasDerivAt (fun τ : ℝ => τ / (1 - τ))
          ((1 * (1 - 0) - 0 * (-1)) / (1 - 0) ^ 2) 0 :=
        (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_sub 1) (by norm_num)
      have e : ((1 : ℝ) * (1 - 0) - 0 * (-1)) / (1 - 0) ^ 2 = 1 := by norm_num
      exact (e ▸ h).hasDerivWithinAt
    refine hψ.isTransverseEnd_of_coords (X := fun τ => τ / (1 - τ)) (Y := fun _ => 0) (d := 1)
      h0 hX continuousWithinAt_const (by simp) one_ne_zero ?_
    have hlt : ∀ᶠ τ in 𝓝[Icc 0 1] (0 : ℝ), τ < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt, self_mem_nhdsWithin] with τ h1 hτ
    have hpos : 0 < 1 - τ := by linarith
    have hnn : 0 ≤ τ / (1 - τ) := div_nonneg hτ.1 hpos.le
    refine ⟨hnn, congrArg j (Prod.ext ?_ ?_)⟩
    · refine Subtype.ext ?_
      rw [Bigon.path_fst_coe y hτ, Bigon.leftChart_fst_coe, halfPlanePt_val_zero,
        max_eq_left hnn]
      field_simp
      ring
    · show y = 1 * (halfPlanePt (τ / (1 - τ)) 0).val 1 + y
      rw [halfPlanePt_val_one]
      ring
  · -- the right end, in the chart of the bigon at its right edge
    show IsTransverseEnd (fun t => j (Bigon.path y t)) 1
    have hψ : IsOrientedHalfDisc o (j ∘ Bigon.rightChart 1 y) :=
      IsOrientedHalfDisc.mapEmbedding hj
        (Bigon.isOrientedHalfDisc_rightChart one_pos y)
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hX : HasDerivWithinAt (fun τ : ℝ => (1 - τ) / τ) (-1) (Icc 0 1) 1 := by
      have h : HasDerivAt (fun τ : ℝ => (1 - τ) / τ)
          ((-1 * 1 - (1 - 1) * 1) / 1 ^ 2) 1 :=
        ((hasDerivAt_id (1 : ℝ)).const_sub 1).div (hasDerivAt_id (1 : ℝ)) (by norm_num)
      have e : ((-1 : ℝ) * 1 - (1 - 1) * 1) / 1 ^ 2 = -1 := by norm_num
      exact (e ▸ h).hasDerivWithinAt
    refine hψ.isTransverseEnd_of_coords (X := fun τ => (1 - τ) / τ) (Y := fun _ => 0) (d := -1)
      h1 hX continuousWithinAt_const (by simp) (by norm_num) ?_
    have hlt : ∀ᶠ τ in 𝓝[Icc 0 1] (1 : ℝ), 0 < τ :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hlt, self_mem_nhdsWithin] with τ hpos hτ
    have hnn : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith [hτ.2]) hpos.le
    refine ⟨hnn, congrArg j (Prod.ext ?_ ?_)⟩
    · refine Subtype.ext ?_
      rw [Bigon.path_fst_coe y hτ, Bigon.rightChart_fst_coe, halfPlanePt_val_zero,
        max_eq_left hnn]
      field_simp
      ring
    · show y = y - 1 * (halfPlanePt ((1 - τ) / τ) 0).val 1
      rw [halfPlanePt_val_one]
      ring

/-- **The standard curve around a boundary puncture is transversal to the boundary.**  The image
under an orientation-preserving chart at a boundary puncture of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, meets the boundary of the surface transversally at
both ends. -/
theorem IsOrientedCorner.isTransverseEnd_arch {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedCorner o ψ) (e : Bool) :
    IsTransverseEnd (fun t => ψ (arch (fun t => 2 * t - 1) t)) (endParam e) := by
  have h := Bigon.isTransverseEnd_comp_path hψ.isMarkedEmbedding_comp_bigonCorner_empty 0 e
  refine h.congr (fun t ht => ?_) (by cases e <;> simp [endParam])
  exact congrArg ψ (CornerStrip.bigonCorner_path ht)

end Skein
