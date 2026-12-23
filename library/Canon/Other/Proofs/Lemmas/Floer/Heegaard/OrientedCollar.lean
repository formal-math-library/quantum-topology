import Canon.Other.Proofs.Floer.Heegaard.OrientedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation

/-!
# Diagrams embedded as the zero level of a collar

Let the zero level of an oriented collar of a Heegaard surface split a three-manifold, the collar
running from the lower side to the upper, and let the circles bound disc systems on the two sides.
Then the surface is embedded smoothly with the coherent normal orientation.

## Main results

* `PointedHeegaardDiagram.isOrientedEmbedding_of_collar`.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A surface which is the zero level of an oriented collar from the lower side of a splitting to
the upper, whose circles bound disc systems on their sides, is an oriented embedding. -/
theorem PointedHeegaardDiagram.isOrientedEmbedding_of_collar (Hd : PointedHeegaardDiagram)
    {M : ClosedOrientedManifold 3} {C : Hd.surface × ℝ → M.carrier}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hor : ∀ p, PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).toLinearMap
      (prodOrientation (Hd.orientation.orient p) realOrientation)
      (M.orientation.orient (C (p, 0))))
    {U V : Set M.carrier} (hs : IsHeegaardSplitting Hd.genus U V)
    (hr : (range fun p => C (p, 0)) = U ∩ V) (hneg : ∀ p, ∀ t < 0, C (p, t) ∈ U)
    (hpos : ∀ p, ∀ t > 0, C (p, t) ∈ V)
    (hU : BoundsDiscSystem U (U ∩ V) fun i => (fun p => C (p, 0)) '' Hd.curves.alpha i)
    (hV : BoundsDiscSystem V (U ∩ V) fun i => (fun p => C (p, 0)) '' Hd.curves.beta i) :
    Hd.IsOrientedEmbedding M (fun p => C (p, 0)) U V := by
  refine ⟨isSmoothEmbedding_zeroLevel hC hinj, hs, hr, hU, hV, fun p => ?_⟩
  obtain ⟨Φ, hΦ, hCΦ⟩ := hC (p, 0)
  set ψ := extChartAt (𝓡 3) (C (p, 0))
  set D := differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0) with hD
  have hCd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0) :=
    hC.contMDiff.mdifferentiableAt (by simp)
  have hline : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t : ℝ => ((p, t) : Hd.surface × ℝ)) 0
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id _)
  have hcol : HasDerivAt (fun t => ψ (C (p, t))) (D (0, 1)) 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t : ℝ => C (p, t)) 0
        (D.comp (ContinuousLinearMap.inr ℝ _ ℝ)) := hCd.hasMFDerivAt.comp (0 : ℝ) hline
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ) (𝓡 3) (0 : ℝ) fun t => C (p, t))
        (D.comp (ContinuousLinearMap.inr ℝ _ ℝ)) (range 𝓘(ℝ)) (extChartAt 𝓘(ℝ) (0 : ℝ) 0) :=
      h1.2
    have h3 : HasFDerivAt (fun t => ψ (C (p, t))) (D.comp (ContinuousLinearMap.inr ℝ _ ℝ))
        (0 : ℝ) := by
      simpa [writtenInExtChartAt, ψ, mfld_simps, chartAt_self_eq, hasFDerivWithinAt_univ,
        Function.comp_def] using h2
    simpa using h3.hasDerivAt
  -- the height of the points of the chart line has derivative one
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => (Φ.symm (ψ.symm v)).2
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) G (ψ (C (p, 0))) := by
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (ψ (C (p, 0))) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) (C (p, 0))).contMDiffAt
        (extChartAt_target_mem_nhds _)).mdifferentiableAt (by simp)
    have h2 : ψ.symm (ψ (C (p, 0))) ∈ Φ.target := by
      rw [extChartAt_to_inv, hCΦ hΦ]
      exact Φ.map_source hΦ
    exact (mdifferentiableAt_snd).comp _
      ((Φ.symm.mdifferentiableAt (n := ∞) (by simp) h2).comp _ h1)
  have hGf : HasFDerivAt G (fderiv ℝ G (ψ (C (p, 0)))) (ψ (C (p, 0))) :=
    hGd.differentiableAt.hasFDerivAt
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), (p, t) ∈ Φ.source ∧ C (p, t) ∈ ψ.source :=
    Filter.Eventually.and
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hΦ))
      ((hC.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        (extChartAt_source_mem_nhds _))
  have hG1 : fderiv ℝ G (ψ (C (p, 0))) (D (0, 1)) = 1 := by
    have h1 : HasDerivAt (fun t => G (ψ (C (p, t)))) (fderiv ℝ G (ψ (C (p, 0))) (D (0, 1)))
        0 := by
      exact HasFDerivAt.comp_hasDerivAt (f := fun t => ψ (C (p, t))) 0 hGf hcol
    refine h1.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hsmall] with t ht
    show (Φ.symm (ψ.symm (ψ (C (p, t))))).2 = t
    rw [ψ.left_inv ht.2, hCΦ ht.1]
    exact congrArg Prod.snd (Φ.left_inv ht.1)
  have hray : HasDerivAt (fun t : ℝ => G (ψ (C (p, 0)) + t • D (0, 1))) 1 0 := by
    have h0 : HasDerivAt (fun t : ℝ => ψ (C (p, 0)) + t • D (0, 1)) (D (0, 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (D (0, 1))).const_add (ψ (C (p, 0)))
    have hGf' : HasFDerivAt G (fderiv ℝ G (ψ (C (p, 0))))
        ((fun t : ℝ => ψ (C (p, 0)) + t • D (0, 1)) 0) := by simpa using hGf
    refine HasDerivAt.congr_deriv ?_ hG1
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ψ (C (p, 0)) + t • D (0, 1)) 0 hGf' h0
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ψ.symm (ψ (C (p, 0)) + t • D (0, 1)) ∈ Φ.target := by
    have h1 : Continuous fun t : ℝ => ψ (C (p, 0)) + t • D (0, 1) := by fun_prop
    refine (((continuousAt_extChartAt_symm (C (p, 0))).comp_of_eq h1.continuousAt
      (by simp [ψ])).preimage_mem_nhds (Φ.open_target.mem_nhds ?_))
    show ψ.symm (ψ (C (p, 0)) + (0 : ℝ) • D (0, 1)) ∈ Φ.target
    rw [zero_smul, add_zero, extChartAt_to_inv, hCΦ hΦ]
    exact Φ.map_source hΦ
  have hG0 : G (ψ (C (p, 0)) + (0 : ℝ) • D (0, 1)) = 0 := by
    show (Φ.symm (ψ.symm _)).2 = 0
    rw [zero_smul, add_zero, extChartAt_to_inv, hCΦ hΦ]
    exact congrArg Prod.snd (Φ.left_inv hΦ)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hray).eventually (lt_mem_nhds one_pos)
  have hside : ∀ z ∈ Φ.target, C (Φ.symm z) = z := fun z hz =>
    (hCΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  have hoff : ∀ q : Hd.surface × ℝ, q.2 ≠ 0 → C q ∉ U ∩ V := by
    intro q hq hqUV
    rw [← hr] at hqUV
    obtain ⟨p', hp'⟩ := hqUV
    exact hq (congrArg Prod.snd (hinj hp')).symm
  refine ⟨D (0, 1), ?_, ?_, ?_⟩
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht),
      hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hm (htpos : 0 < t)
    rw [slope_def_field, hG0, sub_zero, sub_zero] at ht
    have hh : 0 < G (ψ (C (p, 0)) + t • D (0, 1)) := (div_pos_iff_of_pos_right htpos).1 ht
    rw [← hside _ hm]
    exact ⟨hpos _ _ hh, fun hm' => hoff _ hh.ne' ⟨hm', hpos _ _ hh⟩⟩
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht),
      hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hm (htneg : t < 0)
    rw [slope_def_field, hG0, sub_zero, sub_zero] at ht
    have hh : G (ψ (C (p, 0)) + t • D (0, 1)) < 0 := by
      rcases div_pos_iff.1 ht with h' | h'
      · linarith [h'.2]
      · exact h'.1
    rw [← hside _ hm]
    exact ⟨hneg _ _ hh, fun hm' => hoff _ hh.ne ⟨hneg _ _ hh, hm'⟩⟩
  · have hι : differential (𝓡 2) (𝓡 3) (fun q => C (q, 0)) p =
        D.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
      have h1 := (hasMFDerivAt_id (I := 𝓡 2) p).prodMk
        (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) p)
      exact (hCd.hasMFDerivAt.comp p h1).mfderiv
    have key : (normalFirstMap (𝓡 3) (𝓡 2) (fun q => C (q, 0)) p (D (0, 1))).toLinearMap =
        D.toLinearMap ∘ₗ (LinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap := by
      refine LinearMap.ext fun v => ?_
      simp only [normalFirstMap, ContinuousLinearMap.coe_coprod, LinearMap.coprod_apply, hι]
      show v.1 • D (0, 1) + D (v.2, 0) = D (v.2, v.1)
      rw [← map_smul, ← map_add]
      simp
    erw [key]
    exact (preservesOrientation_prodComm_line_plane (finrank_self ℝ)
      finrank_euclideanSpace_fin _ _).comp (hor p)

end Canon.Floer.Heegaard

end
