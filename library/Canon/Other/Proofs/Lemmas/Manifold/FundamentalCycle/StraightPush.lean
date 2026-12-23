import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass

/-!
# Local classes of images of straight simplices

A map of the model space into an oriented manifold carries a straight simplex to the local
orientation class at the image of an inner point, when the point is alone over its image in the
simplex and the derivative there carries the edges to a positive frame.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  {o : ManifoldOrientation (𝓡 (m + 1)) M}

/-- The image of a straight simplex has the local class at the image `y` of an inner point that is
alone over `y` in the simplex, if the derivative there in the chart at `y` carries the edges to a
positive frame. -/
theorem hasLocalOrientationClass_comp_straightSimplex {F : C(EuclideanSpace ℝ (Fin (m + 1)), M)}
    {y : M} {v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1))}
    {t₀ : stdSimplex ℝ (Fin (m + 2))} (ht₀ : ∀ k, 0 < t₀ k)
    {p : EuclideanSpace ℝ (Fin (m + 1))} (hp : straightSimplex v t₀ = p) (hy : F p = y)
    (huniq : ∀ q ∈ convexHull ℝ (range v), F q = y → q = p)
    {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (hd : HasFDerivAt (extChartAt (𝓡 (m + 1)) y ∘ F)
      (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) p)
    (hpos : IsPositiveFrame (o.orient y)
      fun k ↦ L (simplexEdges v (Fin.cast finrank_euclideanSpace_fin k))) :
    HasLocalOrientationClass o y (SingularSimplex.toChain (F.comp (straightSimplex v))) := by
  set ψ := extChartAt (𝓡 (m + 1)) y
  obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient y) finrank_euclideanSpace_fin
  have hdet := (hsign fun k ↦ L (simplexEdges v k)).1.1 hpos
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    refine LinearIndependent.of_comp L.toLinearEquiv.toLinearMap
      (linearIndependent_of_det_ne_zero b fun h0 ↦ ?_)
    rw [show b.det (fun k ↦ L (simplexEdges v k)) = 0 from h0, mul_zero] at hdet
    exact lt_irrefl 0 hdet
  have hU : F ⁻¹' ψ.source ∈ 𝓝 p :=
    ((isOpen_extChartAt_source y).preimage F.continuous).mem_nhds
      (by rw [mem_preimage, hy]; exact mem_extChartAt_source y)
  have hfp : (ψ ∘ F) p = ψ y := congrArg ψ hy
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (show ψ.target ∈ 𝓝 ((ψ ∘ F) p) from hfp ▸ extChartAt_target_mem_nhds y)
  obtain ⟨ρ, hρ, hρU, hlin⟩ := exists_isNullAway_linearisation (m := m) hd hU
    ((continuousOn_extChartAt y).comp F.continuous.continuousOn fun _ hz ↦ hz) hr
  obtain ⟨C, hC⟩ := (finite_range fun k ↦ ‖v k - p‖).bddAbove
  let c := min 1 (ρ / (|C| + 1))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hmem : ∀ k, p + c • (v k - p) ∈ Metric.ball p ρ := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    calc c * ‖v k - p‖ ≤ ρ / (|C| + 1) * |C| :=
          mul_le_mul (min_le_right _ _) ((hC ⟨k, rfl⟩).trans (le_abs_self C)) (norm_nonneg _)
            (by positivity)
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  let w := fun k ↦ p + c • (v k - p)
  have hedges : simplexEdges w = fun k ↦ c • simplexEdges v k :=
    funext fun k ↦ by simp [simplexEdges, w, smul_sub]
  have hpw : straightSimplex w t₀ = p := by
    rw [straightSimplex_homothety, hp, sub_self, smul_zero, add_zero]
  obtain ⟨hu, τ, hτ, hτnull⟩ := hlin w hmem (by
    rw [hedges]
    exact hind.units_smul fun _ ↦ Units.mk0 c hc.ne') t₀ ht₀ hpw
  let u : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦ (ψ ∘ F) p + L (w k - p)
  refine ⟨(chartInverse y hrt).comp (straightSimplexIn (convex_ball _ r) u hu), 1,
    ⟨finrank_euclideanSpace_fin, u,
      (convexHull_min (range_subset_iff.2 hu) (convex_ball _ r)).trans hrt, ⟨t₀, ht₀, ?_⟩,
      fun t ↦ rfl, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
  · show straightSimplex u t₀ = ψ y
    rw [← hfp]
    simp only [u, straightSimplex_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      stdSimplex.sum_eq_one, one_smul, add_eq_left, ← map_smul, ← map_sum, smul_sub,
      Finset.sum_sub_distrib]
    rw [← straightSimplex_apply, hpw, sub_self, map_zero]
  · refine (hsign fun k ↦ u k.succ - u 0).1.2 ?_
    have e : (fun k : Fin (m + 1) ↦ u k.succ - u 0) = fun k ↦ c • L (simplexEdges v k) := by
      funext k
      show _ = c • L _
      rw [← map_smul, ← congrFun hedges k]
      simp [u, simplexEdges]
    rw [e, show b.det (fun k ↦ c • L (simplexEdges v k)) =
      c ^ (m + 1) * b.det (fun k ↦ L (simplexEdges v k)) by
        simpa using b.det.toMultilinearMap.map_smul_univ (fun _ ↦ c)
          fun k ↦ L (simplexEdges v k), mul_left_comm]
    exact mul_pos (by positivity) hdet
  · let V := convexHull ℝ (range v)
    have hV : Convex ℝ V := convex_convexHull ℝ _
    have hvV : ∀ k, v k ∈ V := fun k ↦ subset_convexHull ℝ _ (mem_range_self k)
    have hpV : p ∈ V := hp ▸ straightSimplex_mem hV hvV t₀
    have hwV : ∀ k, w k ∈ V := fun k ↦ by
      have := hV hpV (hvV k) (sub_nonneg.2 (min_le_left 1 (ρ / (|C| + 1)))) hc.le
        (sub_add_cancel 1 c)
      convert this using 1
      simp only [w, sub_smul, one_smul, smul_sub]
      abel
    have h₁ := (isNullAway_homothety hV (p := ⟨p, hpV⟩) hvV hind ht₀ hp hc (min_le_left _ _)
      hwV).pushChain (F.comp (subtypeInclusion V)) (B := ({y} : Set M))
      fun q hq h ↦ hq (Subtype.ext (huniq q.1 q.2 h))
    rw [map_sub, pushChain_toChain, pushChain_toChain] at h₁
    have h₂ := hτnull.pushChain (chartInverse y hrt) (mapsTo_chartInverse hrt hfp)
    rw [map_sub, pushChain_toChain, pushChain_toChain] at h₂
    have e₁ : (F.comp (subtypeInclusion V)).comp (straightSimplexIn hV v hvV) =
        F.comp (straightSimplex v) := rfl
    have e₂ : (chartInverse y hrt).comp τ =
        (F.comp (subtypeInclusion V)).comp (straightSimplexIn hV w hwV) := by
      refine ContinuousMap.ext fun t ↦ ?_
      show ψ.symm (τ t) = F (straightSimplex w t)
      rw [hτ]
      exact ψ.left_inv (hρU (straightSimplex_mem (convex_ball _ _) hmem t))
    rw [e₁] at h₁
    rw [e₂] at h₂
    convert h₁.sub h₂ using 1
    simp only [one_smul, u, w]
    abel

end Canon

end
