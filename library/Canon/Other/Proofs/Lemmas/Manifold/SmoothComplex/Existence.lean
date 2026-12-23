import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Charts
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Step

/-!
# Existence of smooth complexes

Each compact set of a smooth 3-manifold lies in the interior of the image of a smooth complex,
whose space is a piecewise-linear manifold there.
-/

open Set Geometry Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- At each point there is a smooth chart centred at it whose target contains the cube of
radius 3. -/
theorem exists_cubicalChart (p : M) :
    ∃ φ : OpenPartialHomeomorph M (Fin 3 → ℝ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target ∧
        closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 := by
  set c := coordChart p
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source (mem_coordChart_source p)))
  let T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := (Homeomorph.addRight (-c p)).trans
    (Homeomorph.smulOfNeZero (3 / r) (div_ne_zero three_ne_zero hr.ne'))
  refine ⟨c.transHomeomorph T, ?_, ?_, fun q hq ↦ ?_, mem_coordChart_source p, by simp [T]⟩
  · have hT : ContDiff ℝ ∞ T :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r) • (q + -c p) from
        (contDiff_id.add contDiff_const).const_smul _
    exact hT.contMDiff.comp_contMDiffOn (contMDiffOn_coordChart p)
  · have hT : ContDiff ℝ ∞ T.symm :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r)⁻¹ • q + - -c p from
        (contDiff_id.const_smul _).add contDiff_const
    exact (contMDiffOn_coordChart_symm p).comp hT.contMDiff.contMDiffOn fun q hq ↦ hq
  · refine hsub ?_
    have hq' : ‖q‖ ≤ 3 := mem_closedBall_zero_iff.1 hq
    change (3 / r)⁻¹ • q + - -c p ∈ closedBall (c p) r
    rw [mem_closedBall, dist_eq_norm, neg_neg, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hq' hr.le

/-- A compact set of a smooth 3-manifold lies in the interior of the image of a smooth complex. -/
theorem exists_isSmoothComplex_covering [Nonempty M] {C : Set M} (hC : IsCompact C) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M),
      IsSmoothComplex K h ∧ C ⊆ interior (h '' K.space) := by
  classical
  choose φ hφ hφ' hball hmem hzero using exists_cubicalChart (M := M)
  have hopen : ∀ p, (φ p).symm '' ball 0 (1 / 2) ∈ 𝓝 p := fun p ↦ by
    have hsub : ball 0 (1 / 2) ⊆ (φ p).target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hball p)
    exact ((φ p).symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
      ⟨0, mem_ball_self (by norm_num), by rw [← hzero p, (φ p).left_inv (hmem p)]⟩
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover _ fun p _ ↦ hopen p
  suffices H : ∀ s : Finset M, ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ))
      (h : (Fin m → ℝ) → M), IsSmoothComplex K h ∧
        (⋃ p ∈ s, (φ p).symm '' closedBall 0 (1 / 2)) ⊆ interior (h '' K.space) by
    obtain ⟨m, K, h, hh, hcov⟩ := H t
    exact ⟨m, K, h, hh, (ht.trans (iUnion₂_mono fun p _ ↦
      image_mono ball_subset_closedBall)).trans hcov⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, ⊥, fun _ ↦ Classical.arbitrary M, ⟨by simp [SimplicialComplex.faces_bot],
      by simp [SimplicialComplex.space_bot],
      fun s hs ↦ by simp [SimplicialComplex.faces_bot] at hs⟩,
      by simp⟩
  | insert p s _ ih =>
    obtain ⟨m, K, h, hh, hcov⟩ := ih
    have hc : IsCompact (⋃ q ∈ s, (φ q).symm '' closedBall 0 (1 / 2)) :=
      s.isCompact_biUnion fun q _ ↦ (isCompact_closedBall _ _).image_of_continuousOn
        ((φ q).continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans
          (hball q)))
    obtain ⟨m', K', h', hh', hcov'⟩ :=
      hh.exists_extend hc hcov (hφ p) (hφ' p) (hball p)
    refine ⟨m', K', h', hh', ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hcov'

end Canon
