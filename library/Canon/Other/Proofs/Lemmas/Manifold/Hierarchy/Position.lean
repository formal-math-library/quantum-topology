import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Step

/-!
# General position of stages with a mesh

A compact set in an open set of space lies in the interior of a finite complex in the open set,
without holes there: it holds each compact subset of the open set whose frontier it holds. A
chain of stages inside a mesh in a 3-manifold is moved into general position with it by a small
diffeomorphism supported in the open set, which does not make the weight larger if the edges
already cross the edges of the mesh transversally.

## Main results

* `Canon.exists_complex_around`
* `Canon.Chartwise.IsStageChain.exists_isMeshed`
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A compact subset of an open set of space lies in the interior of the space of a finite complex
inside the open set, and this space holds each compact subset of the open set whose frontier it
holds. -/
theorem exists_complex_around {C O : Set E3} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ K : SimplicialComplex ℝ E3, K.faces.Finite ∧ C ⊆ interior K.space ∧ K.space ⊆ O ∧
      ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ K.space → B ⊆ K.space := by
  classical
  let L := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨r, hr, t, htO, hCt⟩ := exists_finset_closedBall (hC.image L.continuous)
    (hO.preimage L.symm.continuous) (image_subset_iff.2 fun x hx => by simpa using hCO hx)
  choose P hP using fun a : t =>
    exists_halfSpaceInter_eq_closedBall (a : Fin 3 → ℝ) (by positivity : 0 ≤ 2 * r)
  let Q : t → Finset (E3 →ᴬ[ℝ] ℝ) := fun a =>
    (P a).image fun ℓ => ℓ.comp (L : E3 →L[ℝ] Fin 3 → ℝ).toContinuousAffineMap
  have hQ : ∀ a : t, halfSpaceInter (Q a) = L ⁻¹' closedBall (a : Fin 3 → ℝ) (2 * r) := fun a => by
    rw [← hP a]
    ext z
    simp [halfSpaceInter, Q]
  set U : Set E3 := ⋃ a ∈ (univ : Set t), halfSpaceInter (Q a)
  have hU : IsSignClosed (Finset.univ.biUnion Q) U := IsSignClosed.biUnion fun a _ =>
    isSignClosed_halfSpaceInter (Finset.subset_biUnion_of_mem Q (Finset.mem_univ a))
  have hUc : IsCompact U := isCompact_iUnion fun a => isCompact_iUnion fun _ => (hQ a).symm ▸
    L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  -- with the parts of its complement that are relatively compact in `O`
  set W : Set E3 := {y | y ∉ U ∧ IsCompact (closure (connectedComponentIn Uᶜ y)) ∧
    closure (connectedComponentIn Uᶜ y) ⊆ O}
  have hWU : IsSignClosed (Finset.univ.biUnion Q) (U ∪ W) := by
    rintro y (hy | ⟨hy, hyc, hyO⟩) z hz
    · exact .inl (hU y hy z hz)
    refine or_iff_not_imp_left.2 fun hzU => ?_
    have hseg : AffineMap.lineMap y z '' Icc (0 : ℝ) 1 ⊆ Uᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hrU
      rcases hr.2.lt_or_eq with hr1 | rfl
      · refine hy (hU _ hrU y fun ℓ => .inr ?_)
        show SignType.sign (ℓ.1 y) = SignType.sign (ℓ.1 (AffineMap.lineMap y z r))
        rw [show ℓ.1 (AffineMap.lineMap y z r) = (1 - r) * ℓ.1 y + r * ℓ.1 z by
          have := ℓ.1.toAffineMap.apply_lineMap y z r
          rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at this
          rw [AffineMap.lineMap_apply_module]
          simpa using this]
        have hzℓ : SignType.sign (ℓ.1 z) = 0 ∨ SignType.sign (ℓ.1 z) = SignType.sign (ℓ.1 y) :=
          hz ℓ
        rcases hzℓ with h | h
        · rw [sign_eq_zero_iff.1 h, mul_zero, add_zero, sign_mul, sign_pos (sub_pos.2 hr1), one_mul]
        · rcases lt_trichotomy (ℓ.1 y) 0 with hy0 | hy0 | hy0
          · have hz0 : ℓ.1 z < 0 := sign_eq_neg_one_iff.1 (h.trans (sign_neg hy0))
            rw [sign_neg hy0, sign_neg]
            nlinarith [hr.1]
          · have hz0 : ℓ.1 z = 0 := sign_eq_zero_iff.1 (h.trans (by rw [hy0, sign_zero]))
            simp [hy0, hz0]
          · have hz0 : 0 < ℓ.1 z := sign_eq_one_iff.1 (h.trans (sign_pos hy0))
            rw [sign_pos hy0, sign_pos]
            nlinarith [hr.1]
      · rw [AffineMap.lineMap_apply_one] at hrU
        exact hzU hrU
    have hsub := (isPreconnected_Icc.image _ AffineMap.lineMap_continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨0, by simp, AffineMap.lineMap_apply_zero _ _⟩ hseg
    have hzy : z ∈ connectedComponentIn Uᶜ y :=
      hsub ⟨1, by simp, AffineMap.lineMap_apply_one _ _⟩
    rw [connectedComponentIn_eq hzy] at hyc hyO
    exact ⟨hzU, hyc, hyO⟩
  have hWb : Bornology.IsBounded (U ∪ W) := by
    obtain ⟨R, hR⟩ := hUc.isBounded.subset_closedBall 0
    refine hUc.isBounded.union ((isBounded_closedBall (x := (0 : E3)) (r := max R 0)).subset ?_)
    intro y hy
    by_contra hyR
    rw [mem_closedBall_zero_iff, not_le] at hyR
    set ray : Set E3 := (fun r : ℝ => r • y) '' Ici 1
    have hray : ray ⊆ connectedComponentIn Uᶜ y := by
      refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨1, mem_Ici.2 le_rfl, one_smul ℝ y⟩ ?_
      rintro _ ⟨r, hr, rfl⟩ hrU
      have h1 := mem_closedBall_zero_iff.1 (hR hrU)
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr)] at h1
      nlinarith [norm_nonneg y, le_max_left R 0, show (1 : ℝ) ≤ r from hr]
    obtain ⟨M, hM⟩ := hy.2.1.isBounded.subset_closedBall 0
    have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (le_max_right R 0) hyR
    have h1 := mem_closedBall_zero_iff.1 (hM (subset_closure
      (hray ⟨max 1 ((|M| + 1) / ‖y‖), mem_Ici.2 (le_max_left _ _), rfl⟩)))
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
    have h2 : (|M| + 1) / ‖y‖ * ‖y‖ = |M| + 1 := div_mul_cancel₀ _ hy0.ne'
    nlinarith [le_max_right (1 : ℝ) ((|M| + 1) / ‖y‖), le_abs_self M]
  refine ⟨signComplex (Finset.univ.biUnion Q) (U ∪ W), finite_faces_signComplex _ _, ?_⟩
  rw [hWU.space_signComplex hWb]
  refine ⟨(?_ : C ⊆ interior U).trans (interior_mono subset_union_left), union_subset ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hCt (mem_image_of_mem L hx))
    refine mem_interior.2 ⟨L ⁻¹' ball a (2 * r), fun y hy => mem_iUnion₂.2 ⟨⟨a, ha⟩, mem_univ _,
      (hQ _).symm ▸ ball_subset_closedBall (hy : L y ∈ ball a (2 * r))⟩,
      isOpen_ball.preimage L.continuous, closedBall_subset_ball (by linarith) hxa⟩
  · refine iUnion₂_subset fun a _ x hx => ?_
    rw [hQ] at hx
    simpa using htO a a.2 hx
  · exact fun y hy => hy.2.2 (subset_closure (mem_connectedComponentIn hy.1))
  intro B hB hBO hfr y hy
  by_contra hyU
  set V := connectedComponentIn Uᶜ y
  have hyU' : y ∉ U := fun h => hyU (.inl h)
  have hV : Disjoint V (frontier B) := disjoint_left.2 fun z hzV hzf =>
    (hfr hzf).elim (connectedComponentIn_subset _ _ hzV) fun hz => hyU (.inr ⟨hyU', by
      show IsCompact (closure V) ∧ closure V ⊆ O
      rw [show V = connectedComponentIn Uᶜ z from connectedComponentIn_eq hzV]
      exact hz.2⟩)
  have hint : ∀ {z}, z ∈ B → z ∈ V → z ∈ interior B := fun {z} hzB hzV => by
    by_contra h
    exact disjoint_left.1 hV hzV ⟨subset_closure hzB, h⟩
  have hVB : V ⊆ interior B := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    isOpen_interior hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun z hz => (em (z ∈ B)).imp (fun h => hint h hz) id)
    ⟨y, mem_connectedComponentIn hyU', hint hy (mem_connectedComponentIn hyU')⟩
  have hcl : closure V ⊆ B := closure_minimal (hVB.trans interior_subset) hB.isClosed
  exact hyU (.inr ⟨hyU', hB.of_isClosed_subset isClosed_closure hcl, hcl.trans hBO⟩)

namespace Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}

/-- A chain inside a mesh in `O` becomes meshed, the first stage too transverse to the complex, by
a diffeomorphism keeping `O`, which does not raise the weight where the edges of the stages already
cross the segments of the complex transversally. -/
theorem IsStageChain.exists_isMeshed (hO : IsOpen O) (hc : IsStageChain O h g n)
    (hK : IsMesh K φ) (hKO : φ '' K.space ⊆ O) (hz : {x | 0 ≤ h 0 x} ⊆ interior (φ '' K.space)) :
    ∃ Φ : N ≃ N, ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm ∧
      (∀ x, Φ x ∈ O ↔ x ∈ O) ∧ IsMeshed K φ (fun j => h j ∘ Φ) n ∧
      IsTransverseTo K (h 0 ∘ Φ ∘ φ) ∧
      ((∀ j ∈ Finset.Icc 1 n, ∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E),
          h j (φ x) = 0 → ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h j ∘ φ) x w ≠ 0) →
        stageWeight K (fun j => h j ∘ Φ ∘ φ) n ≤ stageWeight K (fun j => h j ∘ φ) n) := by
  obtain ⟨U, hU, hKU, hφ⟩ := hK.contMDiffOn
  have hside := fun j : Fin (n + 1) => hc.isCompactSide j (Nat.le_of_lt_succ j.2)
  obtain ⟨Φ, hout, hkeep, hΦ⟩ := exists_diffeomorph_transverse hK.finite hU hKU hφ hO hKO
    (fun j => (hside j).contMDiff) (fun j => (hside j).regular)
    (hc.isCompactSide 0 (Nat.zero_le n)).isCompact isOpen_interior hz
  refine ⟨Φ.toEquiv, Φ.contMDiff, Φ.symm.contMDiff, fun x => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    ⟨hK, hkeep, fun j hj => (hΦ ⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2⟩).1⟩,
    (hΦ 0).1, fun hw => ?_⟩
  · by_contra h'
    exact h' (hout x h' ▸ h1)
  · by_contra h'
    exact h' (by rwa [show Φ.toEquiv x = x from Φ.injective (hout _ h')])
  · exact Finset.sum_le_sum fun j hj =>
      (hΦ ⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2⟩).2 (hw j hj)

end Chartwise

end Canon
