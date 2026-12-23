import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Thin sets are pushed onto a network

In a cell of a network a compact set without inner points misses a point, and dilating about that
point pushes it out of any given compact part of the cell. So an isotopy fixed on the segments
carries it into any given neighbourhood of them.

## Main results

* `Canon.IsSegmentNetwork.exists_compression`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [IsManifold (𝓡 2) ∞ X] in
/-- A closed set without inner points is pushed out of a compact part of a plane in the surface
by an isotopy inside that plane. -/
theorem exists_isotopy_push_out {ψ : ℝ × ℝ → X}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ) (hinj : Injective ψ) {K L : Set X}
    (hK : IsClosed K) (hKi : interior K = ∅) (hL : IsCompact L) (hLψ : L ⊆ range ψ) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (range ψ) h ∧ Disjoint (h '' K) L := by
  obtain ⟨c, hc⟩ : ∃ c, ψ c ∉ K := by
    by_contra hn
    push Not at hn
    have : range ψ ⊆ interior K := interior_maximal (range_subset_iff.2 hn) hψ.isOpen_range
    rw [hKi] at this
    exact this ⟨0, rfl⟩
  set e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  set ψ' : EuclideanSpace ℝ (Fin 2) → X := fun v => ψ (e v + c) with hψ'
  have hshift : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun v => e v + c := fun v =>
    (e.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓘(ℝ, ℝ × ℝ)) (P := ℝ × ℝ)
      (g := fun q : ℝ × ℝ => q + c)
      ((Diffeomorph.isLocalDiffeomorph
        { toEquiv := Equiv.addRight c
          contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
          contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }) _)
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ' := fun v =>
    (hshift v).comp (K := 𝓡 2) (P := X) (hψ _)
  have hi : Injective ψ' := hinj.comp ((add_left_injective c).comp e.injective)
  have hr : range ψ' = range ψ := Subset.antisymm (range_subset_iff.2 fun v => ⟨_, rfl⟩)
    (range_subset_iff.2 fun q => ⟨e.symm (q - c), by simp [hψ']⟩)
  have hemb := hd.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  obtain ⟨R, hR⟩ :=
    (hemb.isInducing.isCompact_preimage' hL (hr ▸ hLψ)).isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hK.isOpen_compl.preimage
    hd.contMDiff.continuous).mem_nhds (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ ψ' ⁻¹' Kᶜ by
      simpa [hψ'] using hc))
  set r := δ / 2
  have hr0 : 0 < r := by positivity
  set Λ := (|R| + 1) / r
  have hΛ : 0 < Λ := by positivity
  obtain ⟨g, hg, hgeq⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := Λ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      positivity) r
  have hgi : Injective g := by
    obtain ⟨T, -, -, -, -, -, rfl, hT, -⟩ := hg
    exact hT 1
  have hh := isIsotopicToIdIn_extendById_of_supported hd hi hr.subset hg
  refine ⟨_, hh, disjoint_left.2 fun y hy hyL => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hy
  by_cases hzr : z ∈ range ψ
  swap
  · rw [hh.apply_of_notMem hzr] at hyL
    exact hzr (hLψ hyL)
  obtain ⟨v, rfl⟩ : z ∈ range ψ' := hr ▸ hzr
  rw [extendById_apply hi] at hyL
  have hgv : ‖g v‖ ≤ |R| :=
    (mem_closedBall_zero_iff.1 (hR (show g v ∈ ψ' ⁻¹' L from hyL))).trans (le_abs_self R)
  have hw : Λ⁻¹ • g v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hΛ.le,
      inv_mul_le_iff₀ hΛ, div_mul_cancel₀ _ hr0.ne']
    linarith
  have : v = Λ⁻¹ • g v := hgi (by
    rw [hgeq _ hw]
    simp [smul_smul, inv_mul_cancel₀ hΛ.ne'])
  exact hball (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (this ▸ hw)).trans_lt
    (half_lt_self hδ))) hz

namespace IsSegmentNetwork

omit [IsManifold (𝓡 2) ∞ X]

variable {G : Set (ChartSegment X)} {P M : Set X}

/-- A compact set without inner points in the part cut by a network is carried into any
neighbourhood of the segments by an isotopy that is the identity on them. -/
theorem exists_compression (hN : IsSegmentNetwork G P M) {K V : Set X} (hK : IsCompact K)
    (hKi : interior K = ∅) (hKM : K ⊆ M) (hV : IsOpen V)
    (hGV : ChartSegment.carriers G ⊆ V) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (ChartSegment.carriers G)ᶜ h ∧ h '' K ⊆ V := by
  classical
  have hcell : ∀ x : X, ∃ ψ : ℝ × ℝ → X, x ∈ M \ V →
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ ∧ Injective ψ ∧ x ∈ range ψ ∧
      range ψ ⊆ interior M ∧ Disjoint (range ψ) (ChartSegment.carriers G) ∧
      closure (range ψ) \ range ψ ⊆ ChartSegment.carriers G := fun x => by
    by_cases hx : x ∈ M \ V
    · obtain ⟨ψ, h⟩ := hN.exists_cell x ⟨hx.1, fun h => hx.2 (hGV h)⟩
      exact ⟨ψ, fun _ => h⟩
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose ψ hψ using hcell
  have hcpt : IsCompact (K \ V) := hK.diff hV
  obtain ⟨t, ht, htK⟩ := hcpt.elim_nhds_subcover (fun x => range (ψ x)) fun x hx =>
    (hψ x ⟨hKM hx.1, hx.2⟩).1.isOpen_range.mem_nhds (hψ x ⟨hKM hx.1, hx.2⟩).2.2.1
  suffices h : ∀ u ⊆ t, ∃ h, IsIsotopicToIdIn (𝓡 2) (⋃ x ∈ t, range (ψ x)) h ∧
      ∀ x ∈ u, h '' K ∩ range (ψ x) ⊆ V by
    obtain ⟨h, hh, hu⟩ := h t subset_rfl
    refine ⟨h, hh.mono (iUnion₂_subset fun x hx =>
      subset_compl_iff_disjoint_right.2 (hψ x ⟨hKM (ht x hx).1, (ht x hx).2⟩).2.2.2.2.1), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzU : z ∈ ⋃ x ∈ t, range (ψ x)
    · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hh.mapsTo hzU)
      exact hu x hx ⟨mem_image_of_mem h hz, hy⟩
    · rw [hh.apply_of_notMem hzU]
      exact by_contra fun hn => hzU (htK ⟨hz, hn⟩)
  intro u
  induction u using Finset.induction with
  | empty => exact fun _ => ⟨id, IsIsotopicToIdIn.id, by simp⟩
  | @insert x u _ ih =>
    intro hu
    obtain ⟨h, hh, hhu⟩ := ih ((Finset.subset_insert x u).trans hu)
    have hxt : x ∈ t := hu (Finset.mem_insert_self x u)
    have hcells : ∀ y ∈ t, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (ψ y) ∧
        Injective (ψ y) ∧ y ∈ range (ψ y) ∧ range (ψ y) ⊆ interior M ∧
        Disjoint (range (ψ y)) (ChartSegment.carriers G) ∧
        closure (range (ψ y)) \ range (ψ y) ⊆ ChartSegment.carriers G :=
      fun y hy => hψ y ⟨hKM (ht y hy).1, (ht y hy).2⟩
    obtain ⟨hψd, hψi, -, hψM, -, hψcl⟩ := hcells x hxt
    have hclM : closure (range (ψ x)) ⊆ M :=
      closure_minimal (hψM.trans interior_subset) hN.isCompact.isClosed
    have hLψ : closure (range (ψ x)) \ V ⊆ range (ψ x) := fun y hy =>
      by_contra fun hn => hy.2 (hGV (hψcl ⟨hy.1, hn⟩))
    obtain ⟨φ, hφ'⟩ := hh.exists_diffeomorph
    have hKi' : interior (h '' K) = ∅ := by
      rw [← hφ', ← Diffeomorph.coe_toHomeomorph, ← Homeomorph.image_interior, hKi, image_empty]
    obtain ⟨g, hg, hdis⟩ := exists_isotopy_push_out hψd hψi
      (hK.image hh.contMDiff.continuous).isClosed hKi'
      ((hN.isCompact.of_isClosed_subset isClosed_closure hclM).diff hV) hLψ
    refine ⟨g ∘ h, (hg.mono (subset_biUnion_of_mem (u := fun y => range (ψ y)) hxt)).comp hh,
      fun y hy => ?_⟩
    have hnew : (g ∘ h) '' K ∩ range (ψ x) ⊆ V := fun z ⟨hz, hzr⟩ => by
      by_contra hn
      exact disjoint_left.1 hdis (image_comp g h K ▸ hz) ⟨subset_closure hzr, hn⟩
    rcases Finset.mem_insert.1 hy with rfl | hyu
    · exact hnew
    obtain ⟨hyd, -, -, -, hyG, hycl⟩ := hcells y (hu (Finset.mem_insert_of_mem hyu))
    have hsub : ∀ a ∈ t, ∀ b ∈ t, (range (ψ a) ∩ range (ψ b)).Nonempty →
        range (ψ a) ⊆ range (ψ b) := fun a ha b hb hne => by
      obtain ⟨had, -, -, -, haG, -⟩ := hcells a ha
      obtain ⟨hbd, -, -, -, -, hbcl⟩ := hcells b hb
      refine (isPreconnected_range had.contMDiff.continuous).subset_left_of_subset_union
        hbd.isOpen_range isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hne
      by_cases hzb : z ∈ closure (range (ψ b))
      · exact .inl (by_contra fun hn => disjoint_left.1 haG hz (hbcl ⟨hzb, hn⟩))
      · exact .inr hzb
    rintro z ⟨hz, hzy⟩
    by_cases hzx : z ∈ range (ψ x)
    · exact hnew ⟨hz, hzx⟩
    · obtain ⟨w, hw, rfl⟩ := hz
      have hfix : g (g (h w)) = g (h w) := hg.apply_of_notMem hzx
      have e : g (h w) = h w := hg.bijective.1 hfix
      rw [comp_apply, e] at hzy ⊢
      exact hhu y hyu ⟨mem_image_of_mem h hw, hzy⟩

end IsSegmentNetwork

end Canon
