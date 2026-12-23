import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Basic

/-!
# Compactness of the tangencies

If a tube about the core has no tangency over a closed set of pairs of heights other than the
poles', the tangencies over it form a compact set.

## Main results

* `Canon.GordonLuecke.SurgeryPair.isCompact_tangencies_inter`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

variable {S : SurgeryPair}

/-- If a tube about the core has no tangency over a closed set of pairs of heights other than the
poles', the tangencies over it form a compact set. -/
theorem isCompact_tangencies_inter {W : Set (ℝ × ℝ)} (hW : IsClosed W)
    (hpole : ∀ p ∈ W, p.1 ^ 2 ≠ 1) {r : ℝ} (hr : 0 < r)
    (htube : ∀ z w, w ≠ 0 → ‖w‖ ≤ r → S.heights (S.tube (z, w)) ∈ W →
      S.tube (z, w) ∉ S.tangencies) :
    IsCompact (S.tangencies ∩ S.heights ⁻¹' W) := by
  set O := S.tube '' (univ ×ˢ ball (0 : ℂ) r)
  have hO : IsOpen O := S.seifert.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hsub : S.tangencies ∩ S.heights ⁻¹' W ⊆ Oᶜ := by
    rintro x ⟨ht, hx⟩ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    by_cases h0 : w = 0
    · subst h0; exact ht.1 ⟨z, rfl⟩
    exact htube z w h0 (mem_ball_zero_iff.1 hw).le hx ht
  refine hO.isClosed_compl.isCompact.of_isClosed_subset ?_ hsub
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxO : x ∈ O
  · exact Filter.mem_of_superset (hO.mem_nhds hxO) fun y hy h => hsub h hy
  have hcore : IsClosed (coreCircle S.tube) := (isCompact_range
    (S.seifert.1.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hxc : x ∉ coreCircle S.tube := fun ⟨z, hz⟩ => hxO ⟨(z, 0), ⟨trivial, mem_ball_self hr⟩, hz⟩
  by_cases hxW : S.heights x ∈ W
  swap
  · exact Filter.mem_of_superset ((S.contMDiffOn_heights.continuousOn.continuousAt
      (hcore.isOpen_compl.mem_nhds hxc)).preimage_mem_nhds (hW.isOpen_compl.mem_nhds hxW))
      fun y hy h => hy h.2
  obtain ⟨b, q, rfl⟩ := exists_mem_range_levelPoint (x := x) (hpole _ hxW)
  have hq : BirthJet.spaceD (S.levelFamily b) q ≠ 0 := fun h =>
    hx ⟨(levelPoint_mem_tangencies_iff hxc).2 h, hxW⟩
  have hU := S.isOpen_levelPoint_offCore b
  have hev := (((BirthJet.contDiffOn_spaceD hU (S.contDiffOn_levelFamily b)).continuousOn
    |>.continuousAt (hU.mem_nhds hxc)).eventually_ne hq).and (hU.eventually_mem hxc)
  rw [← (isOpenEmbedding_levelPoint b).map_nhds_eq q, Filter.mem_map]
  exact hev.mono fun q' hq' h => hq'.1 ((levelPoint_mem_tangencies_iff hq'.2).1 h.1)

end Canon.GordonLuecke.SurgeryPair

end
