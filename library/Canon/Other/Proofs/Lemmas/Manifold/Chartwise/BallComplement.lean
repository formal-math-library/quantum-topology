import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Outside a ball of a chart

A connected set with a closed ball of a chart in its interior stays connected when the ball is
taken away, as the ball has a connected shell there.

## Main results

* `Canon.Chartwise.isPreconnected_diff_chartBall`
-/

noncomputable section

open Set Metric Function

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Taking a closed ball of a chart out of the inside of a connected set leaves it connected. -/
theorem isPreconnected_diff_chartBall {Φ : OpenPartialHomeomorph N E3} (ht : Φ.target = univ)
    {A O : Set N} (hA : IsPreconnected A) (hO : IsOpen O) (hOA : O ⊆ A)
    (hB : Φ.symm '' closedBall 0 1 ⊆ O) : IsPreconnected (A \ Φ.symm '' closedBall 0 1) := by
  set B := Φ.symm '' closedBall 0 1
  have hc : Continuous Φ.symm := continuousOn_univ.1 (ht ▸ Φ.continuousOn_symm)
  have hinj : Injective Φ.symm := fun v w h => by
    simpa [Φ.right_inv (ht ▸ mem_univ v), Φ.right_inv (ht ▸ mem_univ w)] using congrArg Φ h
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image hc).isClosed
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E3) 1).exists_thickening_subset_open
    (hO.preimage hc) (fun v hv => hB (mem_image_of_mem _ hv))
  rw [thickening_closedBall hε zero_le_one] at hsub
  set D := Φ.symm '' ball 0 (ε + 1)
  have hDo : IsOpen D := Φ.symm.isOpen_image_of_subset_source isOpen_ball (by simp [ht])
  have hBD : B ⊆ D := image_mono (closedBall_subset_ball (lt_add_of_pos_left 1 hε))
  have hDA : D ⊆ A := image_subset_iff.2 fun v hv => hOA (hsub hv)
  have hshell : IsPreconnected (D \ B) := by
    have h : D \ B =
        Φ.symm '' ((fun p : E3 × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioo 1 (ε + 1))) := by
      rw [← image_sdiff hinj]
      congr 1
      ext v
      constructor
      · rintro ⟨hv, hv'⟩
        have h1 : 1 < ‖v‖ := by simpa using hv'
        exact ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm
          (norm_pos_iff.1 (one_pos.trans h1))), h1, mem_ball_zero_iff.1 hv⟩,
          smul_inv_smul₀ (by linarith) v⟩
      · rintro ⟨⟨u, r⟩, ⟨hu, h1, h2⟩, rfl⟩
        simp [norm_smul, mem_sphere_zero_iff_norm.1 hu, abs_of_pos (one_pos.trans h1), h1, h2]
    rw [h]
    exact (((isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1).prod
      isPreconnected_Ioo).image _ (continuous_snd.smul continuous_fst).continuousOn).image _
      hc.continuousOn
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hUV
  -- a separation with the shell on one side would separate the set
  have key : ∀ {U V : Set N}, IsOpen U → IsOpen V → A \ B ⊆ U ∪ V → (A \ B) ∩ (U ∩ V) = ∅ →
      D \ B ⊆ U → A \ B ⊆ U := fun {U V} hU hV hcov hUV hDU => by
    have hne : (A ∩ (U \ B ∪ D)).Nonempty := by
      obtain ⟨y, hy⟩ : B.Nonempty := (nonempty_closedBall.2 zero_le_one).image _
      exact ⟨y, hDA (hBD hy), .inr (hBD hy)⟩
    by_contra hnot
    obtain ⟨z, hz, hzU⟩ := not_subset.1 hnot
    obtain ⟨w, hwA, hw, hw'⟩ := hA (U \ B ∪ D) (V \ B) ((hU.sdiff hBc).union hDo)
      (hV.sdiff hBc) (fun y hy => (em (y ∈ B)).elim (fun h => .inl (.inr (hBD h))) fun h =>
        (hcov ⟨hy, h⟩).imp (fun h' => .inl ⟨h', h⟩) fun h' => ⟨h', h⟩) hne
      ⟨z, hz.1, (hcov hz).resolve_left hzU, hz.2⟩
    exact hUV.le ⟨⟨hwA, hw'.2⟩, hw.elim (·.1) (fun h => hDU ⟨h, hw'.2⟩), hw'.1⟩
  refine (isPreconnected_iff_subset_of_disjoint.1 hshell U V hU hV
    ((sdiff_subset_sdiff_left hDA).trans hcov) (subset_empty_iff.1 fun y hy => ?_)).imp
    (key hU hV hcov hUV) (key hV hU (union_comm U V ▸ hcov) (inter_comm U V ▸ hUV))
  exact hUV.le ⟨⟨hDA hy.1.1, hy.1.2⟩, hy.2⟩

end Canon.Chartwise

end
