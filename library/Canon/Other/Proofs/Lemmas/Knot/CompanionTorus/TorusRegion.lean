import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radius
import Mathlib.Analysis.Complex.Circle

/-!
# Regions outside tubes

An open connected set stays connected when a tube inside it is removed, and every tube can be
narrowed into a given open set about its core.

## Main results

* `Canon.isPreconnected_diff_tube`
* `Canon.exists_pos_image_subset`
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A thin tube about the core lies in any open set containing the core. -/
theorem exists_pos_image_subset {f : Circle × ℂ → X} (hf : Continuous f) {U : Set X}
    (hU : IsOpen U) (h : ∀ z, f (z, 0) ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, f '' (univ ×ˢ closedBall 0 r) ⊆ U := by
  obtain ⟨A, B, hA, hB, hA', hB', hAB⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hf)
      (by rintro ⟨z, w⟩ ⟨-, rfl⟩; exact h z)
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB 0 (hB' rfl)
  refine ⟨min (ε / 2) (1 / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
  refine hAB ⟨hA' (mem_univ z), hεB (mem_ball_zero_iff.2 ?_)⟩
  exact lt_of_le_of_lt ((mem_closedBall_zero_iff.1 hw).trans (min_le_left _ _)) (by linarith)

/-- An open connected set is still connected after a tube inside it is removed. -/
theorem isPreconnected_diff_tube [T2Space X] {U : Set X} (hUc : IsPreconnected U)
    {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) {ε : ℝ} (hε : 0 < ε)
    (hfU : f '' (univ ×ˢ ball 0 (1 + ε)) ⊆ U) :
    IsPreconnected (U \ f '' (univ ×ˢ closedBall 0 1)) := by
  set D := f '' (univ ×ˢ closedBall (0 : ℂ) 1)
  set N := f '' (univ ×ˢ ball (0 : ℂ) (1 + ε))
  have hDc : IsClosed D :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hDN : D ⊆ N := image_mono (prod_mono_right (closedBall_subset_ball (by linarith)))
  have hN : IsOpen N := hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hcol : IsPreconnected (N \ D) := by
    have hsub : N \ D = f '' ((fun p : Torus × ℝ => (p.1.1, p.2 • (p.1.2 : ℂ))) ''
        (univ ×ˢ Ioo 1 (1 + ε))) := by
      ext x
      constructor
      · rintro ⟨⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩, hx⟩
        have h1 : 1 < ‖w‖ := lt_of_not_ge fun h =>
          hx ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩
        have h0 : ‖w‖ ≠ 0 := by linarith
        refine ⟨_, ⟨((z, ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h0])⟩), ‖w‖),
          ⟨mem_univ _, h1, mem_ball_zero_iff.1 hw⟩, rfl⟩, ?_⟩
        congr 2
        simp [Complex.real_smul, h0, mul_div_cancel₀]
      · rintro ⟨_, ⟨⟨⟨z, u⟩, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
        have hn : ‖s • (u : ℂ)‖ = s := by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
            abs_of_pos (by linarith [hs.1])]
        refine ⟨⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (hn.trans_lt hs.2)⟩, rfl⟩, ?_⟩
        rintro ⟨q, ⟨-, hq⟩, e⟩
        rw [hf.injective e, mem_closedBall_zero_iff] at hq
        exact absurd hs.1 (not_lt.2 (hn.ge.trans hq))
    rw [hsub]
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact ((isPreconnected_univ.prod isPreconnected_Ioo).image _ (by fun_prop)).image _
      hf.continuous.continuousOn
  have key : ∀ A B : Set X, IsOpen A → IsOpen B → U \ D ⊆ A ∪ B →
      (U \ D) ∩ (A ∩ B) = ∅ → N \ D ⊆ A → ((U \ D) ∩ B).Nonempty → False := by
    intro A B hA hB hAB hdis hNA ⟨b, hbU, hbB⟩
    -- the part in `B` has no limit at the tube
    obtain ⟨x, hxU, hxA, hxB⟩ := hUc (A ∪ N) (B ∩ Dᶜ) (hA.union hN) (hB.inter hDc.isOpen_compl)
      (fun x hx => by
        by_cases hD : x ∈ D
        · exact Or.inl (Or.inr (hDN hD))
        · exact (hAB ⟨hx, hD⟩).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr ⟨h, hD⟩)
      ⟨f (1, 0), hfU ⟨_, ⟨mem_univ _, by simp; linarith⟩, rfl⟩,
        Or.inr ⟨_, ⟨mem_univ _, by simp; linarith⟩, rfl⟩⟩
      ⟨b, hbU.1, hbB, hbU.2⟩
    refine Set.eq_empty_iff_forall_notMem.1 hdis x ⟨⟨hxU, hxB.2⟩, ?_, hxB.1⟩
    exact hxA.elim id fun h => hNA ⟨h, hxB.2⟩
  intro A B hA hB hAB hneA hneB
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  by_cases hNA : N \ D ⊆ A
  · exact key A B hA hB hAB h hNA hneB
  by_cases hNB : N \ D ⊆ B
  · exact key B A hB hA (by rwa [union_comm]) (by rwa [inter_comm B A]) hNB hneA
  obtain ⟨a, ha, ha'⟩ := not_subset.1 hNA
  obtain ⟨b, hb, hb'⟩ := not_subset.1 hNB
  have hsub : N \ D ⊆ U \ D := sdiff_subset_sdiff_left hfU
  obtain ⟨x, hx, hxAB⟩ := hcol A B hA hB (hsub.trans hAB)
    ⟨b, hb, (hAB (hsub hb)).resolve_right hb'⟩ ⟨a, ha, (hAB (hsub ha)).resolve_left ha'⟩
  exact eq_empty_iff_forall_notMem.1 h x ⟨hsub hx, hxAB⟩

end Canon

end
