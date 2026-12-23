import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler

/-!
# A ball with one suture is taut

A circle cuts the sphere into two discs, so a piece with spherical edge and connected sutures has
discs as parts. A competitor has at most the Euler characteristic of its component at the suture,
which is a surface with boundary.

## Main results

* `Canon.Sutured.Piece.isTaut_of_isConnected_sutures`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A piece in which spheres bound balls, with spherical edge and one suture, is taut. -/
theorem isTaut_of_isConnected_sutures (hN : IsOrientableManifold 3 N)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x})
    (e : P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hs : IsConnected P.sutures) :
    P.IsTaut := by
  obtain ⟨s, hsm⟩ := hs.nonempty
  obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hsm
  rw [hs.isPreconnected.connectedComponentIn hsm] at c
  let γ : Circle → N := fun z => c.symm z
  have hγr : range γ = P.sutures := by
    rw [show γ = Subtype.val ∘ c.symm from rfl, range_comp, c.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  obtain ⟨f, g, hf, hg, hfr, hgr, hint, hun⟩ := exists_discs_of_homeomorph_sphere e
    (γ := γ) (continuous_subtype_val.comp c.symm.continuous)
    (Subtype.val_injective.comp c.symm.injective) (hγr.trans_subset fun x hx => hx.1)
  rw [hγr] at hfr hgr hint
  -- each disc is in one part
  have hdisc : ∀ {h : planeDisc → N}, IsEmbedding h → range h ⊆ P.edge →
      h '' {p | ‖p.1‖ = 1} = P.sutures →
      (range h ⊆ P.rPlus ∨ range h ⊆ P.rMinus) := fun {h} hh hE hr => by
    set S := Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hS : IsPreconnected ((fun p => P.sign (h p)) '' S) := by
      refine IsPreconnected.image ?_ _ (P.continuous_sign.comp hh.continuous).continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall]
      exact isPreconnected_ball
    have hne : ∀ p ∈ S, P.sign (h p) ≠ 0 := fun p hp h0 => by
      obtain ⟨q, hq, hqp⟩ := hr.ge ⟨hE (mem_range_self p), h0⟩
      exact (mem_ball_zero_iff.1 hp).ne (hh.injective hqp ▸ hq)
    by_contra hno
    simp only [not_or, not_subset] at hno
    obtain ⟨⟨_, ⟨p, rfl⟩, hp⟩, ⟨_, ⟨q, rfl⟩, hq⟩⟩ := hno
    have hp' : P.sign (h p) < 0 := not_le.1 fun h0 => hp ⟨hE (mem_range_self p), h0⟩
    have hq' : 0 < P.sign (h q) := not_le.1 fun h0 => hq ⟨hE (mem_range_self q), h0⟩
    have hmem : ∀ x : planeDisc, P.sign (h x) ≠ 0 → x ∈ S := fun x hx =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h1 =>
        hx (hr.le (mem_image_of_mem h h1)).2)
    obtain ⟨x, hx, h0⟩ := hS.Icc_subset (mem_image_of_mem _ (hmem p hp'.ne))
      (mem_image_of_mem _ (hmem q hq'.ne')) ⟨hp'.le, hq'.le⟩
    exact hne x hx h0
  have hfE : range f ⊆ P.edge := hun ▸ subset_union_left
  have hgE : range g ⊆ P.edge := hun ▸ subset_union_right
  -- both signs occur, so the discs are the parts
  have hside : ∀ a : ℝ, |a| = 1 → ∃ y ∈ P.edge, 0 < a * P.sign y := fun a ha => by
    obtain ⟨U, hU, S, hSE, -, hSpos, -, hScl⟩ := P.exists_nhds_isPreconnected_part ha hsm
    obtain ⟨y, hy⟩ : S.Nonempty := closure_nonempty_iff.1
      ⟨s, hScl s (mem_of_mem_nhds hU) hsm.1 (by rw [hsm.2, mul_zero])⟩
    exact ⟨y, hSE hy, hSpos y hy⟩
  have hsub : ∀ {h : planeDisc → N}, h '' {p | ‖p.1‖ = 1} = P.sutures → P.sutures ⊆ range h :=
    fun hr => hr ▸ image_subset_range _ _
  have hparts : ∀ {h k : planeDisc → N}, range h ∪ range k = P.edge →
      h '' {p | ‖p.1‖ = 1} = P.sutures → k '' {p | ‖p.1‖ = 1} = P.sutures →
      range h ⊆ P.rPlus → range k ⊆ P.rMinus → range h = P.rPlus ∧ range k = P.rMinus :=
    fun {h k} hhk hh hk hhp hkm => by
      refine ⟨hhp.antisymm fun x hx => ?_, hkm.antisymm fun x hx => ?_⟩
      · exact (hhk.ge hx.1).elim id fun hxk => hsub hh ⟨hx.1, (hkm hxk).2.antisymm hx.2⟩
      · exact (hhk.ge hx.1).elim (fun hxh => hsub hk ⟨hx.1, hx.2.antisymm (hhp hxh).2⟩) id
  have hboth : ¬ (range f ⊆ P.rPlus ∧ range g ⊆ P.rPlus) ∧
      ¬ (range f ⊆ P.rMinus ∧ range g ⊆ P.rMinus) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, hy'⟩ := hside (-1) (by simp)
      have := union_subset h.1 h.2 (hun.ge hy)
      linarith [this.2]
    · obtain ⟨y, hy, hy'⟩ := hside 1 abs_one
      have := union_subset h.1 h.2 (hun.ge hy)
      linarith [this.2]
  have hcon : ContractibleSpace planeDisc :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hχ : ∀ {h : planeDisc → N}, IsEmbedding h → ∀ {R}, range h = R →
      eulerCharacteristic R = 1 := fun hh _ hR =>
    (hasEulerChar_of_contractible.of_homeomorph
      (hh.toHomeomorph.trans (Homeomorph.setCongr hR))).eulerCharacteristic_eq
  obtain ⟨hp, hm⟩ : eulerCharacteristic P.rPlus = 1 ∧ eulerCharacteristic P.rMinus = 1 := by
    rcases hdisc hf hfE hfr with hf' | hf' <;> rcases hdisc hg hgE hgr with hg' | hg'
    · exact absurd ⟨hf', hg'⟩ hboth.1
    · obtain ⟨h1, h2⟩ := hparts hun hfr hgr hf' hg'
      exact ⟨hχ hf h1, hχ hg h2⟩
    · obtain ⟨h1, h2⟩ := hparts (union_comm _ _ ▸ hun) hgr hfr hg' hf'
      exact ⟨hχ hg h1, hχ hf h2⟩
    · exact absurd ⟨hf', hg'⟩ hboth.2
  refine ⟨hb, hp.trans hm.symm, fun g hg => hp.symm ▸
    hg.eulerCharacteristic_le_of_component hN hs.isPreconnected hsm ?_⟩
  have hsL := hg.sutures_subset hsm
  obtain ⟨χ, hχ', -, hb1, -⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
    hg.contMDiff isOpen_univ (L := P.side ∩ g ⁻¹' {0})
    (Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩) hg.isCompact
    (fun x hx => hg.regular x hx.1 hx.2)
    (fun x hx h0 => surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2)) ⟨s, hsL⟩
  rw [(hχ'.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hsL).symm))).eulerCharacteristic_eq]
  exact hb1 ⟨_, mem_connectedComponent, hsm.1⟩

end Canon.Sutured.Piece

end
