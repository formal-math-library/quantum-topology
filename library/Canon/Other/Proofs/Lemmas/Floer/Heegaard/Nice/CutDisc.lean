import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Canon.Other.Proofs.Lemmas.Topology.Plane.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An open disc cut along a proper line

The complement of a connected closed non-compact subset of an open disc consists of open discs:
each of its components has connected complement in the plane.

## Main results

* `Canon.Floer.Heegaard.nonempty_homeomorph_connectedComponentIn_cut`.
-/

open Set Metric Function Bornology

noncomputable section

namespace Canon.Floer.Heegaard

/-- Each component of the unit disc less a connected closed non-compact subset is a disc. -/
theorem nonempty_homeomorph_connectedComponentIn_unitBall_diff {G : Set ℂ}
    (hG : G ⊆ ball 0 1) (hGc : IsPreconnected G) (hGo : IsOpen (ball 0 1 \ G))
    (hGnc : ¬ IsCompact G) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ G) :
    Nonempty (connectedComponentIn (ball (0 : ℂ) 1 \ G) z ≃ₜ ball (0 : ℂ) 1) := by
  set U := ball (0 : ℂ) 1 \ G with hU
  set C := connectedComponentIn U z
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hCo : IsOpen C := hGo.connectedComponentIn
  have hCb : IsBounded C := isBounded_ball.subset (hCU.trans sdiff_subset)
  obtain ⟨x, hxG, hxb⟩ : ∃ x, x ∈ closure G ∧ x ∉ ball (0 : ℂ) 1 := by
    by_contra! h
    refine hGnc (((isBounded_ball.subset hG).isCompact_closure).of_isClosed_subset ?_
      subset_closure)
    refine isClosed_of_closure_subset fun x hx => by_contra fun hxG => ?_
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff.1 hx U hGo ⟨h x hx, hxG⟩
    exact hy.2 hyG
  obtain ⟨g, hg⟩ : G.Nonempty := closure_nonempty_iff.1 ⟨x, hxG⟩
  have hgC : g ∈ ball (0 : ℂ) 1 \ C := ⟨hG hg, fun h => (hCU h).2 hg⟩
  have hA : IsPreconnected (ball (0 : ℂ) 1 \ C) := by
    refine isPreconnected_of_forall g fun w hw => ?_
    have hGA : G ⊆ ball (0 : ℂ) 1 \ C := fun y hy => ⟨hG hy, fun h => (hCU h).2 hy⟩
    by_cases hwG : w ∈ G
    · exact ⟨G, hGA, hg, hwG, hGc⟩
    set D := connectedComponentIn U w
    have hwU : w ∈ U := ⟨hw.1, hwG⟩
    have hDo : IsOpen D := hGo.connectedComponentIn
    obtain ⟨y, hyD, hyG⟩ : (closure D ∩ G).Nonempty := by
      by_contra h
      have hcl : ball (0 : ℂ) 1 ∩ closure D ⊆ D := fun y ⟨hyb, hy⟩ => by
        have hyU : y ∈ U := ⟨hyb, fun hyG => h ⟨y, hy, hyG⟩⟩
        obtain ⟨v, hv, hvD⟩ := mem_closure_iff.1 hy _ hGo.connectedComponentIn
          (mem_connectedComponentIn hyU)
        show y ∈ connectedComponentIn U w
        rw [connectedComponentIn_eq hvD, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hyU
      obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_ball (x := (0 : ℂ)) (r := 1) D (closure D)ᶜ hDo
        isClosed_closure.isOpen_compl
        (fun y hy => (Classical.em (y ∈ closure D)).imp (fun hc => hcl ⟨hy, hc⟩) id)
        ⟨w, hw.1, mem_connectedComponentIn hwU⟩
        ⟨g, hG hg, fun hc => (connectedComponentIn_subset U w (hcl ⟨hG hg, hc⟩)).2 hg⟩
      exact hy2 (subset_closure hy1)
    have hDA : D ⊆ ball (0 : ℂ) 1 \ C := fun v hv =>
      ⟨(connectedComponentIn_subset U w hv).1, fun hvC => hw.2 (by
        show w ∈ connectedComponentIn U z
        rw [connectedComponentIn_eq hvC, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hwU)⟩
    exact ⟨G ∪ insert y D, union_subset hGA (insert_subset (hGA hyG) hDA), Or.inl hg,
      Or.inr (Or.inr (mem_connectedComponentIn hwU)),
      hGc.union y hyG (mem_insert y D) (isPreconnected_connectedComponentIn.subset_closure
        (subset_insert y D) (insert_subset hyD subset_closure))⟩
  have hxA : x ∈ closure (ball (0 : ℂ) 1 \ C) :=
    closure_mono
        (fun y (hy : y ∈ G) => (⟨hG hy, fun h => (hCU h).2 hy⟩ : y ∈ ball (0 : ℂ) 1 \ C)) hxG
  have hCc : IsPreconnected Cᶜ := by
    have e : Cᶜ = (ball (0 : ℂ) 1)ᶜ ∪ insert x (ball (0 : ℂ) 1 \ C) := by
      ext y
      simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_sdiff]
      constructor
      · tauto
      · rintro (h | rfl | h)
        · exact fun hy => h (hCU hy).1
        · exact fun hy => hxb (hCU hy).1
        · exact h.2
    rw [e]
    exact Alexander.isConnected_compl_disc.1.isPreconnected.union x hxb (mem_insert _ _)
      (hA.subset_closure (subset_insert _ _) (insert_subset hxA subset_closure))
  obtain ⟨f, g', hf, hfm, hg', hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hCo
    (isConnected_connectedComponentIn_iff.2 hz) hCb fun f hf h0 =>
      hasLogOn_of_isPreconnected_compl hCo hCb hCc hf.continuousOn h0
  exact ⟨{ toFun := fun y => ⟨g' y, hgm y.2⟩
           invFun := fun y => ⟨f y, hfm y.2⟩
           left_inv := fun y => Subtype.ext (hinv.2 y.2)
           right_inv := fun y => Subtype.ext (hinv.1 y.2)
           continuous_toFun := (hg'.continuousOn.domRestrict).subtype_mk _
           continuous_invFun := (hf.continuousOn.domRestrict).subtype_mk _ }⟩

variable {S : Type*} [TopologicalSpace S]

/-- An open disc less a connected, relatively closed, non-compact subset consists of discs. -/
theorem nonempty_homeomorph_connectedComponentIn_cut {R γ : Set S}
    (hR : Nonempty (R ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hγR : γ ⊆ R)
    (hγ : IsPreconnected γ) (hγo : IsOpen (R \ γ)) (hγc : ¬ IsCompact γ) {z : S}
    (hz : z ∈ R \ γ) :
    Nonempty (connectedComponentIn (R \ γ) z ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e₀⟩ := hR
  let L := Complex.orthonormalBasisOneI.repr
  let b : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ball (0 : ℂ) 1 :=
    (L.symm.toHomeomorph.image (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).trans
      (Homeomorph.setCongr (by simp))
  let e : R ≃ₜ ball (0 : ℂ) 1 := e₀.trans b
  let g : R → ℂ := fun y => (e y : ℂ)
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hgr : range g = ball (0 : ℂ) 1 := by
    show range (Subtype.val ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  set G := g '' (Subtype.val ⁻¹' γ)
  have hu : ball (0 : ℂ) 1 \ G = g '' (Subtype.val ⁻¹' (R \ γ)) := by
    rw [← hgr, ← image_univ, ← image_sdiff hg.injective]
    congr 1
    ext y
    simp
  have hsub : (Subtype.val ⁻¹' (R \ γ) : Set R) = (Subtype.val ⁻¹' γ)ᶜ := by ext y; simp
  have hGo : IsOpen (ball (0 : ℂ) 1 \ G) := by
    rw [hu]
    exact (isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).isOpenMap _
      (hγo.preimage continuous_subtype_val)
  have hGc : IsPreconnected G :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hγR])).image _
      hg.continuous.continuousOn
  have hGn : ¬ IsCompact G := fun h => hγc <| by
    have h1 : IsCompact (Subtype.val ⁻¹' γ : Set R) := hg.isCompact_iff.2 h
    have := h1.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hγR] at this
  have hzG : g ⟨z, hz.1⟩ ∈ ball (0 : ℂ) 1 \ G := hu ▸ mem_image_of_mem g hz
  obtain ⟨h⟩ := nonempty_homeomorph_connectedComponentIn_unitBall_diff
    (hgr ▸ image_subset_range _ _) hGc hGo hGn hzG
  have hcc : g '' (Subtype.val ⁻¹' connectedComponentIn (R \ γ) z) =
      connectedComponentIn (ball (0 : ℂ) 1 \ G) (g ⟨z, hz.1⟩) := by
    have h1 : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' (R \ γ) : Set R) ⟨z, hz.1⟩ =
        connectedComponentIn (R \ γ) z := by
      rw [Topology.IsEmbedding.subtypeVal.image_connectedComponentIn (mem_preimage.2 hz),
        Subtype.image_preimage_coe, inter_eq_self_of_subset_right sdiff_subset]
    rw [← h1, preimage_image_eq _ Subtype.val_injective, hu]
    exact hg.image_connectedComponentIn (mem_preimage.2 hz)
  refine ⟨(Homeomorph.trans ?_ h).trans b.symm⟩
  refine (Homeomorph.trans ?_ (Homeomorph.setCongr hcc))
  refine Homeomorph.trans ?_ (hg.homeomorphImage (Subtype.val ⁻¹' connectedComponentIn (R \ γ) z))
  exact
    { toFun := fun y => ⟨⟨y, (connectedComponentIn_subset _ _ y.2).1⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl }

end Canon.Floer.Heegaard

end
