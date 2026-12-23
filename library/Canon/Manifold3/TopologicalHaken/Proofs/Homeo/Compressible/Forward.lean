/-
Homeomorphic manifolds have matched codes, given the matching of the pieces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeMatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceClasses

/-!
# Homeomorphic manifolds have matched codes

A homeomorphism of the banded lists carries each colour to one colour with the same coded number
and has one sign on all components of the boundary.  So the codes match as soon as such a
homeomorphism matches the pieces.  Without colours each manifold is its one piece.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.PieceMatching`: the matching of the pieces along a homeomorphism.
* `LowDimensionalTopology.DiscDatum.isMatched_of_homeomorph`.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

/-- **A homeomorphism permutes connected colours of the boundaries.** -/
theorem IsBoundaryColouring.exists_equiv_image {X Y ι κ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] [Finite κ] {col : ι → Set X} {col' : κ → Set Y}
    (hc : IsBoundaryColouring col) (hc' : IsBoundaryColouring col')
    (hp : ∀ a, IsPreconnected (col a)) (hp' : ∀ b, IsPreconnected (col' b))
    (hn : ∀ a, (col a).Nonempty) (hn' : ∀ b, (col' b).Nonempty) (h : X ≃ₜ Y) :
    ∃ τ : ι ≃ κ, ∀ a, h '' col a = col' (τ a) := by
  have key : ∀ a, ∃ b, h '' col a ⊆ col' b := fun a => by
    have hsub : h '' col a ⊆ manifoldBoundary 3 Y := by
      rw [← Canon.image_manifoldBoundary h, ← hc.iUnion_eq]
      exact image_mono (subset_iUnion col a)
    obtain ⟨p, hpa⟩ := hn a
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hc'.iUnion_eq.ge (hsub (mem_image_of_mem h hpa)))
    exact ⟨b, hc'.subset_of_isPreconnected ((hp a).image _ h.continuous.continuousOn) hsub
      (mem_image_of_mem h hpa) hb⟩
  have key' : ∀ b, ∃ a, h.symm '' col' b ⊆ col a := fun b => by
    have hsub : h.symm '' col' b ⊆ manifoldBoundary 3 X := by
      rw [← Canon.image_manifoldBoundary h.symm, ← hc'.iUnion_eq]
      exact image_mono (subset_iUnion col' b)
    obtain ⟨q, hqb⟩ := hn' b
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (hsub (mem_image_of_mem h.symm hqb)))
    exact ⟨a, hc.subset_of_isPreconnected ((hp' b).image _ h.symm.continuous.continuousOn) hsub
      (mem_image_of_mem h.symm hqb) ha⟩
  choose t ht using key
  choose t' ht' using key'
  have hinv : ∀ a, t' (t a) = a := fun a => by
    obtain ⟨p, hpa⟩ := hn a
    have hpt := ht' _ (mem_image_of_mem h.symm (ht a (mem_image_of_mem h hpa)))
    rw [h.symm_apply_apply] at hpt
    exact hc.disjoint.eq (not_disjoint_iff.2 ⟨p, hpt, hpa⟩)
  have hinv' : ∀ b, t (t' b) = b := fun b => by
    obtain ⟨q, hqb⟩ := hn' b
    have hqt := ht _ (mem_image_of_mem h (ht' b (mem_image_of_mem h.symm hqb)))
    rw [h.apply_symm_apply] at hqt
    exact hc'.disjoint.eq (not_disjoint_iff.2 ⟨q, hqt, hqb⟩)
  refine ⟨⟨t, t', hinv, hinv'⟩, fun a => Subset.antisymm (ht a) fun q hq => ?_⟩
  have hq' := ht' _ (mem_image_of_mem h.symm hq)
  exact ⟨h.symm q, hinv a ▸ hq', h.apply_symm_apply q⟩

namespace DiscDatum

variable {c d : ℕ × List (List ℕ)} {D E : DiscDatum}

/-- The pieces match along a homeomorphism of the banded lists that carries the colours by a
bijection and has a sign. -/
def PieceMatching : Prop :=
  ∀ (c d : ℕ × List (List ℕ)) (D E : DiscDatum), IsTopologicalHaken (tetrahedraSpace c) →
    IsTopologicalHaken (tetrahedraSpace d) → isDecomposition c D = true →
    isDecomposition d E = true →
    ∀ (h : (bandedInput D).space ≃ₜ (bandedInput E).space)
      (τ : Fin (colourComponents D).length ≃ Fin (colourComponents E).length) (e : Bool),
      0 < (colourComponents D).length → (∀ a, h '' colourSet D a = colourSet E (τ a)) →
      HasSign (bandedInput D) (bandedInput E) h e →
      ∃ π : Fin (pieceLists D).length ≃ Fin (pieceLists E).length,
        ∀ i : Fin (pieceLists D).length,
          RecolouredHomeo (((code D).2[(i : ℕ)]'(by simp [code]), (code E).2[(π i : ℕ)]'(by
            simp [code])), List.ofFn fun a => (τ a : ℕ), e)

/-- A homeomorphism of signed listed manifolds has a sign. -/
theorem exists_hasSign_bandedInput (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hd : IsTopologicalHaken (tetrahedraSpace d)) (hD : isDecomposition c D = true)
    (hE : isDecomposition d E = true) (h : (bandedInput D).space ≃ₜ (bandedInput E).space) :
    ∃ e, HasSign (bandedInput D) (bandedInput E) h e := by
  obtain ⟨hP, hB, hs, hX, -⟩ := exists_banded_of_isDecomposition hc hD
  obtain ⟨hQ, hB', hs', hY, -⟩ := exists_banded_of_isDecomposition hd hE
  have := hX.1
  have := hX.2.1
  have := hY.1
  have := hY.2.1
  have hR := isTetrahedronList_bandedList hP hB
  have hR' := isTetrahedronList_bandedList hQ hB'
  simp only [isSigned, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hs hs'
  obtain ⟨O, hO⟩ := exists_isSignOrientation hR hX.2.2.1 hs.1
  obtain ⟨O', hO'⟩ := exists_isSignOrientation hR' hY.2.2.1 hs'.1
  obtain ⟨u, hu⟩ := exists_hasOrientationSign_interiorMap hX.2.2.1.toOther hO.1 hO'.1 h
  obtain ⟨g, hg⟩ := exists_sideHomeomorph hX.2.2.1 hY.2.2.1 h
  have hS := isSignedSurface_sideList hX.2.2.1 hs.1 hs.2
  have hS' := isSignedSurface_sideList hY.2.2.1 hs'.1 hs'.2
  have hue : (u : ℤ) = signOf (decide (u = 1)) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  exact ⟨_, hasSign_of_forall_degree (x := bandedInput D) (y := bandedInput E) hS hS' h g hg
    fun v v' hv hv' k hk => hue ▸ homologousRel_classChain_of_hasOrientationSign hR hR'
      hY.2.2.1 hs.1 hs'.1 hS hS' hO hO' hu hg hv hv' k hk⟩

/-- A piece without boundary has no sides. -/
theorem sideList_eq_nil {x : PieceInput} (hx : IsPiece x)
    (hbd : manifoldBoundary 3 x.space = ∅) : sideList x.1 = [] := by
  by_contra hne
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨-, h3, hle⟩ := hx.isSignedSurface.sorted u hu
  have ha := BoundarySign.getD_mem h3 0
  have hv : SameMember x.sides (u.getD 0 0) (u.getD 0 0) := ⟨hle _ ha, hle _ ha, u, hu, ha, ha⟩
  obtain ⟨b, hb, -⟩ :=
    (tetrahedraSpace_sideList hx.isTopologicalManifold).subset (labelVertex hv).2
  exact eq_empty_iff_forall_notMem.1 hbd b (hx.isTopologicalManifold.boundary_eq_other.subset hb)

/-- A decomposed manifold without colours has one piece. -/
theorem length_pieceLists_le_one (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true) (h0 : (colourComponents D).length = 0) :
    (pieceLists D).length ≤ 1 := by
  obtain ⟨hP, hB, -, hX, -⟩ := exists_banded_of_isDecomposition hc hD
  have hbd := (boundary_eq_empty_iff (isTetrahedronList_bandedList hP hB) hX.2.2.1).2 h0
  have hbands : D.2.1 = [] := by
    by_contra hne
    have i : Fin (bandedDiscs hP hB).num := ⟨0, List.length_pos_of_ne_nil hne⟩
    exact eq_empty_iff_forall_notMem.1 hbd _
      (((bandedDiscs hP hB).band_mem_boundary (i, DiscSystem.rimPoint, 0)).2
        (by simp [DiscSystem.rimPoint]))
  have heq : bandedList D = D.1 := by
    show banded D.1 D.2.1 = D.1
    rw [hbands]
    exact Prod.ext rfl (by simp [banded])
  rw [heq] at hX
  have := hX.2.1
  by_contra hlt
  let i : Fin (pieceLists D).length := ⟨0, by omega⟩
  let j : Fin (pieceLists D).length := ⟨1, by omega⟩
  have hne : ∀ k, (pieceSet D k).Nonempty := fun k => by
    obtain ⟨r, hr, hir, -⟩ := exists_componentStart k
    obtain ⟨q, hq⟩ := (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
      (mem_of_mem_componentStarts hr)).nonempty
    exact ⟨((pieceEquiv hP (mem_of_mem_componentStarts hr) hir).symm ⟨q, hq⟩).1,
      Subtype.prop _⟩
  obtain ⟨p, hp⟩ := hne j
  have hpi : p ∈ pieceSet D i :=
    ((isClopen_pieceSet hP i).eq_univ (hne i)).symm.subset (mem_univ p)
  exact absurd (eq_of_mem_pieceSet hpi hp) (by simp [i, j, Fin.ext_iff])

/-- The one piece of a decomposed manifold without colours is the manifold, and has no sides. -/
theorem exists_code_eq_of_closed (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true) (h0 : (colourComponents D).length = 0) :
    ∃ x, (code D).2 = [x] ∧ IsPiece x ∧ sideList x.1 = [] ∧
      Nonempty (x.space ≃ₜ tetrahedraSpace c) := by
  obtain ⟨hpos, hpc⟩ := exists_homeomorph_piece_of_closed hc hD h0
  have hle := length_pieceLists_le_one hc hD h0
  have hlen : (code D).2.length = 1 := by simp [code]; omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨r, hr, hir, hxr⟩ := exists_pieceOf (D := D) ⟨0, hpos⟩ ⟨0, by omega⟩ rfl
  obtain ⟨f⟩ := hpc _ r (mem_of_mem_componentStarts hr) hir
  obtain rfl : x = pieceOf D r := by simpa [hx] using hxr
  have hpiece := isPiece_of_mem_code hc hD (isTopologicalManifold_list hc hD)
    (x := pieceOf D r) (by simp [hx])
  refine ⟨_, hx, hpiece, sideList_eq_nil hpiece ?_, ⟨f⟩⟩
  obtain ⟨hP, hB, -, hX, ⟨g⟩⟩ := exists_banded_of_isDecomposition hc hD
  rw [← Canon.image_manifoldBoundary (f.trans g.symm).symm,
    (boundary_eq_empty_iff (isTetrahedronList_bandedList hP hB) hX.2.2.1).2 h0, image_empty]

/-- **Homeomorphic manifolds have matched codes.** -/
theorem isMatched_of_homeomorph (H : PieceMatching) {c d : ℕ × List (List ℕ)} {D E : DiscDatum}
    (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hd : IsTopologicalHaken (tetrahedraSpace d)) (hD : isDecomposition c D = true)
    (hE : isDecomposition d E = true) (h : tetrahedraSpace c ≃ₜ tetrahedraSpace d) :
    ColouredCode.IsMatched RecolouredHomeo (code D) (code E) := by
  obtain ⟨hP, hB, -, hX, ⟨g⟩⟩ := exists_banded_of_isDecomposition hc hD
  obtain ⟨hQ, hB', -, hY, ⟨g'⟩⟩ := exists_banded_of_isDecomposition hd hE
  have hR := isTetrahedronList_bandedList hP hB
  have hR' := isTetrahedronList_bandedList hQ hB'
  let h' : (bandedInput D).space ≃ₜ (bandedInput E).space := g.trans (h.trans g'.symm)
  obtain ⟨τ, hτ⟩ := (isBoundaryColouring_colourSet (D := D) hX.2.2.1).exists_equiv_image
    (isBoundaryColouring_colourSet (D := E) hY.2.2.1) (isPreconnected_colourSet hR)
    (isPreconnected_colourSet hR') (colourSet_nonempty hR) (colourSet_nonempty hR') h'
  have hgenus : ∀ a, listedEuler (colourComponents D)[a] =
      listedEuler (colourComponents E)[τ a] := fun a => by
    obtain ⟨r, hr, ha⟩ := exists_colourComponent a
    obtain ⟨s, hs, hb⟩ := exists_colourComponent (τ a)
    have hr := mem_of_mem_componentStarts hr
    have hs := mem_of_mem_componentStarts hs
    obtain ⟨hK, hKn⟩ := componentList_sideList_spec hR hr
    obtain ⟨hL, hLn⟩ := componentList_sideList_spec hR' hs
    rw [ha, hb, listedEuler_eq_iff hK hKn hL hLn, ← eulerCharacteristic_colourSet hr ha,
      ← eulerCharacteristic_colourSet hs hb]
    exact eulerCharacteristic_eq_of_homeomorph ((h'.image _).trans (Homeomorph.setCongr (hτ a)))
  have hl1 : ∀ F : DiscDatum, (code F).1.length = (colourComponents F).length := fun F => by
    simp [code]
  have hl2 : ∀ F : DiscDatum, (code F).2.length = (pieceLists F).length := fun F => by
    simp [code]
  let τc := (finCongr (hl1 D)).trans (τ.trans (finCongr (hl1 E).symm))
  have hofFn : (List.ofFn fun a => (τc a : ℕ)) = List.ofFn fun a => (τ a : ℕ) :=
    List.ofFn_congr (hl1 D) _
  have hcode : ∀ a, (code D).1[a] = (code E).1[τc a] := fun a => by
    exact (List.getElem_map _).trans ((hgenus (finCongr (hl1 D) a)).trans (List.getElem_map _).symm)
  rcases Nat.eq_zero_or_pos (colourComponents D).length with h0 | hpos
  · have h0' : (colourComponents E).length = 0 :=
      (Fintype.card_fin _).symm.trans ((Fintype.card_congr τ.symm).trans
        ((Fintype.card_fin _).trans h0))
    obtain ⟨x, hx, hxp, hxs, ⟨f⟩⟩ := exists_code_eq_of_closed hc hD h0
    obtain ⟨y, hy, hyp, hys, ⟨f'⟩⟩ := exists_code_eq_of_closed hd hE h0'
    refine ⟨τc, finCongr (by rw [hx, hy]; rfl), true, hcode, fun i => ?_⟩
    have hxi : (code D).2[i] = x := by simp [hx]
    have hyi : ∀ j : Fin (code E).2.length, (code E).2[j] = y := fun j => by
      simp [hy]
    rw [hxi, hyi]
    refine ⟨f.trans (h.trans f'.symm), fun p u hu => ?_, fun G _ σ τ σ' τ' _ _ => ?_⟩
    · rw [show sideList (x.recolour _).1 = [] from hxs] at hu
      simp at hu
    · rw [PieceInput.sidePairing, PieceInput.sidePairing, pairing_eq_sum (hxp.recolour _).bounds,
        pairing_eq_sum hyp.bounds, hys, show sideList (x.recolour _).1 = [] from hxs]
      simp
  · obtain ⟨e, he⟩ := exists_hasSign_bandedInput hc hd hD hE h'
    obtain ⟨π, hπ⟩ := H c d D E hc hd hD hE h' τ e hpos hτ he
    refine ⟨τc, (finCongr (hl2 D)).trans (π.trans (finCongr (hl2 E).symm)), e, hcode,
      fun i => ?_⟩
    rw [hofFn]
    exact hπ (finCongr (hl2 D) i)

end DiscDatum

end LowDimensionalTopology
