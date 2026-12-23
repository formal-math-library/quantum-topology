import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ValueFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove

/-!
# Only zero kills the disoriented composites at a third move

Under a comparison by a linear functor that forgets no value an entry made of a formal one is
killed by no more scalars than the value of the formal one. So only zero kills the edges and those
composites of edges with formal entries that fix the coefficients of the maps of a third move.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.eq_zero_of_smul_edgeMap`;
* `Canon.ClarkMorrisonWalker.FormalComparison.eq_zero_of_smul_threeLayer`,
  `Canon.ClarkMorrisonWalker.FormalComparison.eq_zero_of_smul_threeStraight` and the same for the
  second configuration.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [BarNatan.IsValueFaithful G]
  [G.Linear R]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

namespace FormalComparison

variable (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

omit [BarNatan.IsValueFaithful G] in
/-- A scalar that kills the entry of a formal morphism kills what the functor makes of it. -/
theorem map_smul_eq_zero_of_smul_entry {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {x : LinkHomology.StateHom R hD hD' B B'} {c : R}
    (h : c • κ.entry κ' x = 0) : G.map (c • x) = 0 := by
  rw [← entry_smul, entry, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero] at h
  exact h

/-- Only zero kills an edge followed by an isomorphism. -/
private theorem eq_zero_of_smul_edgeMap_comp {S T : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (h : S ⋖ T) {y : LinkHomology.StateHom R hD hD' T B'}
    (hy : IsIso y) {c : R} (hc : c • (edgeMap ω D S T ≫ κ.entry κ' y) = 0) : c = 0 := by
  rw [← κ.entry_edgeMatrix S T, ← entry_comp] at hc
  have hc' := κ.map_smul_eq_zero_of_smul_entry κ' hc
  rw [← Linear.smul_comp, G.map_comp, Preadditive.IsIso.comp_right_eq_zero] at hc'
  exact eq_zero_of_smul_edgeEntry R h (BarNatan.IsValueFaithful.localValue_eq_zero _ hc')

/-- Only zero kills an isomorphism followed by an edge. -/
private theorem eq_zero_of_smul_comp_edgeMap {B : Finset (Fin D.numCrossings)}
    {S T : Finset (Fin D'.numCrossings)} (h : S ⋖ T) {y : LinkHomology.StateHom R hD hD' B S}
    (hy : IsIso y) {c : R} (hc : c • (κ.entry κ' y ≫ edgeMap ω D' S T) = 0) : c = 0 := by
  rw [← κ'.entry_edgeMatrix S T, ← entry_comp] at hc
  have hc' := κ.map_smul_eq_zero_of_smul_entry κ' hc
  rw [← Linear.comp_smul, G.map_comp, Preadditive.IsIso.comp_left_eq_zero] at hc'
  exact eq_zero_of_smul_edgeEntry R h (BarNatan.IsValueFaithful.localValue_eq_zero _ hc')

include κ in
/-- Only zero kills an edge of the disoriented cube. -/
theorem eq_zero_of_smul_edgeMap {S T : Finset (Fin D.numCrossings)} (h : S ⋖ T) {c : R}
    (hc : c • edgeMap (R := R) ω D S T = 0) : c = 0 := by
  rw [← κ.entry_edgeMatrix S T] at hc
  exact eq_zero_of_smul_edgeEntry R h (BarNatan.IsValueFaithful.localValue_eq_zero (G := G) _
    (κ.map_smul_eq_zero_of_smul_entry κ hc))

section three

variable (M : ReidemeisterThreeData D D')

/-- Only zero kills an edge followed by the formal entry in the layer of the isotopy. -/
theorem eq_zero_of_smul_threeLayer {S T : Finset (Fin D.numCrossings)} (h : S ⋖ T)
    (hT : M.crossingC ∈ T) {c : R}
    (hc : c • (edgeMap ω D S T ≫ κ.entry κ' (linkEntry R hD hD' T
      (T.image (Triangle.ofThree M).position)
      (M.rightLink T (T.image (Triangle.ofThree M).position)))) = 0) : c = 0 :=
  κ.eq_zero_of_smul_edgeMap_comp κ' h (M.isIso_linkEntry_rightLink_layer R hD hD' hT) hc

/-- At a straight state only zero kills the edge into the layer of the isotopy followed by the
formal entry there, and the formal entry into the bigon followed by its edge. -/
theorem eq_zero_of_smul_threeStraight {B : Finset (Fin D.numCrossings)}
    (hB : (Triangle.ofThree M).IsStraight B) (c : R) :
    (c • (edgeMap ω D B (insert M.crossingC B) ≫ κ.entry κ' (linkEntry R hD hD'
        (insert M.crossingC B) ((insert M.crossingC B).image (Triangle.ofThree M).position)
        (M.rightLink (insert M.crossingC B)
          ((insert M.crossingC B).image (Triangle.ofThree M).position)))) = 0 → c = 0) ∧
    (c • (κ.entry κ' (linkEntry R hD hD' B
        (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position)
        (M.rightLink B (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position))) ≫
      edgeMap ω D' (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position)
        ((insert M.crossingB B).image (Triangle.ofThree M).position)) = 0 → c = 0) := by
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 hB
  refine ⟨κ.eq_zero_of_smul_threeLayer κ' M (Finset.covBy_insert hc) (Finset.mem_insert_self _ _),
    κ.eq_zero_of_smul_comp_edgeMap κ' ?_ ?_⟩
  · rw [three_toggle_eq M hB]
    have e : insert M.crossingB B = insert M.crossingA (insert M.crossingB (B.erase M.crossingA)) :=
      by rw [Finset.insert_comm, Finset.insert_erase ha]
    rw [e, Finset.image_insert (Triangle.ofThree M).position M.crossingA]
    refine Finset.covBy_insert ?_
    rw [(Triangle.ofThree M).position.injective.mem_finset_image]
    simp [M.crossing_ne.1]
  · have e : ((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position =
        insert (M.samePlace M.crossingB)
          ((B.image M.samePlace).erase (M.samePlace M.crossingA)) := by
      rw [three_toggle_eq M hB, Finset.image_insert]
      exact congrArg (insert _) (Finset.image_erase M.samePlace_injective B M.crossingA)
    rw [e]
    exact M.isIso_linkEntry_rightLink_bigon R hD hD' hc ha hb

end three

section mirrorThree

variable (M : ReidemeisterThreeData D.mirror D'.mirror)

/-- Only zero kills the formal mirrored entry in the layer of the isotopy followed by an edge. -/
theorem eq_zero_of_smul_mirrorThreeLayer {S T : Finset (Fin D.numCrossings)} (h : S ⋖ T)
    (hS : (Triangle.ofMirrorThree M).InIsotopyLayer S) {c : R}
    (hc : c • (κ'.entry κ (mirrorEntry R hD' hD (S.image (Triangle.ofMirrorThree M).position) S
      (M.rightLink (Sᶜ : Finset (Fin D.numCrossings))
        ((S.image (Triangle.ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) ≫
      edgeMap ω D S T) = 0) : c = 0 :=
  κ'.eq_zero_of_smul_comp_edgeMap κ h (M.isIso_mirrorEntry_rightLink_layer R hD hD'
    ((mirrorThree_inIsotopyLayer_iff M).1 hS) (mirrorThree_compl_image M S)) hc

/-- At a straight state only zero kills the formal mirrored entry in the layer of the isotopy
followed by the edge out of it, and the edge into the bigon followed by its formal entry. -/
theorem eq_zero_of_smul_mirrorThreeStraight {J : Finset (Fin D.numCrossings)}
    (hJ : (Triangle.ofMirrorThree M).IsStraight J) (c : R) :
    (c • (κ'.entry κ (mirrorEntry R hD' hD
        ((J.erase (Triangle.ofMirrorThree M).c).image (Triangle.ofMirrorThree M).position)
        (J.erase (Triangle.ofMirrorThree M).c)
        (M.rightLink ((J.erase (Triangle.ofMirrorThree M).c)ᶜ : Finset (Fin D.numCrossings))
          (((J.erase (Triangle.ofMirrorThree M).c).image (Triangle.ofMirrorThree M).position)ᶜ :
            Finset (Fin D'.numCrossings)))) ≫
      edgeMap ω D (J.erase (Triangle.ofMirrorThree M).c) J) = 0 → c = 0) ∧
    (c • (edgeMap ω D'
        ((J.erase (Triangle.ofMirrorThree M).b).image (Triangle.ofMirrorThree M).position)
        (((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position) ≫
      κ'.entry κ (mirrorEntry R hD' hD
        (((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position) J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          ((((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position)ᶜ :
            Finset (Fin D'.numCrossings))))) = 0 → c = 0) := by
  obtain ⟨hc, ha, hb⟩ := (mirrorThree_isStraight_iff M).1 hJ
  have hcJ : (Triangle.ofMirrorThree M).c ∈ J := by simpa using hc
  have hbJ : (Triangle.ofMirrorThree M).b ∈ J := by simpa using hb
  have haJ : (Triangle.ofMirrorThree M).a ∉ J := by simpa using ha
  refine ⟨κ.eq_zero_of_smul_mirrorThreeLayer κ' M ?_
    ((mirrorThree_inIsotopyLayer_iff M).2 (by simp)), κ'.eq_zero_of_smul_edgeMap_comp κ ?_ ?_⟩
  · exact Finset.erase_covBy hcJ
  · have e : (Triangle.ofMirrorThree M).toggle J = insert (Triangle.ofMirrorThree M).a
        (J.erase (Triangle.ofMirrorThree M).b) := by
      refine compl_injective ((mirrorThree_compl_toggle M hJ).trans ?_)
      rw [Finset.compl_insert, Finset.compl_erase, Finset.erase_insert_of_ne]
      exact fun e => haJ (e ▸ hbJ)
    rw [e, Finset.image_insert]
    refine Finset.covBy_insert ?_
    rw [(Triangle.ofMirrorThree M).position.injective.mem_finset_image]
    exact fun h => haJ (Finset.mem_of_mem_erase h)
  · refine M.isIso_mirrorEntry_rightLink_bigon R hD hD' hc ha hb ?_
    rw [mirrorThree_compl_image M, mirrorThree_compl_toggle M hJ]
    exact (Finset.image_insert M.samePlace _ _).trans
      (congrArg (insert _) (Finset.image_erase M.samePlace_injective _ _))

end mirrorThree

end FormalComparison

end Canon.ClarkMorrisonWalker
