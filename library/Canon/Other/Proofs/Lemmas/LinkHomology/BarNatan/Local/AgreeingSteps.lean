import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingColumns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.TransferredCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.AgreeingCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerCut

/-!
# One step of surfaces that agree over a disc

Let two surfaces agree over the closed disc of a column of each over the whole time. An elementary
column of one inside the open disc is one of the other, and between sections with the same
fillings of the disc both have as value the map given by one map over the disc.

## Main results

* `LinkCobordism.AgreeOn.exists_step`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.AgreeOn

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c c' : ℝ × ℝ} {r r' s t : ℝ} {X Y X' Y' W W₂ W' W₂' : DrawnDiagram}
  (h : AgreeOn T T' (roundDisc c r) (Icc 0 1)) (hcol : T.IsColumn c r 0 1)
  (hcol' : T'.IsColumn c r 0 1) (hX : T.IsSliceAt 0 X.link) (hX' : T'.IsSliceAt 0 X'.link)
  {K : T.ColumnCut c r 0 1 X.drawing Y.drawing} {K' : T'.ColumnCut c r 0 1 X'.drawing Y'.drawing}
  (hn : K.numEnds K.discHole = K'.numEnds K'.discHole)
  (hrim : HEq (K.hole K.discHole) (K'.hole K'.discHole))

include h hcol hcol' hX hX' hn hrim

/-- **An elementary column inside the disc** gives both surfaces the map of one map over the
disc. -/
theorem exists_step (S : K.Section s W) (S₂ : K.Section t W₂) (S' : K'.Section s W')
    (S₂' : K'.Section t W₂') (hS : S.discFilling.Same S'.discFilling)
    (hS₂ : S₂.discFilling.Same S₂'.discFilling) {d : ℤ}
    (hel : T.IsElementaryColumn c' r' s t d) (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (hgen : ∀ J : T.ColumnCut c' r' s t W.drawing W₂.drawing,
      ∃ g : J.discBracket ⟶ J.discBracket', IsDegreeGenerator (d + J.signShift) g) :
    ∃ (f : S.discBracket ⟶ S₂.discBracket) (f' : S'.discBracket ⟶ S₂'.discBracket), HEq f f' ∧
      IsHomogeneousMap
        (d + ((S.tangle K.discHole).signSum - (S₂.tangle K.discHole).signSum)) f ∧
      T.HasValue s W t W₂ (S.map S₂ f) ∧ T'.HasValue s W' t W₂' (S'.map S₂' f') := by
  have hsub : Icc s t ⊆ Icc 0 1 := hel.subset
  have hst : s < t := hel.lt
  have hel' := h.isElementaryColumn hcol' hin hel
  have hsmall : roundDisc c' r' ⊆ roundDisc c r := fun P hP => le_of_lt (α := ℝ) (hin hP)
  obtain ⟨J⟩ := hel.toIsColumn.exists_columnCut S.isSliceAt S₂.isSliceAt W.drawing W₂.drawing
  obtain ⟨J', hrimJ, hrimJ₂, hfill, hfill₂⟩ := ((h.mono hsub).mono_set hsmall).exists_columnCut
    hel.toIsColumn hel'.toIsColumn S.isSliceAt S'.isSliceAt J S₂.isSliceAt S₂'.isSliceAt
  obtain ⟨g, hg⟩ := hgen J
  obtain ⟨m, ρ, E, cE, cE₂, hρ, hsame, -, hall, M, C, C₂, rfl, rfl, hρne, hkeep, hcirc, hmap⟩ :=
    S.exists_innerCut S₂ hcol hX hel.toIsColumn hin J
  obtain ⟨m', ρ', E', cE', cE₂', hρ', -, -, hall', M', C', C₂', rfl, rfl, hρne', hkeep', hcirc',
    hmap'⟩ := S'.exists_innerCut S₂' hcol' hX' hel'.toIsColumn hin J'
  obtain ⟨g', hgg, hg'⟩ : ∃ g' : J'.discBracket ⟶ J'.discBracket', HEq g g' ∧
      IsDegreeGenerator (d + J'.signShift) g' := by
    have key : ∀ {n n'} {U U₂ : VirtualTangleDiagram n} {U' U₂' : VirtualTangleDiagram n'}
        (hU : U.IsPlanar) (hU₂ : U₂.IsPlanar) (hU' : U'.IsPlanar) (hU₂' : U₂'.IsPlanar),
        n = n' → HEq U U' → HEq U₂ U₂' →
        ∀ (v : U.bracket ℤ hU ⟶ U₂.bracket ℤ hU₂),
          IsDegreeGenerator (d + (U.signSum - U₂.signSum)) v →
          ∃ v' : U'.bracket ℤ hU' ⟶ U₂'.bracket ℤ hU₂', HEq v v' ∧
            IsDegreeGenerator (d + (U'.signSum - U₂'.signSum)) v' := by
      rintro n _ U U₂ U' U₂' hU hU₂ hU' hU₂' rfl hh hh₂ v hv
      obtain rfl := eq_of_heq hh
      obtain rfl := eq_of_heq hh₂
      exact ⟨v, HEq.rfl, hv⟩
    exact key _ _ _ _ hfill.1 hfill.2.1 hfill₂.2.1 g hg
  obtain ⟨f₁, hf₁, hgf₁, hmapg⟩ := hall g
  obtain ⟨f₁', hf₁', -, hmapg'⟩ := hall' g'
  obtain ⟨hlist, hlist₂, hpart, hpart₂⟩ :
      HEq (J.hole (ρ 0)) (J'.hole (ρ' 0)) ∧
      HEq (fun x => Prod.map J.motion.spaceMap id (J.hole (ρ 0) x))
        (fun x => Prod.map J'.motion.spaceMap id (J'.hole (ρ' 0) x)) ∧
      (J.placedFilling (ρ 0)).Same (J'.placedFilling (ρ' 0)) ∧
      (J.placedFilling' (ρ 0)).Same (J'.placedFilling' (ρ' 0)) := by
    rw [hρ, hρ']
    exact ⟨hrimJ, hrimJ₂, hfill, hfill₂⟩
  have hcross : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {X Y : DrawnDiagram}
      (J : T.ColumnCut c' r' s t X.drawing Y.drawing) (z), z ≠ J.discHole →
      ∃ P, J.region.hole z = .crossing P := fun J z hz => by
    induction z using Fin.addCases with
    | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hz
    | right x => exact ⟨_, J.region_hole_outside x⟩
  obtain ⟨f', hff', hsign⟩ := exists_map_slot_eq (C := C) (C₂ := C₂) (C' := C') (C₂' := C₂')
    (h.mono hsub) hst.le hin W'.drawing S.isSliceAt S₂.isSliceAt S'.isSliceAt S₂'.isSliceAt M M'
    hkeep hkeep' hS hS₂ (h.holeAt_heq hcol hcol' hX hX' hn hrim S.time_mem S.isGenericOver
      S'.isGenericOver)
    (h.holeAt_heq hcol hcol' hX hX' hn hrim S₂.time_mem S₂.isGenericOver S₂'.isGenericOver)
    hcirc hcirc' (fun i => hmap (ρ i)) (fun i => hmap' (ρ' i))
    (i₀ := 0) (i₀' := 0) (by rw [hρ, J.region_hole_disc]) (by rw [hρ', J'.region_hole_disc])
    (fun i hi => hcross J _ (hρne i hi)) (fun i hi => hcross J' _ (hρne' i hi))
    hlist hlist₂ hpart hpart₂ (g := f₁) (g' := f₁') (hf₁.trans (hgg.trans hf₁'.symm))
  refine ⟨_, f', hff', ?_, ?_, ?_⟩
  · refine C.cut.isHomogeneousMap_map_slot C₂.cut _ _ ?_
    have hshift : J.signShift =
        (S.tangle K.discHole).signSum - (S₂.tangle K.discHole).signSum := by
      refine Eq.trans ?_ (C.cut.signSum_sub_eq C₂.cut (i₀ := 0) fun i hi => hsame i hi).symm
      show _ = (J.tangle (ρ 0)).signSum - (J.tangle' (ρ 0)).signSum
      rw [hρ]
    exact hshift ▸ (hgf₁ _ hg).isHomogeneous
  · have hv := (ColumnTheory.HasValueWithin.refl (Θ := formalKhTheory) (P := fun _ _ _ _ => True)
      S.isSliceAt).step hel
      trivial S₂.isSliceAt J ⟨g, hg, rfl⟩
    rwa [Category.id_comp, hmapg] at hv
  · have hv := (ColumnTheory.HasValueWithin.refl (Θ := formalKhTheory) (P := fun _ _ _ _ => True)
      S'.isSliceAt).step hel'
      trivial S₂'.isSliceAt J' ⟨g', hg', rfl⟩
    rw [Category.id_comp, hmapg'] at hv
    have hmap₂ := (S'.columnCut S₂' hcol' hX' hst).map_congr (g := f')
      (hsign.imp (fun e => ⟨Homotopy.ofEq e⟩) fun e => ⟨Homotopy.ofEq e⟩)
    change T'.HasValue s W' t W₂' ((S'.columnCut S₂' hcol' hX' hst).map f')
    rw [← hmap₂]
    exact hv

end Canon.LinkCobordism.AgreeOn

end
