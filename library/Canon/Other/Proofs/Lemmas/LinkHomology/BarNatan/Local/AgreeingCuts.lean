import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingMotions
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.PlacedCuts
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# Pairs of cuts of surfaces that agree over a disc

If two surfaces agree over the closed disc of a column of each and pairs of cuts of the two
columns number the rim alike at the first time, they do so at every time, and every pair of cuts
of one column is matched by one of the other with the same fillings of the disc.

## Main results

* `LinkCobordism.AgreeOn.holeAt_heq`, `LinkCobordism.AgreeOn.exists_columnCut`;
* `LinkCobordism.AgreeOn.exists_section`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.AgreeOn

open BarNatan

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c : ℝ × ℝ} {r a b t : ℝ} {X Y X' Y' : DrawnDiagram}
  (h : AgreeOn T T' (roundDisc c r) (Icc a b)) (hcol : T.IsColumn c r a b)
  (hcol' : T'.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hX' : T'.IsSliceAt a X'.link)
  {K : T.ColumnCut c r a b X.drawing Y.drawing} {K' : T'.ColumnCut c r a b X'.drawing Y'.drawing}
  (hn : K.numEnds K.discHole = K'.numEnds K'.discHole)
  (hrim : HEq (K.hole K.discHole) (K'.hole K'.discHole))

include h hcol hcol' hX hX' hn hrim

/-- Pairs of cuts that number the rim alike at the first time do so at each time of general
position. -/
theorem holeAt_heq (ht : t ∈ Icc a b) (hg : T.IsGenericOver t univ)
    (hg' : T'.IsGenericOver t univ) :
    HEq (K.holeAt t K.discHole) (K'.holeAt t K'.discHole) := by
  rcases ht.1.eq_or_lt with rfl | hat
  · rwa [K.holeAt_start, K'.holeAt_start]
  obtain ⟨N⟩ := (hcol.restrict le_rfl hat ht.2 hcol.generic_start hg).exists_motion
    (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp (Icc_subset_Icc le_rfl ht.2 hpt))
    K.roundDisc_subset
  obtain ⟨N'⟩ := (hcol'.restrict le_rfl hat ht.2 hcol'.generic_start hg').exists_motion
    (fun p hp hpt => K'.shadow_mem hX' hcol'.lt.le hp (Icc_subset_Icc le_rfl ht.2 hpt))
    K'.roundDisc_subset
  have hN := (K.moved N hcol hX le_rfl hat.le ht.2 hcol.generic_start hX X.drawing).2.1 K.discHole
  have hN' := (K'.moved N' hcol' hX' le_rfl hat.le ht.2 hcol'.generic_start hX'
    X'.drawing).2.1 K'.discHole
  simp only [ColumnMotion.spaceAt_start, id_eq] at hN hN'
  have he := K.isPiece.isHoleList K.discHole
  rw [K.region_hole_disc] at he
  have hsame : ∀ j, N.spaceMap (K.hole K.discHole j).1 = N'.spaceMap (K.hole K.discHole j).1 :=
    fun j => AgreeOn.spaceMap_eq_of_isRimList (h.mono (Icc_subset_Icc le_rfl ht.2)) hat.le hX N N'
      N'.mem_roundDisc_iff he
      (fun u x => and_congr (N.mem_roundDisc_iff u x) (not_congr (N.mem_openRoundDisc_iff u x)))
      (fun u x => and_congr (N'.mem_roundDisc_iff u x) (not_congr (N'.mem_openRoundDisc_iff u x)))
      j (Link.IsRimList.mem_roundDisc he j) (K.hole_notMem _ j)
  refine Function.hfunext (congrArg Fin hn) fun j j' hj => heq_of_eq ?_
  have key : ∀ {n n' : ℕ} {f : Fin n → PictureEnd} {f' : Fin n' → PictureEnd}, n = n' →
      HEq f f' → ∀ {i i'}, HEq i i' → f i = f' i' := by
    rintro n _ f f' rfl hf i i' hi
    rw [eq_of_heq hf, eq_of_heq hi]
  have hjj' := key hn hrim hj
  refine Prod.ext ?_ (show (K.hole K.discHole j).2 = (K'.hole K'.discHole j').2 from
    congrArg Prod.snd hjj')
  exact (hN j).symm.trans ((hsame j).trans ((congrArg (fun e : PictureEnd => N'.spaceMap e.1)
    hjj').trans (hN' j')))

/-- A section of one pair of cuts is matched by one of the other with the same filling of the
disc, in any drawing. -/
theorem exists_section {W W' : DrawnDiagram} (S : K.Section t W) (hW' : T'.IsSliceAt t W'.link) :
    ∃ S' : K'.Section t W', S.discFilling.Same S'.discFilling := by
  have hg' := hW'.isGenericOver_univ W'.drawing.generic
  have hag := h.agreesOn S.isSliceAt hW' S.time_mem
  obtain ⟨F, hF⟩ := Link.HoleFilling.Same.exists_filling
    (S.discFilling.ofAgreesOn hag Subset.rfl) hn
    (h.holeAt_heq hcol hcol' hX hX' hn hrim S.time_mem S.isGenericOver hg')
  obtain ⟨S', rfl⟩ := K'.exists_section_filled hcol' hX' S.time_mem hW' hg' F
  exact ⟨S', (S.discFilling.same_ofAgreesOn hag Subset.rfl).trans hF⟩

omit hn hrim in
/-- A pair of cuts of one column is matched by one of the other with the same fillings of the
disc, in any drawings. -/
theorem exists_columnCut (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hY : T.IsSliceAt b Y.link) (hY' : T'.IsSliceAt b Y'.link) :
    ∃ K' : T'.ColumnCut c r a b X'.drawing Y'.drawing,
      HEq (K.hole K.discHole) (K'.hole K'.discHole) ∧
      HEq (fun j => Prod.map K.motion.spaceMap id (K.hole K.discHole j))
        (fun j => Prod.map K'.motion.spaceMap id (K'.hole K'.discHole j)) ∧
      (K.placedFilling K.discHole).Same (K'.placedFilling K'.discHole) ∧
      (K.placedFilling' K.discHole).Same (K'.placedFilling' K'.discHole) := by
  have he := K.isPiece.isHoleList K.discHole
  rw [K.region_hole_disc] at he
  obtain ⟨K₁, -, hn, hK₁⟩ := hcol'.exists_columnCut_of_rim hX' hY' X'.drawing Y'.drawing 0
    ((h.agreesOn hX hX' (left_mem_Icc.2 hcol.lt.le)).isRimList he sdiff_subset)
  have hrim₁ : HEq (K.hole K.discHole) (K₁.hole K₁.discHole) :=
    Function.hfunext (congrArg Fin hn) fun j j' hj => heq_of_eq ((hK₁ j).symm.trans
      (congrArg _ (Fin.ext ((Fin.heq_ext_iff hn).1 hj))))
  obtain ⟨S, hS⟩ := h.exists_section hcol hcol' hX hX' (K' := K₁) hn hrim₁ (K.start hcol hX) hX'
  obtain ⟨S₂, hS₂⟩ := h.exists_section hcol hcol' hX hX' (K' := K₁) hn hrim₁ (K.finish hcol hY) hY'
  have hstart : HEq (K.hole K.discHole)
      ((S.columnCut S₂ hcol' hX' hcol.lt).hole (S.columnCut S₂ hcol' hX' hcol.lt).discHole) :=
    hrim₁.trans (heq_of_eq (congrFun K₁.holeAt_start K₁.discHole).symm)
  refine ⟨S.columnCut S₂ hcol' hX' hcol.lt, hstart, ?_, ?_, ?_⟩
  · exact h.holeAt_heq hcol hcol' hX hX' (K' := S.columnCut S₂ hcol' hX' hcol.lt) hn hstart
      (right_mem_Icc.2 hcol.lt.le) hcol.generic_end hcol'.generic_end
  · exact ⟨hn, hS.2⟩
  · exact ⟨hn, hS₂.2⟩

end Canon.LinkCobordism.AgreeOn

end
