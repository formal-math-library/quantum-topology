import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EscapingComponents
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedFilling
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RegularColumnMoves
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimRenumber
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowStretches

/-!
# The codes over the disc of a window without critical points

In a window without critical points over the disc the events outside the disc leave the code over
it alone, and those inside change it by moves. So the numbered ends over the rim at one time go
along the surface to numbered ends at the other, in one way only, and the codes over the disc with
these ends are equivalent by moves. Components go on leaving the disc.

## Main results

* `LinkCobordism.IsWindow.exists_rimMotion_from`, `LinkCobordism.IsWindow.exists_rimMotion_to`;
* `LinkCobordism.IsWindow.exists_notMem_of_regular`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b s t : ℝ}

variable (T c r) in
/-- From the time `s` to `t` all components go on leaving the disc, and each numbering of the ends
over the rim goes along the surface to exactly one, with an equivalent code over the disc. -/
private def Carries (s t : ℝ) : Prop :=
  ∀ ⦃U V : Link⦄, T.IsSliceAt s U → T.IsSliceAt t V →
    ((∀ i, ∃ w, U.shadow i w ∉ roundDisc c r) → ∀ i, ∃ w, V.shadow i w ∉ roundDisc c r) ∧
      ∀ {m : ℕ} {e : Fin m → PictureEnd}, U.IsRimList c r e → ∃ e', V.IsRimList c r e' ∧
        T.IsRimMotion c r s t e e' ∧ (∀ e'', T.IsRimMotion c r s t e e'' → e'' = e') ∧
        ∀ (F : U.HoleFilling (.disc c r) e) (F' : V.HoleFilling (.disc c r) e'),
          F.code.MoveEquiv F'.code

/-- What is carried during two stretches is carried during both. -/
private theorem Carries.trans (hr : 0 < r) {z : ℝ} (hsz : s ≤ z) (hzt : z ≤ t)
    (hz : z ∈ Icc (0 : ℝ) 1) (hgz : T.IsGenericOver z univ) (h₁ : Carries T c r s z)
    (h₂ : Carries T c r z t) : Carries T c r s t := by
  intro U V hU hV
  obtain ⟨-, W, hW, -⟩ := T.exists_drawing_of_isGenericOver hz hgz
  obtain ⟨hesc, hrim⟩ := h₁ hU hW
  obtain ⟨hesc', hrim'⟩ := h₂ hW hV
  refine ⟨fun h => hesc' (hesc h), fun {m e} he => ?_⟩
  obtain ⟨ez, hez, hmz, huz, hfz⟩ := hrim he
  obtain ⟨e', he', hm', hu', hf'⟩ := hrim' hez
  refine ⟨e', he', hmz.trans hm' hsz hzt, fun e'' he'' => hu' e'' ?_, fun F F' => ?_⟩
  · choose hd ξ hξ hξs hξt hξm using he''
    obtain rfl : (fun j => (ξ j z, (e j).2)) = ez := huz _ fun j => ⟨rfl, ξ j,
      (hξ j).mono (Icc_subset_Icc le_rfl hzt), hξs j, rfl,
      fun τ hτ => hξm j τ ⟨hτ.1, hτ.2.trans hzt⟩⟩
    exact fun j => ⟨hd j, ξ j, (hξ j).mono (Icc_subset_Icc hsz le_rfl), rfl, hξt j,
      fun τ hτ => hξm j τ ⟨hsz.trans hτ.1, hτ.2⟩⟩
  · obtain ⟨G⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hW.isGeneric hgz)
      (fun _ _ h => (PictureHole.disc.inj h).2 ▸ hr) hez
    exact .trans _ _ _ (hfz F G) (hf' G F')

/-- Nothing happens at one time. -/
private theorem carries_refl (t : ℝ) : Carries T c r t t := by
  intro U V hU hV
  refine ⟨fun h i => ?_, fun {m e} he => ⟨e, ?_, isRimMotion_refl fun j => ⟨?_, he.sq_add_sq j⟩,
    fun e' he' => funext fun j => ?_, fun F F' =>
      (hU.isTangleIn_congr hV F.isTangleIn).moveEquiv F'.isTangleIn⟩⟩
  · obtain ⟨l, hl⟩ := Link.exists_range_subset_of_image_subset (hV.1.symm.trans hU.1).subset i
    obtain ⟨k, hk⟩ := Link.exists_range_subset_of_image_subset (hU.1.symm.trans hV.1).subset l
    obtain rfl : k = i := by
      obtain ⟨u, hu⟩ := (hl.trans hk) (mem_range_self (0 : ℝ))
      exact (V.eq_imp _ _ _ _ hu).1
    obtain ⟨w, hw⟩ := h l
    obtain ⟨w', hw'⟩ := hk (mem_range_self w)
    exact ⟨w', by rwa [Link.shadow, hw', ← Link.shadow]⟩
  · exact (hU.agreesOn hV).isRimList he fun P _ => mem_univ P
  · obtain ⟨i, u, hu, -⟩ := he.1 j
    exact hU.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  · obtain ⟨hd, ξ, -, hs, ht, -⟩ := he' j
    exact Prod.ext (ht.symm.trans hs) hd.symm

/-- A column without critical points carries. -/
private theorem carries_of_column (hT : T.IsFine) (hcol : T.IsColumn c r s t)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc s t → ¬ T.IsCriticalPoint p) : Carries T c r s t := by
  intro U V hU hV
  refine ⟨hcol.exists_notMem_of_regular (left_mem_Icc.2 hcol.lt.le) (right_mem_Icc.2 hcol.lt.le)
    (by rwa [uIcc_of_le hcol.lt.le]) hU hV, fun {m e} he => ?_⟩
  obtain ⟨DU, hDU⟩ := (hU.isGeneric hcol.generic_start).exists_isProjectionOf
  obtain ⟨DV, hDV⟩ := (hV.isGeneric hcol.generic_end).exists_isProjectionOf
  let X : DrawnDiagram := ⟨U, DU, hDU.nonempty_drawing.some⟩
  let Y : DrawnDiagram := ⟨V, DV, hDV.nonempty_drawing.some⟩
  obtain ⟨K, -, hm, hhole⟩ := hcol.exists_columnCut_of_rim (L := X.link) (L' := Y.link) hU hV
    X.drawing Y.drawing 0 he
  subst hm
  obtain rfl : K.hole (Fin.castAdd K.numOutside 0) = e := funext hhole
  refine ⟨fun j => Prod.map K.motion.spaceMap id (K.hole _ j), K.motion.isRimList_map hcol hU hV he,
    K.motion.isRimMotion_of_keeps hU hcol.lt.le
      (fun u y => ⟨K.motion.mem_openRoundDisc_iff u y, K.motion.mem_roundDisc_iff u y⟩) he
      he.notMem_openRoundDisc, fun e'' he'' => funext fun j => ?_, fun F F' => ?_⟩
  · obtain ⟨hd, ξ, hξ, hs, ht, hmem⟩ := he'' j
    refine Prod.ext ?_ hd.symm
    show (e'' j).1 = K.motion.spaceMap _
    rw [← ht, ← hs]
    exact (K.motion.spaceMap_eq_of_rimPath hU hcol.lt.le he hξ (fun τ hτ => (hmem τ hτ).1)
      fun τ hτ => ⟨le_of_eq (hmem τ hτ).2, fun h => h.ne (hmem τ hτ).2⟩).symm
  · have hfill := K.isFilling (Fin.castAdd K.numOutside 0)
    rw [K.region_hole_disc] at hfill
    have hfill' := K.isFilling' (Fin.castAdd K.numOutside 0)
    rw [K.region_hole_disc] at hfill'
    simp only [PictureHole.map] at hfill'
    exact .trans _ _ _ (F.isTangleIn.moveEquiv ⟨hfill.isPiece, hfill.isPositive_eq, hfill.isInward_eq⟩)
      (.trans _ _ _ (K.moveEquiv_of_regular hT hcol hU hV hreg)
        (Link.IsTangleIn.moveEquiv ⟨hfill'.isPiece, hfill'.isPositive_eq, hfill'.isInward_eq⟩
          F'.isTangleIn))

/-- A column apart from the disc of a window carries. -/
private theorem carries_of_apart (hw : T.IsWindow c r a b) {x : ℝ × ℝ} {r' : ℝ}
    (hcol : T.IsColumn x r' s t) (has : a ≤ s) (htb : t ≤ b)
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r)) : Carries T c r s t := by
  intro U V hU hV
  obtain ⟨ρ, M, hM⟩ := (hw.eventually_exists_motion_keeping hcol has htb hdisj).exists
  have hoff : ∀ P ∈ roundDisc c r, P ∉ openRoundDisc x r' := fun P hP h =>
    disjoint_right.1 hdisj hP (le_of_lt (α := ℝ) h)
  have hkeep : ∀ u y, ((M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      ((M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) :=
    fun u y => ⟨hM.1 u y, hM.2.1 u y⟩
  have hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc s t →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0 :=
    fun p hp hpt => hw.rim_transverse p hp (Icc_subset_Icc has htb hpt)
  refine ⟨fun h j => ?_, fun {m e} he => ?_⟩
  · by_contra! hin
    let ψ : Set (EuclideanSpace ℝ (Fin 3)) :=
      {y | M.planeMap.symm ((y 0, y 1) : ℝ × ℝ) ∉ roundDisc x r'}
    have hin' : ∀ w, M.planeMap.symm (V.shadow j w) ∈ roundDisc c r := fun w => by
      have hw' := hin w
      rw [← M.planeMap.apply_symm_apply (V.shadow j w)] at hw'
      exact (hkeep (t - s) (_, s)).2.1 hw'
    have hsymm : ∀ y, ((M.spaceMap.symm y 0, M.spaceMap.symm y 1) : ℝ × ℝ) =
        M.planeMap.symm (y 0, y 1) := fun y => by
      rw [M.planeMap.eq_symm_apply, ← M.spaceMap_shadow, M.spaceMap.apply_symm_apply]
    obtain ⟨i, hi⟩ := Link.exists_image_range_eq (L := V) (L' := U) M.spaceMap.symm (V := ψ)
      ((isCompact_roundDisc x r').isClosed.isOpen_compl.preimage
        (M.planeMap.symm.continuous.comp (by fun_prop)))
      (fun y hy => by
        rw [← M.spaceMap_mem_image_iff hcol.lt hU hV (x := M.spaceMap.symm y),
          M.spaceMap.apply_symm_apply]
        rw [hsymm]
        exact .inl fun h => hy (le_of_lt (α := ℝ) h))
      (i := j) (range_subset_iff.2 fun w => disjoint_right.1 hdisj (hin' w))
    obtain ⟨u, hu⟩ := h i
    obtain ⟨_, ⟨w, rfl⟩, hw'⟩ := hi.symm.subset (mem_range_self u)
    refine hu ?_
    show ((U.curve i u 0, U.curve i u 1) : ℝ × ℝ) ∈ _
    rw [← hw', hsymm]
    exact hin' w
  · refine ⟨fun j => Prod.map M.spaceMap id (e j),
      M.isRimList_map_of_keeps hcol.lt hU hV hw.radius_pos
        (fun P hP => .inl (hoff P (le_of_eq hP))) hrimT hM he,
      M.isRimMotion_of_keeps hU hcol.lt.le hkeep he fun j => hoff _ (he.mem_roundDisc j),
      fun e'' he'' => funext fun j => ?_, fun F F' => ?_⟩
    · obtain ⟨hd, ξ, hξ, hs, ht, hmem⟩ := he'' j
      refine Prod.ext ?_ hd.symm
      show (e'' j).1 = M.spaceMap _
      rw [← ht, ← hs]
      exact (M.spaceMap_eq_of_keptPath hU hcol.lt.le hkeep he hξ (fun τ hτ => (hmem τ hτ).1)
        (fun τ hτ => ⟨le_of_eq (hmem τ hτ).2, fun h => h.ne (hmem τ hτ).2⟩)
        fun τ hτ => hoff _ (le_of_eq (hmem τ hτ).2)).symm
    · exact (F.image M.spaceMap M.planeMap (M.isFilling_map_of_keeps hcol hU hV
        (fun P hP => .inl (hoff P hP)) hrimT hM F.isFilling)).isTangleIn.moveEquiv F'.isTangleIn

/-- A window without critical points over the disc carries from its first time to its last. -/
private theorem IsWindow.carries (hT : T.IsFine) (hw : T.IsWindow c r a b)
    (hga : T.IsGenericOver a univ) (hgb : T.IsGenericOver b univ)
    (hreg : ∀ p ∈ T.columnPiece c r a b, ¬ T.IsCriticalPoint p) : Carries T c r a b := by
  have hfin : {τ ∈ Icc a b | ¬ T.IsGenericOver τ univ}.Finite :=
    hT.finite.subset fun τ hτ => ⟨hw.subset hτ.1, hτ.2⟩
  have hinner : ∀ z ∈ hfin.toFinset, z ∈ Ioo a b := fun z hz => by
    obtain ⟨hz, hn⟩ := hfin.mem_toFinset.1 hz
    exact ⟨hz.1.lt_of_ne fun e => hn (e ▸ hga), hz.2.lt_of_ne fun e => hn (e.symm ▸ hgb)⟩
  have hgood : ∀ τ ∈ Icc a b, τ ∉ hfin.toFinset → T.IsGenericOver τ univ := fun τ hτ h =>
    not_not.1 fun hn => h (hfin.mem_toFinset.2 ⟨hτ, hn⟩)
  have hcolumn : ∀ u v, a ≤ u → u < v → v ≤ b → T.IsGenericOver u univ →
      T.IsGenericOver v univ → (∀ τ ∈ Icc u v, T.IsGenericOver τ (openRoundDisc c r)ᶜ) →
      Carries T c r u v := fun u v hu huv hv hgu hgv hout => by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    refine carries_of_column hT ⟨hw.radius_pos, huv, hsub.trans hw.subset, hgu, hgv, hout,
      fun p hp hpt => hw.rim_transverse p hp (hsub hpt),
      fun p hp q hq hpt => hw.rim_injective p hp q hq (hsub hpt)⟩ fun p hp hpt => ?_
    by_cases hin : shadowPoint p ∈ openRoundDisc c r
    · exact hreg p ⟨hp, le_of_lt (α := ℝ) hin, hsub hpt⟩
    · exact ((hout _ hpt).1 p ⟨hp, rfl, hin⟩).1
  suffices key : ∀ z, Relation.ReflTransGen (fun u v => u < v ∧ a ≤ u ∧ v ≤ b ∧
      u ∉ hfin.toFinset ∧ v ∉ hfin.toFinset ∧
        ((hfin.toFinset : Set ℝ) ∩ Icc u v).Subsingleton) a z →
      a ≤ z ∧ Carries T c r a z from
    (key b (exists_reflTransGen_subsingleton hfin.toFinset hw.lt hinner)).2
  intro z hz
  induction hz with
  | refl => exact ⟨le_rfl, carries_refl a⟩
  | @tail u v _ hstep ih =>
    obtain ⟨huv, hau, hvb, hu, hv, hone⟩ := hstep
    obtain ⟨haz, hcu⟩ := ih
    have hu' : u ∈ Icc a b := ⟨hau, huv.le.trans hvb⟩
    have hgu := hgood u hu' hu
    have hgv := hgood v ⟨haz.trans huv.le, hvb⟩ hv
    refine ⟨haz.trans huv.le, hcu.trans hw.radius_pos haz huv.le (hw.subset hu') hgu ?_⟩
    by_cases hev : ∀ τ ∈ Icc u v, T.IsGenericOver τ (openRoundDisc c r)ᶜ
    · exact hcolumn u v hau huv hvb hgu hgv hev
    push Not at hev
    obtain ⟨σ, hσ, hn⟩ := hev
    have hσab : σ ∈ Icc a b := ⟨hau.trans hσ.1, hσ.2.trans hvb⟩
    have hnu : ¬ T.IsGenericOver σ univ := fun h => hn (h.mono (subset_univ _))
    have hσZ : σ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hσab, hnu⟩
    have hother : ∀ τ ∈ Icc u v, τ ≠ σ → T.IsGenericOver τ univ := fun τ hτ hne =>
      hgood τ ⟨hau.trans hτ.1, hτ.2.trans hvb⟩ fun h => hne (hone ⟨h, hτ⟩ ⟨hσZ, hσ⟩)
    have huσ : u < σ := hσ.1.lt_of_ne fun e => hnu (e ▸ hgu)
    have hσv : σ < v := hσ.2.lt_of_ne fun e => hnu (e.symm ▸ hgv)
    -- the event is over a place off the closed disc
    obtain ⟨-, x, hgen, hx, -⟩ := hT.exists_eventPlace (hw.subset hσab) hnu
    have hxout : x ∉ roundDisc c r := fun hin => by
      rcases (le_iff_lt_or_eq (α := ℝ)).1 hin with h | h
      · exact hn (hgen.mono fun y hy hyx => hy (mem_singleton_iff.1 hyx ▸ h))
      · exact hx ((hw.isGenericOver_rim hσab).mono (singleton_subset_iff.2 h))
    obtain ⟨x', r', p, q, d, -, hp, hpσ, hσq, hq, hdisj, -, hel⟩ :=
      hT.exists_elementaryColumn_apart (hw.subset hσab)
        (isCompact_roundDisc c r).isClosed
        (hgen.mono fun y hy hyx => hxout (mem_singleton_iff.1 hyx ▸ hy)) hnu
        (lt_min (sub_pos.2 huσ) (sub_pos.2 hσv))
    have hup : u < p := by linarith [min_le_left (σ - u) (v - σ)]
    have hqv : q < v := by linarith [min_le_right (σ - u) (v - σ)]
    have hgen' : ∀ τ ∈ Icc u v, τ < σ ∨ σ < τ → T.IsGenericOver τ (openRoundDisc c r)ᶜ :=
      fun τ hτ h => (hother τ hτ (h.elim ne_of_lt ne_of_gt)).mono (subset_univ _)
    have hcp := hcolumn u p hau hup (by linarith) hgu hel.toIsColumn.generic_start fun τ hτ =>
      hgen' τ ⟨hτ.1, by linarith [hτ.2]⟩ (.inl (hτ.2.trans_lt hpσ))
    have hcq := hcolumn q v (by linarith) hqv hvb hel.toIsColumn.generic_end hgv fun τ hτ =>
      hgen' τ ⟨by linarith [hτ.1], hτ.2⟩ (.inr (hσq.trans_le hτ.1))
    have hpq := carries_of_apart hw hel.toIsColumn (by linarith) (by linarith) hdisj
    exact (hcp.trans hw.radius_pos hup.le (hpσ.trans hσq).le
      (hel.toIsColumn.subset (left_mem_Icc.2 hel.toIsColumn.lt.le)) hel.toIsColumn.generic_start
      hpq).trans hw.radius_pos (by linarith) hqv.le
      (hel.toIsColumn.subset (right_mem_Icc.2 hel.toIsColumn.lt.le)) hel.toIsColumn.generic_end hcq

/-- A part of the time of a window without critical points over the disc carries. -/
private theorem IsWindow.carries_within (hT : T.IsFine) (hw : T.IsWindow c r a b) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hgs : T.IsGenericOver s univ) (hgt : T.IsGenericOver t univ)
    (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p) : Carries T c r s t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact carries_refl s
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  exact IsWindow.carries hT ⟨hw.radius_pos, hlt, hsub.trans hw.subset,
    fun p hp hpt _ => (hgs.1 p ⟨hp, hpt, mem_univ _⟩).1,
    fun p hp hpt _ => (hgt.1 p ⟨hp, hpt, mem_univ _⟩).1,
    fun p hp hpt => hw.rim_transverse p hp (hsub hpt),
    fun p hp q hq hpt => hw.rim_injective p hp q hq (hsub hpt)⟩ hgs hgt hreg

variable {U V : Link} (hT : T.IsFine) (hw : T.IsWindow c r a b) (has : a ≤ s) (hst : s ≤ t)
  (htb : t ≤ b) (hgs : T.IsGenericOver s univ) (hgt : T.IsGenericOver t univ)
  (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p)
  (hU : T.IsSliceAt s U) (hV : T.IsSliceAt t V) {m : ℕ} {e : Fin m → PictureEnd}

include hT hw has hst htb hgs hgt hreg hU hV

/-- The ends at the earlier time go along to ends at the later, with equivalent codes. -/
theorem IsWindow.exists_rimMotion_from (he : U.IsRimList c r e) :
    ∃ e', V.IsRimList c r e' ∧ T.IsRimMotion c r s t e e' ∧
      ∀ (F : U.HoleFilling (.disc c r) e) (F' : V.HoleFilling (.disc c r) e'),
        F.code.MoveEquiv F'.code :=
  let ⟨e', he', hm, _, hf⟩ := (hw.carries_within hT has hst htb hgs hgt hreg hU hV).2 he
  ⟨e', he', hm, hf⟩

/-- Every numbering at the later time comes along from one at the earlier, with equivalent
codes. -/
theorem IsWindow.exists_rimMotion_to (he : V.IsRimList c r e) :
    ∃ e₀, U.IsRimList c r e₀ ∧ T.IsRimMotion c r s t e₀ e ∧
      ∀ (F : U.HoleFilling (.disc c r) e₀) (F' : V.HoleFilling (.disc c r) e),
        F.code.MoveEquiv F'.code := by
  obtain ⟨k, f, hf⟩ := hw.exists_isRimList ⟨has, hst.trans htb⟩ hU
  obtain ⟨f', hf', hmf, -, -⟩ := (hw.carries_within hT has hst htb hgs hgt hreg hU hV).2 hf
  obtain ⟨σ, rfl⟩ := hf'.exists_equiv hw.radius_pos he
  obtain rfl : m = k := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hfσ := hf'.comp_transfer hw.radius_pos he hf
  obtain ⟨e', -, hm, huniq, hmove⟩ :=
    (hw.carries_within hT has hst htb hgs hgt hreg hU hV).2 hfσ
  obtain rfl := huniq (f' ∘ σ) fun j => hmf (σ j)
  exact ⟨_, hfσ, hm, hmove⟩

/-- **Components go on leaving the disc** of a window while no critical point is over it. -/
theorem IsWindow.exists_notMem_of_regular (h : ∀ i, ∃ w, U.shadow i w ∉ roundDisc c r) :
    ∀ i, ∃ w, V.shadow i w ∉ roundDisc c r :=
  (hw.carries_within hT has hst htb hgs hgt hreg hU hV).1 h

end Canon.LinkCobordism

end
