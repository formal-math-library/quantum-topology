/-
A purge that keeps the ranks of the pieces gives main children.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Class
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.KeptCore
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankedChildren

/-!
# The main children of the pieces

When a purge of a cut keeps the potential and every piece has a child that is a piece with its
excess and counted darts, that child is the only one with two glued regions, and it is glued to the
like children of the neighbours through every counted region.  So with the children in the core
these are main children.

## Main results

* `PatternedComplex.HasRankedOrigins.cellSetoid_of_isRankedChild`.
* `PatternedComplex.HasRankedOrigins.exists_hasMainChildren`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset Pattern StateCircles

open scoped Classical

variable {C C' : PatternedComplex} {P : C.Pattern} {rs : List (C.cut P).CapRecord}
  {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}

namespace HasRankedOrigins

variable (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ)
  (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
      (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
    ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
        (r.out.length = 1 ∧
          24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
  (hK : P.KeepsPotential) (hsep : C.HasSeparateCaps)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
include h hK hsep hrs hend

/-- **A child with the excess of its prism is its only child with two glued regions.** -/
theorem cellSetoid_of_isRankedChild {d : Fin C.size} (hd : ¬ C.IsCore d) {e z : Fin C'.size}
    (he : IsRankedChild φ d e) (hz : IsRankedChild φ d z) (he2 : C'.HasTwoGluedRegions e)
    (hz2 : C'.HasTwoGluedRegions z) (hE : chordExcess e = chordExcess d) :
    C'.cellSetoid e z := by
  obtain ⟨u, hu, hdu⟩ := he
  obtain ⟨v, hv, hdv⟩ := hz
  by_contra hne
  have hne' : ¬ (C.cut P).cellSetoid u v := fun huv => hne ((h.cell_old e z u v hu hv).2 huv)
  have hcd : cellDarts u ≠ cellDarts v := fun e => hne' (PatternedComplex.mem_cellDarts.1
    (e ▸ PatternedComplex.mem_cellDarts.2 (Setoid.refl' (C.cut P).cellSetoid v)))
  have huv : u ≠ v := fun e => hcd (congrArg cellDarts e)
  have hinj : Set.InjOn (cellDarts (C := C.cut P)) ↑({u, v} : Finset _) := fun a ha b hb hab => by
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha hb <;>
      first | rfl | exact absurd hab hcd | exact absurd hab.symm hcd
  have horigin : ∀ p ∈ ({u, v} : Finset _),
      C.cellSetoid d (P.origin ((cutEquiv P).symm p)) := fun p hp => by
    rcases mem_insert.1 hp with rfl | hp
    exacts [hdu, mem_singleton.1 hp ▸ hdv]
  have hkept : ∀ p ∈ ({u, v} : Finset _), p ∈ (C.cut P).keptDarts rs ∧
      p ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun p hp => by
    rcases mem_insert.1 hp with rfl | hp
    exacts [h.kept e _ hu, mem_singleton.1 hp ▸ h.kept z _ hv]
  have hbeside : ∀ p ∈ ({u, v} : Finset _), ¬ P.IsBesidePrism ((cutEquiv P).symm p) :=
    fun p hp => not_isBesidePrism_of_mem_keptDarts hK.normal hK.spherical hrs hend
      (hkept p hp).1 (hkept p hp).2
  have hsum := hK.normal.sum_chordExcess_le hK.spherical hK.capped hK.bridgeless hd hinj horigin
    hbeside
  have hpos := hK.normal.chordExcess_pos hK.spherical hK.capped hK.bridgeless hsep hd hinj horigin
    (fun p hp => (hkept p hp).2) hbeside (fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      exacts [h.hasTwoGluedRegions_of_inl hu he2,
        mem_singleton.1 hp ▸ h.hasTwoGluedRegions_of_inl hv hz2])
    (mem_insert_of_mem (mem_singleton_self v)) (mem_insert_self u _) huv.symm
  have := h.chordExcess_le hu
  rw [sum_pair huv] at hsum
  omega

include hrecv

/-- **Main children**: when every piece has a child that is a piece with its excess and counted
darts, these and the children in the core are main children. -/
theorem exists_hasMainChildren
    (hall : ∀ d, C.IsRankedPiece d → ∃ e, C'.IsRankedPiece e ∧ IsRankedChild φ d e ∧
      chordExcess e = chordExcess d ∧ (C'.countedDarts e).card = (C.countedDarts d).card) :
    ∃ main, P.HasMainChildren (fun d => C.IsCore d ∨ C.IsRankedPiece d) main := by
  have hex : ∀ d, ∃ v : P.CutDart, (C.IsCore d → P.IsCoreChild d v) ∧
      (C.IsRankedPiece d → ∃ e, C'.IsRankedPiece e ∧ φ e = .inl (cutEquiv P v) ∧
        C.cellSetoid d (P.origin v) ∧ chordExcess e = chordExcess d ∧
        (C'.countedDarts e).card = (C.countedDarts d).card) := fun d => by
    by_cases hd : C.IsCore d
    · obtain ⟨v, hv, -⟩ := hK.exists_child hd
      exact ⟨v, fun _ => hv, fun hp => absurd hd hp.1⟩
    by_cases hp : C.IsRankedPiece d
    · obtain ⟨e, he, ⟨u, hu, hdu⟩, hE, hc⟩ := hall d hp
      exact ⟨(cutEquiv P).symm u, fun hcd => absurd hcd hd, fun _ =>
        ⟨e, he, by rwa [Equiv.apply_symm_apply], hdu, hE, hc⟩⟩
    · exact ⟨.seg ⟨d, 0⟩, fun hcd => absurd hcd hd, fun h => absurd h hp⟩
  choose main hcore hpiece using hex
  -- a child with two glued regions is the main child
  have huniq : ∀ d z (v : P.CutDart), C.IsRankedPiece d → φ z = .inl (cutEquiv P v) →
      C.cellSetoid d (P.origin v) → C'.HasTwoGluedRegions z → P.SameCutCell (main d) v := by
    intro d z v hd hz hdv hz2
    obtain ⟨e, he, hu, hdu, hE, -⟩ := hpiece d hd
    exact (h.cell_old e z _ _ hu hz).1 (h.cellSetoid_of_isRankedChild hK hsep hrs hend hd.1
      ⟨_, hu, by rwa [Equiv.symm_apply_apply]⟩ ⟨_, hz, by rwa [Equiv.symm_apply_apply]⟩
      he.hasTwoGluedRegions hz2 hE)
  -- through a counted region of a piece its main child meets that of the cell beyond
  have hglue : ∀ x, C.kind x = .glued → C.IsRankedPiece x →
      (C.IsCore (C.glue x) ∨ C.IsRankedPiece (C.glue x)) →
      ∃ w, P.SameCutCell (main x) w ∧ P.cutKind w = .glued ∧ C.SameRegion (P.origin w) x ∧
        P.SameCutCell (main (C.glue x)) (P.cutGlue w) := by
    intro x hk hx hgx
    obtain ⟨e, -, hu, hdu, -, hc⟩ := hpiece x hx
    have hchild : IsRankedChild φ x e := ⟨_, hu, by rwa [Equiv.symm_apply_apply]⟩
    obtain ⟨F, hF, hinj⟩ := h.exists_countedDarts_injOn hrecv hK.normal hK.spherical hK.capped
      hK.bridgeless hx.1 hchild
    have hxc : x ∈ C.countedDarts x := mem_countedDarts.2
      ⟨Setoid.refl' _ x, hk, hgx.imp_right fun hp => hp.hasTwoGluedRegions⟩
    obtain ⟨x', hx', hFx⟩ := surj_on_of_inj_on_of_card_le (fun a _ => F a)
      (fun a ha => (hF a ha).1) (fun a b ha hb hab => hinj ha hb hab) hc.ge x hxc
    obtain ⟨hex', hcx'⟩ := mem_countedDarts.1 hx'
    obtain ⟨-, w, hw, hwx⟩ := hF x' hx'
    obtain ⟨w', hw', huw⟩ := h.exists_origin hu hex'
    obtain rfl := Sum.inl.inj (hw.symm.trans hw')
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective w
    rw [Equiv.symm_apply_apply, ← hFx] at hwx
    have hwk : P.cutKind v = .glued := by
      rw [← cut_kind]
      exact h.kind x' _ hw hcx'.1
    have hnc : ¬ C.IsCore (P.origin v) := fun hco =>
      hx.1 (hco.congr (cellSetoid_of_sameRegion hwx))
    have hg := h.glue_eq_of_isCounted hrecv hw (by rwa [Equiv.symm_apply_apply]) hcx'
    rw [cut_glue] at hg
    obtain ⟨c, hvc, hcg⟩ := P.origin_cutGlue hwk
    have hcell : C.cellSetoid (C.glue x) (P.origin (P.cutGlue v)) := hcg ▸
      cellSetoid_glue_of_sameRegion hk (hwx.symm.trans hvc)
    refine ⟨v, huw, hwk, hwx, ?_⟩
    rcases hgx with hgc | hgp
    · obtain ⟨hkept, hprod⟩ := h.kept _ _ hg
      have hXc := hK.isCore_of_isCore_origin hrs hend hkept hprod
        (by rw [Equiv.symm_apply_apply]; exact hgc.congr hcell)
      exact hK.sameCutCell_of_isCoreChild (hcore _ hgc) ⟨hXc, hcell⟩
    · refine huniq _ _ _ hgp hg hcell ?_
      refine hcx'.2.resolve_left fun hgc => hgp.1 ?_
      obtain ⟨z, hz, hzc⟩ := h.core _ hgc
      obtain rfl := Sum.inl.inj (hg.symm.trans hz)
      exact (hK.normal.isCore_origin hK.spherical hK.capped hK.bridgeless hzc).congr
        (Setoid.symm' _ hcell)
  refine ⟨main, fun d hd => Or.inl hd, fun d hd => (hcore d hd).1,
    fun d e hde => Or.imp (·.congr hde) (·.congr hde),
    fun d hd => hd.elim (fun hd => (hcore d hd).2) fun hd => ?_, fun d e hd hde => ?_,
    fun x hk hx hgx hnot => ?_⟩
  · obtain ⟨-, -, -, hdu, -⟩ := hpiece d hd
    exact hdu
  · rcases hd with hd | hd
    · exact hK.sameCutCell_of_isCoreChild (hcore d hd) ⟨(hcore e (hd.congr hde)).1,
        Setoid.trans' _ hde (hcore e (hd.congr hde)).2⟩
    · obtain ⟨e', he', hu', hdu', -⟩ := hpiece e (hd.congr hde)
      exact huniq d e' _ hd hu' (Setoid.trans' _ hde hdu') he'.hasTwoGluedRegions
  · rcases hx with hxc | hxp
    · have hgp : C.IsRankedPiece (C.glue x) := hgx.resolve_left fun hgc => hnot ⟨hxc, hgc⟩
      obtain ⟨v, hv, hvk, hvx, hv'⟩ := hglue (C.glue x) ((C.kind_glue x).trans hk) hgp
        (by rw [C.glue_glue]; exact Or.inl hxc)
      rw [C.glue_glue] at hv'
      have hvv : P.cutGlue (P.cutGlue v) = v := (cutEquiv P).injective (by
        rw [← cut_glue, ← cut_glue, (C.cut P).glue_glue])
      obtain ⟨c, hvc, hcg⟩ := P.origin_cutGlue hvk
      refine ⟨P.cutGlue v, hv', ?_, ?_, by rwa [hvv]⟩
      · rw [← cut_kind, ← cut_glue, (C.cut P).kind_glue, cut_kind, hvk]
      · rw [hcg]
        have := sameRegion_glue ((C.kind_glue x).trans hk) (hvx.symm.trans hvc)
        rw [C.glue_glue] at this
        exact this.symm
    · exact hglue x hk hxp hgx

end HasRankedOrigins

end NormalSurfaces.Knottedness.PatternedComplex
