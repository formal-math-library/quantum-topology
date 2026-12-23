/-
The pieces of a purge that come from pieces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Kept
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.GluedChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PieceExcess
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankedOrigins

/-!
# The pieces of a purge that come from prisms

A counted dart of a child of a prism comes from a counted dart, as a plate with two glued regions
receives from the core only.  So the children of a prism that are pieces come from a piece or a
plated prism, and their ranks are together no more than its rank, as much only when there is one,
with its excess and counted darts.

## Main definitions

* `PatternedComplex.IsRankedChild`.

## Main results

* `PatternedComplex.HasRankedOrigins.card_countedDarts_le`,
  `PatternedComplex.HasRankedOrigins.isRankedPiece_or_isPlatedCell`.
* `PatternedComplex.HasRankedOrigins.sum_pieceRank_le_and`,
  `PatternedComplex.HasRankedOrigins.sum_pieceRanks_le_and`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset Pattern StateCircles

open scoped Classical

variable {C C' : PatternedComplex} {P : C.Pattern}

/-- The dart comes by `φ` from a dart that begins in the cell of `d`. -/
def IsRankedChild (φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord) (d : Fin C.size)
    (e : Fin C'.size) : Prop :=
  ∃ u, φ e = .inl u ∧ C.cellSetoid d (P.origin ((cutEquiv P).symm u))

/-- A glued dart of the cut complex begins at a glued dart. -/
theorem kind_origin_of_glued {u : Fin (C.cut P).size} (h : (C.cut P).kind u = .glued) :
    C.kind (P.origin ((cutEquiv P).symm u)) = .glued := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
  rw [cut_kind] at h
  rw [Equiv.symm_apply_apply]
  rcases w with x | q | q <;> first | exact h | cases h

/-- The darts of one cut cell begin in one cell. -/
theorem cellSetoid_origin_of_cut {u v : Fin (C.cut P).size} (h : (C.cut P).cellSetoid u v) :
    C.cellSetoid (P.origin ((cutEquiv P).symm u)) (P.origin ((cutEquiv P).symm v)) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective u
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective v
  simp only [Equiv.symm_apply_apply]
  exact SameCutCell.cellSetoid_origin h

namespace HasRankedOrigins

variable {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
  {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord} (h : HasRankedOrigins V rs φ)
include h

/-- The darts of the cell of a dart from a dart come from darts. -/
theorem exists_origin {e x : Fin C'.size} {u : Fin (C.cut P).size} (he : φ e = .inl u)
    (hex : C'.cellSetoid e x) : ∃ w, φ x = .inl w ∧ (C.cut P).cellSetoid u w := by
  rcases hx : φ x with w | r
  · exact ⟨w, rfl, (h.cell_old e x u w he hx).1 hex⟩
  · rw [h.plate_congr x e r hx (Setoid.symm' _ hex)] at he
    cases he

/-- A cell with two glued regions comes from one. -/
theorem hasTwoGluedRegions_of_inl {e : Fin C'.size} {u : Fin (C.cut P).size} (he : φ e = .inl u)
    (htwo : C'.HasTwoGluedRegions e) : (C.cut P).HasTwoGluedRegions u := by
  obtain ⟨a, b, ha, hb, hka, hkb, hne⟩ := htwo
  obtain ⟨a', ha', hua⟩ := h.exists_origin he ha
  obtain ⟨b', hb', hub⟩ := h.exists_origin he hb
  exact ⟨a', b', hua, hub, h.kind a a' ha' hka, h.kind b b' hb' hkb,
    fun hab => hne (h.sameRegion_of_origin ha' hb' hka hkb hab)⟩

variable (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts V) ∨
  ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
    (C.cut P).glue o ∉ (C.cut P).productDarts V ∧
    (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
      (r.out.length = 1 ∧
        24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
include hrecv

/-- Beside a prism a counted dart keeps its partner. -/
theorem glue_eq_of_isCounted {x : Fin C'.size} {u : Fin (C.cut P).size} (hx : φ x = .inl u)
    (hd : ¬ C.IsCore (P.origin ((cutEquiv P).symm u))) (hc : C'.IsCounted x) :
    φ (C'.glue x) = .inl ((C.cut P).glue u) := by
  refine (h.glue x u hx hc.1).resolve_right ?_
  rintro ⟨r, hr, o, ho, hreg⟩
  obtain ⟨hmem, hnot, hout⟩ := h.plate _ _ hr
  obtain ⟨-, -, hcore | ⟨hlen, -⟩⟩ :=
    (hrecv r hmem).resolve_left (fun hall => hout o ho (hall o ho)) o ho
  · exact hd (hcore.congr (cellSetoid_of_sameRegion (sameRegion_origin_of_glued
      (((C.cut P).kind_eq_of_sameRegion hreg).symm.trans (h.kind x u hx hc.1)) hreg)))
  · obtain ⟨a, b, ha, hb, hka, hkb, hne⟩ := hc.2.resolve_left hnot
    exact hne (h.sameRegion_of_plate (h.plate_congr _ _ r hr ha) hlen hka hkb
      (Setoid.trans' _ (Setoid.symm' _ ha) hb))

variable (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
include hP hC hV hB

/-- **A counted dart beside a prism begins at a counted dart.** -/
theorem isCounted_origin {x : Fin C'.size} {u : Fin (C.cut P).size} (hx : φ x = .inl u)
    (hd : ¬ C.IsCore (P.origin ((cutEquiv P).symm u))) (hc : C'.IsCounted x) :
    C.IsCounted (P.origin ((cutEquiv P).symm u)) := by
  have hg := h.glue_eq_of_isCounted hrecv hx hd hc
  have hk := h.kind x u hx hc.1
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
  have hko := kind_origin_of_glued hk
  rw [Equiv.symm_apply_apply] at hd hko ⊢
  rw [cut_kind] at hk
  rw [cut_glue] at hg
  obtain ⟨c, hwc, hcg⟩ := P.origin_cutGlue hk
  refine IsCounted.of_sameRegion hwc.symm ⟨(C.kind_eq_of_sameRegion hwc).trans hko, ?_⟩
  rw [← hcg]
  by_cases hcore : C.IsCore (P.origin (P.cutGlue w))
  · exact Or.inl hcore
  rcases hc.2 with hgc | htwo
  · obtain ⟨z, hz, hzc⟩ := h.core _ hgc
    obtain rfl := Sum.inl.inj (hg.symm.trans hz)
    exact absurd (hP.isCore_origin hC hV hB hzc) hcore
  · refine Or.inr ?_
    obtain ⟨a, b, ha, hb, hka, hkb, hne⟩ := h.hasTwoGluedRegions_of_inl hg htwo
    have hcell := fun {z} (hz : (C.cut P).cellSetoid (cutEquiv P (P.cutGlue w)) z) =>
      cellSetoid_origin_of_cut hz
    simp only [Equiv.symm_apply_apply] at hcell
    exact ⟨_, _, hcell ha, hcell hb, kind_origin_of_glued hka, kind_origin_of_glued hkb,
      fun hab => hne (hP.sameRegion_of_sameRegion_origin hC hV hB hcore
        (PatternedComplex.mem_cellDarts.2 ha) (PatternedComplex.mem_cellDarts.2 hb) hka hkb hab)⟩

/-- **The counted darts of a child of a prism go one to one to those of the prism**, each within
the region in which it begins. -/
theorem exists_countedDarts_injOn {d : Fin C.size} (hd : ¬ C.IsCore d) {e : Fin C'.size}
    (he : IsRankedChild φ d e) : ∃ F : Fin C'.size → Fin C.size,
      (∀ x ∈ C'.countedDarts e, F x ∈ C.countedDarts d ∧
        ∃ w, φ x = .inl w ∧ C.SameRegion (P.origin ((cutEquiv P).symm w)) (F x)) ∧
      Set.InjOn F ↑(C'.countedDarts e) := by
  obtain ⟨u, hu, hdu⟩ := he
  obtain ⟨f, hf, hinj⟩ := hP.exists_gluedDarts_injOn hC hV ((cutEquiv P).symm u)
  rw [Equiv.apply_symm_apply] at hf hinj
  have key : ∀ x ∈ C'.countedDarts e, ∃ w, φ x = .inl w ∧ w ∈ cellDarts u ∧
      (C.cut P).kind w = .glued ∧ ¬ C.IsCore (P.origin ((cutEquiv P).symm w)) := fun x hx => by
    obtain ⟨hex, hc⟩ := mem_countedDarts.1 hx
    obtain ⟨w, hw, huw⟩ := h.exists_origin hu hex
    exact ⟨w, hw, PatternedComplex.mem_cellDarts.2 huw, h.kind x w hw hc.1, fun hco =>
      hd (hco.congr (Setoid.symm' _ (Setoid.trans' _ hdu (cellSetoid_origin_of_cut huw))))⟩
  refine ⟨fun x => (φ x).elim f fun _ => d, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨w, hw, hwu, hwk, hwc⟩ := key x hx
    obtain ⟨hreg, hmem, -⟩ := hf w hwu hwk
    simp only [hw, Sum.elim_inl]
    refine ⟨mem_countedDarts.2 ⟨Setoid.trans' _ hdu (PatternedComplex.mem_cellDarts.1 hmem), ?_⟩,
      w, rfl, hreg⟩
    exact (h.isCounted_origin hrecv hP hC hV hB hw hwc
      (mem_countedDarts.1 hx).2).of_sameRegion hreg
  · obtain ⟨w, hw, hwu, hwk, -⟩ := key x hx
    obtain ⟨z, hz, hzu, hzk, -⟩ := key y hy
    simp only [hw, hz, Sum.elim_inl] at hxy
    obtain rfl := hinj ⟨hwu, hwk⟩ ⟨hzu, hzk⟩ hxy
    exact h.injective x y w hw hz (mem_countedDarts.1 hx).2.1 (mem_countedDarts.1 hy).2.1

/-- **A child of a prism has no more counted darts.** -/
theorem card_countedDarts_le {d : Fin C.size} (hd : ¬ C.IsCore d) {e : Fin C'.size}
    (he : IsRankedChild φ d e) : (C'.countedDarts e).card ≤ (C.countedDarts d).card :=
  let ⟨F, hF, hinj⟩ := h.exists_countedDarts_injOn hrecv hP hC hV hB hd he
  card_le_card_of_injOn F (fun x hx => (hF x hx).1) hinj

/-- **A piece that is a child of a prism is a child of a piece or of a plated prism.** -/
theorem isRankedPiece_or_isPlatedCell {d : Fin C.size} (hd : ¬ C.IsCore d) {e : Fin C'.size}
    (he : IsRankedChild φ d e) (hp : C'.IsRankedPiece e) :
    C.IsRankedPiece d ∨ C.IsPlatedCell d := by
  obtain ⟨u, hu, hdu⟩ := he
  obtain ⟨-, -, x, y, hex, hey, hcx, hcy, hne⟩ := hp
  obtain ⟨w, hw, huw⟩ := h.exists_origin hu hex
  obtain ⟨z, hz, huz⟩ := h.exists_origin hu hey
  have hdw := Setoid.trans' _ hdu (cellSetoid_origin_of_cut huw)
  have hdz := Setoid.trans' _ hdu (cellSetoid_origin_of_cut huz)
  refine (em (C.IsPlatedCell d)).symm.imp_left fun hpl => ⟨hd, hpl, _, _, hdw, hdz,
    h.isCounted_origin hrecv hP hC hV hB hw (fun hc => hd (hc.congr (Setoid.symm' _ hdw))) hcx,
    h.isCounted_origin hrecv hP hC hV hB hz (fun hc => hd (hc.congr (Setoid.symm' _ hdz))) hcy,
    fun hwz => hne (h.sameRegion_of_origin hw hz hcx.1 hcy.1 ?_)⟩
  refine hP.sameRegion_of_sameRegion_origin hC hV hB (u := (cutEquiv P).symm u)
    (fun hc => hd (hc.congr (Setoid.symm' _ hdu))) ?_ ?_ (h.kind x w hw hcx.1)
    (h.kind y z hz hcy.1) hwz <;> rw [Equiv.apply_symm_apply, PatternedComplex.mem_cellDarts]
  exacts [huw, huz]

end HasRankedOrigins

namespace HasRankedOrigins

variable {rs : List (C.cut P).CapRecord}
  {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}
  (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ)
  (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
      (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
    ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
        (r.out.length = 1 ∧
          24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
  (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
  (hsep : C.HasSeparateCaps)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
include h hrecv hP hC hV hB hsep hrs hend

/-- **The pieces that come from one prism** have no more rank together than it, and as much only
when there is one, with its excess and counted darts. -/
theorem sum_pieceRank_le_and {d : Fin C.size} (hd : ¬ C.IsCore d) :
    ∑ e ∈ C'.cellReps C'.IsRankedPiece with IsRankedChild φ d e, C'.pieceRank e ≤ C.pieceRank d ∧
      (∑ e ∈ C'.cellReps C'.IsRankedPiece with IsRankedChild φ d e,
          C'.pieceRank e = C.pieceRank d →
        ∃ e, ({e ∈ C'.cellReps C'.IsRankedPiece | IsRankedChild φ d e} : Finset _) = {e} ∧
          chordExcess e = chordExcess d ∧
          (C'.countedDarts e).card = (C.countedDarts d).card) := by
  set s : Finset (Fin C'.size) := {e ∈ C'.cellReps C'.IsRankedPiece | IsRankedChild φ d e}
  let g : Fin C'.size → Fin (C.cut P).size := fun e =>
    (φ e).elim id fun _ => cutEquiv P (.seg ⟨d, 0⟩)
  have hg : ∀ e ∈ s, φ e = .inl (g e) ∧ C.cellSetoid d (P.origin ((cutEquiv P).symm (g e))) ∧
      C'.IsRankedPiece e := fun e he => by
    obtain ⟨hrep, u, hu, hdu⟩ := mem_filter.1 he
    rw [show g e = u by simp only [g, hu, Sum.elim_inl, id_eq]]
    exact ⟨hu, hdu, (mem_filter.1 hrep).2.1⟩
  have hinj : Set.InjOn g ↑s := fun a ha b hb hab => eq_of_mem_cellReps (mem_filter.1 ha).1
    (mem_filter.1 hb).1 ((h.cell_old a b _ _ (hg a ha).1 (hg b hb).1).2
      (hab ▸ Setoid.refl' _ _))
  have himg : Set.InjOn (cellDarts (C := C.cut P)) ↑(s.image g) := fun p hp q hq hpq => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hq
    refine congrArg g (eq_of_mem_cellReps (mem_filter.1 ha).1 (mem_filter.1 hb).1
      ((h.cell_old a b _ _ (hg a ha).1 (hg b hb).1).2 (PatternedComplex.mem_cellDarts.1 ?_)))
    rw [hpq]
    exact PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _)
  have hbeside : ∀ p ∈ s.image g, ¬ P.IsBesidePrism ((cutEquiv P).symm p) := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨hk, hprod⟩ := h.kept a _ (hg a ha).1
    exact not_isBesidePrism_of_mem_keptDarts hP hC hrs hend hk hprod
  have horigin : ∀ p ∈ s.image g, C.cellSetoid d (P.origin ((cutEquiv P).symm p)) :=
    fun p hp => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
      exact (hg a ha).2.1
  refine PatternedComplex.sum_pieceRank_le_and (f := fun e => chordExcess (g e))
    (fun e he => h.chordExcess_le (hg e he).1) ?_ (fun a ha b hb hne => ?_) fun e he => ?_
  · rw [← sum_image hinj]
    exact hP.sum_chordExcess_le hC hV hB hd himg horigin hbeside
  · refine hP.chordExcess_pos hC hV hB hsep hd himg horigin (fun p hp => ?_) hbeside
      (fun p hp => ?_) (mem_image_of_mem g ha) (mem_image_of_mem g hb)
      fun hab => hne (hinj ha hb hab) <;> obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    · exact (h.kept c _ (hg c hc).1).2
    · exact h.hasTwoGluedRegions_of_inl (hg c hc).1 (hg c hc).2.2.hasTwoGluedRegions
  · exact h.card_countedDarts_le hrecv hP hC hV hB hd
      (mem_filter.1 (he ▸ mem_singleton_self e : e ∈ s)).2

/-- **The pieces that come from pieces** have no more rank together than all pieces, and as much
only when every piece has one, with its excess and counted darts. -/
theorem sum_pieceRanks_le_and :
    ∑ e ∈ C'.cellReps C'.IsRankedPiece with ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e,
        C'.pieceRank e ≤ C.pieceRanks ∧
      (∑ e ∈ C'.cellReps C'.IsRankedPiece with ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e,
          C'.pieceRank e = C.pieceRanks →
        ∀ d, C.IsRankedPiece d → ∃ e, C'.IsRankedPiece e ∧ IsRankedChild φ d e ∧
          chordExcess e = chordExcess d ∧
          (C'.countedDarts e).card = (C.countedDarts d).card) := by
  have hdisj : Set.PairwiseDisjoint (↑(C.cellReps C.IsRankedPiece) : Set (Fin C.size))
      fun d => ({e ∈ C'.cellReps C'.IsRankedPiece | IsRankedChild φ d e} : Finset _) :=
    fun a ha b hb hab => disjoint_left.2 fun e he he' => hab (by
      obtain ⟨u, hu, hau⟩ := (mem_filter.1 he).2
      obtain ⟨v, hv, hbv⟩ := (mem_filter.1 he').2
      obtain rfl := Sum.inl.inj (hu.symm.trans hv)
      exact eq_of_mem_cellReps ha hb (Setoid.trans' _ hau (Setoid.symm' _ hbv)))
  have hu : ({e ∈ C'.cellReps C'.IsRankedPiece | ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e} :
      Finset _) = (C.cellReps C.IsRankedPiece).biUnion
        fun d => {e ∈ C'.cellReps C'.IsRankedPiece | IsRankedChild φ d e} := by
    ext e
    simp only [mem_biUnion, mem_filter]
    refine ⟨fun ⟨he, d, hd, hde⟩ => ?_, fun ⟨d, hd, he, hde⟩ =>
      ⟨he, d, (mem_filter.1 hd).2.1, hde⟩⟩
    obtain ⟨r, hr, hdr⟩ := exists_mem_cellReps (fun _ _ => IsRankedPiece.congr) hd
    obtain ⟨u, hu, hdu⟩ := hde
    exact ⟨r, hr, he, u, hu, Setoid.trans' _ (Setoid.symm' _ hdr) hdu⟩
  have hone : ∀ d ∈ C.cellReps C.IsRankedPiece, _ := fun d hd =>
    h.sum_pieceRank_le_and hrecv hP hC hV hB hsep hrs hend (mem_filter.1 hd).2.1.1
  rw [hu, sum_biUnion hdisj, pieceRanks]
  refine ⟨sum_le_sum fun d hd => (hone d hd).1, fun heq d hd => ?_⟩
  obtain ⟨r, hr, hdr⟩ := exists_mem_cellReps (fun _ _ => IsRankedPiece.congr) hd
  obtain ⟨e, he, hE, hc⟩ :=
    (hone r hr).2 ((sum_eq_sum_iff_of_le fun d hd => (hone d hd).1).1 heq r hr)
  obtain ⟨hrep, u, hu', hru⟩ := mem_filter.1 (he.symm ▸ mem_singleton_self e :
    e ∈ ({e ∈ C'.cellReps C'.IsRankedPiece | IsRankedChild φ r e} : Finset _))
  refine ⟨e, (mem_filter.1 hrep).2.1, ⟨u, hu', Setoid.trans' _ hdr hru⟩, ?_, ?_⟩
  · rw [hE, chordExcess, chordExcess, cellDarts_eq_of_cellSetoid hdr]
  · rw [hc, countedDarts, countedDarts, cellDarts_eq_of_cellSetoid hdr]

end HasRankedOrigins

end NormalSurfaces.Knottedness.PatternedComplex
