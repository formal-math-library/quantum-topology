/-
Groups inside the parallelity bundle as leaf products.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainTable
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupNumbers
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafComplex

/-!
# Tested groups inside the bundle may be collapsed

A record inside the bundle stands for the cells over the components at its ports. When it passes
its test these cells, with the chain unglued, are a product over a connected disc with the chain
and the marks of the plate, so the group may be collapsed.

## Main results

* `IsCompressedBy.isGroupChain_of_isBundledLeaf`: the chain of a tested record.
* `IsCompressedBy.isCollapsible_of_bundled`: a tested record inside the bundle may be collapsed.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset CompressedPattern StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **The chain of a tested record inside the bundle.** -/
theorem isGroupChain_of_isBundledLeaf {r : PurgeRecord} (hr : m.isBundledLeaf r = true) :
    (P.dartsOf r.out).map P.cutCode = r.out ∧
      P.IsGroupChain m (P.groupGaps m (m.recordGroup r)) (P.dartsOf r.out) := by
  simp only [CompressedPattern.isBundledLeaf, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨hout, hgroup⟩, -⟩, -⟩, -⟩, -⟩ := hr
  have hdart : ∀ o ∈ r.out, ∃ d, P.cutCode d = o ∧ (C.cut P).kind d = .glued ∧
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next d))) = d ∧
      m.inCore o = false ∧ m.inCore (P.cutCode ((C.cut P).glue d)) = true := by
    intro o ho
    obtain ⟨⟨⟨⟨hin, hk⟩, hq⟩, hg⟩, hgg⟩ := hout o ho
    obtain ⟨e, he⟩ := h.exists_cutCode_of_inCore hedge hg
    have hd : P.cutCode ((C.cut P).glue e) = o := by rw [← h.glueCode_cutCode, he, hgg]
    simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hin
    refine ⟨_, hd, ?_, ?_, hin.1.1, ?_⟩
    · rw [← h.kindCode_cutCode_eq_zero_iff, hd]
      exact hk
    · rw [← h.isQuad_cutCode_iff, hd]
      exact hq
    · rw [(C.cut P).glue_glue, he]
      exact hg
  have hmap : (P.dartsOf r.out).map P.cutCode = r.out :=
    P.map_cutCode_dartsOf fun o ho => by
      obtain ⟨d, hd, -⟩ := hdart o ho
      exact ⟨d, hd⟩
  have hd' : ∀ d ∈ P.dartsOf r.out, (C.cut P).kind d = .glued ∧
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next d))) = d ∧
      m.inCore (P.cutCode d) = false ∧ m.inCore (P.cutCode ((C.cut P).glue d)) = true := by
    intro d hd
    obtain ⟨e, he, h₁, h₂, h₃, h₄⟩ := hdart _ ((P.mem_dartsOf).1 hd)
    obtain rfl := P.cutCode_injective he
    exact ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨hmap, fun d hd => ⟨(hd' d hd).1, (hd' d hd).2.1⟩, fun d hd => (hd' d hd).2.2.1,
    fun d hd => (hd' d hd).2.2.2, isBundleClosed_groupGaps _, fun x hx hp => ?_⟩
  have hseeds : ∀ s ∈ r.out.map m.portAt, s ≤ m.portGaps.length := fun s hs => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
    exact List.idxOf_le_length
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hp
  have hje : m.portGaps[j]? = some (gapPair x) := by rw [List.getElem?_eq_getElem hj, e]
  rw [CompressedPattern.recordGroup] at hx hgroup
  have := hgroup j ((h.mem_groupGaps_portGroup_iff hedge hseeds hje).1 hx)
  rw [hje, Option.elim_some, show ((0 : Fin 3), gapPair x) = P.code (.seg x) from rfl,
    ← P.cutCode_cutEquiv, ← hmap, h.inChain_cutCode, decide_eq_true_eq] at this
  exact this

/-- Each component of the cells of a record is reached from a receiver of its chain. -/
private theorem exists_out_of_mem_groupGaps {r : PurgeRecord}
    (hmap : (P.dartsOf r.out).map P.cutCode = r.out)
    (hport : ∀ o ∈ P.dartsOf r.out, ∃ x ∈ P.groupGaps m (m.recordGroup r),
      (C.cut P).next o = cutEquiv P (.seg x) ∧
        m.portGaps[m.portAt (P.cutCode o)]? = some (gapPair x)) :
    ∀ x ∈ P.groupGaps m (m.recordGroup r), ∃ o ∈ P.dartsOf r.out, ∃ y,
      (C.cut P).next o = cutEquiv P (.seg y) ∧ P.bundleSetoid x y := by
  classical
  intro x hx
  obtain ⟨y, hyx, -, j, hj, hjy⟩ := (mem_filter.1 hx).2
  suffices ∀ k, k ∈ m.recordGroup r → ∀ z, m.portGaps[k]? = some (gapPair z) →
      ∃ o ∈ P.dartsOf r.out, ∃ w, (C.cut P).next o = cutEquiv P (.seg w) ∧
        P.bundleSetoid z w by
    obtain ⟨o, ho, w, hw, hyw⟩ := this j hj y hjy
    exact ⟨o, ho, w, hw, P.bundleSetoid.trans' (P.bundleSetoid.symm' hyx) hyw⟩
  intro k hk
  obtain ⟨a, ha, hreach⟩ := isReached_of_mem_iterate hk
  clear hk
  induction hreach with
  | refl =>
    intro z hz
    rw [← hmap, List.map_map, List.mem_map] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    obtain ⟨w, -, hn, hw⟩ := hport o ho
    obtain rfl : z = w := gapPair_injective (Option.some.inj (hz.symm.trans hw))
    exact ⟨o, ho, z, hn, P.bundleSetoid.refl' _⟩
  | tail _ hstep ih =>
    rename_i b c _
    intro z hz
    simp only [List.mem_flatten, List.mem_filter, List.mem_map, decide_eq_true_eq] at hstep
    obtain ⟨l, ⟨⟨e, he, rfl⟩, hbe⟩, hce⟩ := hstep
    have hblt := List.mem_range.1 (List.mem_filter.1 hbe).1
    obtain ⟨v, hv, -⟩ := h.exists_of_mem_portGaps hedge (List.getElem_mem hblt)
    have hbv : m.portGaps[b]? = some (gapPair v) := by rw [List.getElem?_eq_getElem hblt, hv]
    obtain ⟨o, ho, w, hw, hvw⟩ := ih v hbv
    exact ⟨o, ho, w, hw, P.bundleSetoid.trans' (P.bundleSetoid.symm'
      ((h.exists_mem_entryPorts_iff hedge hbv hz).1 ⟨e, he, hbe, hce⟩)) hvw⟩

/-- A receiver of a tested record is the side before a port of its group. -/
private theorem exists_next_eq_seg {r : PurgeRecord}
    (hc : P.IsGroupChain m (P.groupGaps m (m.recordGroup r)) (P.dartsOf r.out))
    (hseeds : ∀ i ∈ r.out.map m.portAt, i ≤ m.portGaps.length) {o : Fin (C.cut P).size}
    (ho : o ∈ P.dartsOf r.out) (hin : m.isInGroup (m.recordGroup r) (P.cutCode o) = true) :
    ∃ x ∈ P.groupGaps m (m.recordGroup r), (C.cut P).next o = cutEquiv P (.seg x) ∧
      m.portGaps[m.portAt (P.cutCode o)]? = some (gapPair x) := by
  simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hin
  have hglue : m.inCore (m.glueCode (P.cutCode o)) = true := by
    rw [h.glueCode_cutCode]
    exact hc.into o ho
  have hj := h.exists_port hedge (hc.quad o ho).1 (hc.outside o ho) hglue
  rw [CompressedPattern.portOf, if_neg (by rw [hin.1.2]; decide)] at hj
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective o
  rw [cutCode_cutEquiv] at hin
  rw [Equiv.symm_apply_apply] at hj
  rcases u with x | p | p
  · exact absurd hin.1.2 (show ¬ (0 : Fin 3) = 1 by decide)
  · exact ⟨_, (h.mem_groupGaps_portGroup_iff hedge hseeds hj).2
      (by rw [cutCode_cutEquiv]; exact hin.2), by rw [cut_next]; rfl, hj⟩
  · exact absurd hin.1.2 (show ¬ (2 : Fin 3) = 1 by decide)

/-- The ports of a tested record are the gaps of its group in the port list. -/
private theorem mem_recordGroup_iff {r : PurgeRecord}
    (hseeds : ∀ i ∈ r.out.map m.portAt, i ≤ m.portGaps.length)
    (hgroup : ∀ j ∈ m.recordGroup r, j < m.portGaps.length) (j : ℕ) :
    j ∈ m.recordGroup r ↔
      ∃ x ∈ P.groupGaps m (m.recordGroup r), m.portGaps[j]? = some (gapPair x) := by
  constructor
  · intro hj
    obtain ⟨x, hx, -⟩ := h.exists_of_mem_portGaps hedge (List.getElem_mem (hgroup j hj))
    have hg : m.portGaps[j]? = some (gapPair x) := by
      rw [List.getElem?_eq_getElem (hgroup j hj), hx]
    exact ⟨x, (h.mem_groupGaps_portGroup_iff hedge hseeds hg).2 hj, hg⟩
  · rintro ⟨x, hx, hj⟩
    exact (h.mem_groupGaps_portGroup_iff hedge hseeds hj).1 hx

omit h hedge in
/-- Among the cells of a closed set the verticals of the bundle are those of the set. -/
private theorem mem_bundleVerticals_parallelGaps_iff {s : Finset (Place P.count)}
    (hs : P.IsBundleClosed s) {e : Fin (C.cut P).size}
    (he : e ∈ (C.cut P).productDarts (P.bundleVerticals s)) :
    e ∈ P.bundleVerticals P.parallelGaps ↔ e ∈ P.bundleVerticals s := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_bundleVerticals.1 hm
    rw [hs.mem_productDarts_iff, Equiv.symm_apply_apply] at he
    exact mem_bundleVerticals.2 ⟨x, he, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hm
    exact mem_bundleVerticals.2 ⟨x, mem_parallelGaps.2 (hs.parallel x hx), rfl⟩

/-- **A tested record inside the bundle may be collapsed.** -/
theorem isCollapsible_of_bundled {r : PurgeRecord} (hb : r.isBundled = true)
    (hr : m.isBundledLeaf r = true) :
    (C.cut P).IsCollapsible (P.bundleVerticals P.parallelGaps)
      ⟨P.recordNode m r, P.dartsOf r.out, r.lakes⟩ := by
  classical
  obtain ⟨hmap, hc⟩ := h.isGroupChain_of_isBundledLeaf hedge hr
  simp only [CompressedPattern.isBundledLeaf, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨hout, hgroup⟩, hoc⟩, hfull⟩, heul⟩, hmarks⟩ := hr
  have hQ := isUngluable_chainDarts hc.quad
  obtain ⟨D, hD⟩ := hc.exists_plateData h hedge hQ
  set s := P.groupGaps m (m.recordGroup r) with hsdef
  have hseeds : ∀ i ∈ r.out.map m.portAt, i ≤ m.portGaps.length := fun i hi => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hi
    exact List.idxOf_le_length
  have hport : ∀ o ∈ P.dartsOf r.out, ∃ x ∈ s, (C.cut P).next o = cutEquiv P (.seg x) ∧
      m.portGaps[m.portAt (P.cutCode o)]? = some (gapPair x) := fun o ho =>
    h.exists_next_eq_seg hedge hc hseeds ho (hout _ ((P.mem_dartsOf).1 ho)).1.1.1.1
  have houtS : ∀ o ∈ P.dartsOf r.out,
      o ∈ (C.cut P).productDarts (P.bundleVerticals s) := by
    intro o ho
    obtain ⟨x, hx, hn, hj⟩ := hport o ho
    rw [hsdef, CompressedPattern.recordGroup, h.mem_productDarts_groupGaps_iff hedge hseeds
      (hc.quad o ho).1 (hc.outside o ho) (h.glueCode_cutCode o ▸ hc.into o ho)]
    obtain ⟨hin, -⟩ := (hout _ ((P.mem_dartsOf).1 ho)).1.1.1
    simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hin
    rw [CompressedPattern.portOf, if_neg (by rw [hin.1.2]; decide)]
    exact hin.2
  -- the verticals of the part
  have hV : ∀ d : D.kept, D.dartNumber (.old d) ∈ (D.verticals (P.bundleVerticals P.parallelGaps)
      ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding ↔
      d.1 ∈ P.bundleVerticals s :=
    fun d => (Finset.mem_map' _).trans ((PlateData.mem_verticals_old _ _ d).trans
      (mem_bundleVerticals_parallelGaps_iff hc.closed ((IsGroupChain.mem_kept_iff hD _).1 d.2)))
  have hmem : ∀ j, j ∈ m.recordGroup r ↔ ∃ x ∈ s, m.portGaps[j]? = some (gapPair x) :=
    h.mem_recordGroup_iff hedge hseeds fun j hj => by
      by_contra hlt
      simpa [List.getElem?_eq_none (Nat.not_lt.1 hlt)] using hgroup j hj
  have hcov : ∀ x ∈ s, ∃ y ∈ s, gapPair y ∈ m.portGaps ∧ P.bundleSetoid x y := by
    intro x hx
    obtain ⟨y, hyx, hy, j, hj, hjy⟩ := (mem_filter.1 hx).2
    exact ⟨y, mem_filter.2 ⟨mem_univ _, y, P.bundleSetoid.refl' _, hy, j, hj, hjy⟩,
      List.mem_of_getElem? hjy, P.bundleSetoid.symm' hyx⟩
  have hseed := h.exists_out_of_mem_groupGaps hedge hmap hport
  -- the chain
  have hM := IsGroupChain.isMapsOf hD h hmap
  have hG := IsGroupChain.isGroupPart hD h hedge hV hc hmap hmem hcov
  have hP := IsGroupChain.isProductSet hD hedge hV hc fun u hu => hG.glue_mem_verticals hu
  let out' := (P.dartsOf r.out).attach.map fun o =>
    D.dartNumber (.old ⟨o.1, (IsGroupChain.mem_kept_iff hD _).2 (houtS o.1 o.2)⟩)
  have hfor : List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩))
      (P.dartsOf r.out) out' := by
    refine List.forall₂_map_right_iff.2 (List.forall₂_iff_get.2 ⟨List.length_attach.symm,
      fun i h₁ h₂ => ⟨(IsGroupChain.mem_kept_iff hD _).2 (houtS _ (List.get_mem _ _)), ?_⟩⟩)
    refine congrArg (fun v => D.dartNumber (.old v)) (Subtype.ext ?_)
    exact (congrArg Subtype.val (List.getElem_attach h₂) :)
  have houtcode : out'.map (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) =
      r.out.map fun o => (some o, 0, 0) := by
    conv_rhs => rw [← hmap]
    rw [List.map_map, List.map_map]
    exact (List.map_congr_left fun o _ => IsGroupChain.plateCode_old _).trans
      ((P.dartsOf r.out).attach_map_val
        (f := fun o => ((some (P.cutCode o), 0, 0) : PlateCode CutCode)))
  have hcirc := (hM.isChain_iff (IsGroupChain.exists_edgeList hD h)).1 (houtcode.symm ▸ hoc)
  refine ⟨hQ, D, out', ⟨hD.kept_eq.trans ?_, hD.rows_eq⟩, hfor, .inr ⟨hP, fun u => ?_, hcirc,
    IsGroupChain.isBaseConnected hD h hedge hV hc hP (fun u hu => hG.glue_mem_verticals hu) hcirc
      hfor (fun o ho => ⟨_, (hport o ho).choose_spec.1, (hport o ho).choose_spec.2.1⟩) hseed,
    (hG.hasFullEnds_iff h hP).2 hfull,
    (hG.baseEuler_eq_groupEuler h hP hedge).trans heul, ?_, fun o ho hoV => ?_⟩⟩
  · show _ = P.recordNode m r
    rw [recordNode, if_pos hb]
  · obtain ⟨d, rfl⟩ := IsGroupChain.exists_dartNumber_old hD u
    refine (D.mem_productDarts_old d).2 ?_
    have hd : (d.1 : Fin (C.cut P).size) ∈ (C.cut P).productDarts (P.bundleVerticals s) :=
      (IsGroupChain.mem_kept_iff hD _).1 d.2
    show (d.1 : Fin (C.cut P).size) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
    refine PatternedComplex.mem_productDarts_iff.2 ((PatternedComplex.mem_productDarts_iff.1 hd).imp
      ?_ (Or.imp ?_ ?_)) <;>
      exact fun hm => (mem_bundleVerticals.2
        ((mem_bundleVerticals.1 hm).imp fun x hx =>
          ⟨mem_parallelGaps.2 (hc.closed.parallel x hx.1), hx.2⟩))
  · have hm := hG.verticalMarks_eq_groupMarks h hP hedge
    rw [hmarks] at hm
    generalize r.lakes = k at hm ⊢
    refine Int.ofNat.inj (hm.trans ?_)
    fin_cases k <;> rfl
  · obtain ⟨x, hx, hn, -⟩ := hport o ho
    refine (isBundleClosed_parallelGaps.isProductSet hedge).next_not_mem _ hoV ?_
    rw [hn]
    exact mem_bundleVerticals.2 ⟨x, mem_parallelGaps.2 (hc.closed.parallel x hx), rfl⟩

end IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
