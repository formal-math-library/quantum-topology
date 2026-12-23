/-
Discs of the stage with plates that avoid the rims on one sheet have a trivial side off them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CollapseGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PlatedVerticals
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimFalse
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.UsefulOff
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseSetting

/-!
# Untouched rims in the stage with plates

A disc of the cut with plates that misses the rims of the product part on one sheet is one of the
cut, and a trivial side there holds none of these rims: where band discs run parallel, each class
left is coherent and no group is collapsed into one. The sheets are those of the signs of the new
lakes beside the surface.

## Main results

* `PatternedComplex.Pattern.IsLeafList.glue_seg_mem_keptDarts`.
* `PatternedComplex.Pattern.IsLeafList.exists_isTrivialSide_rims_false`: the trivial side.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- The dart that follows the vertical below a point is the one along it. -/
theorem next_seg_gapBefore (q : Point P.count) :
    (C.cut P).next (cutEquiv P (.seg (P.gapBefore q))) = cutEquiv P (.along q) := by
  rw [cut_next]
  exact congrArg _ (P.cutNext_seg_eq_along rfl rfl)

variable {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
  {es rs : List (C.cut P).CapRecord}

/-- A kept dart of the bundle is glued to a kept one, when no group is collapsed into it. -/
theorem IsLeafList.glue_seg_mem_keptDarts (h : IsLeafList hV es rs)
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {d : Fin (C.cut P).size} (hd : d ∈ (C.cut P).keptDarts rs)
    (hdV : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).glue d ∈ (C.cut P).keptDarts rs := by
  rw [mem_keptDarts]
  intro r hr hmem
  refine mem_keptDarts.1 hd r hr ?_
  have := (h.collapse.collapsible r hr).glue_mem_of_mem_set
    (fun x => hV.next_mem_productDarts_iff x)
    (fun o ho => ⟨(h.collapse.out_mem r hr o ho).1, hout r hr o ho⟩) hmem
    (by rwa [(C.cut P).glue_glue])
  rwa [(C.cut P).glue_glue] at this

/-- A class of the bundle with a kept gap is kept, when no group is collapsed into it. -/
theorem IsLeafList.seg_mem_keptDarts_of_bundleSetoid (h : IsLeafList hV es rs)
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {x y : Place P.count} (hxy : P.bundleSetoid x y) :
    cutEquiv P (.seg x) ∈ (C.cut P).keptDarts rs ↔
      cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs := by
  have hclosed : ∀ d, d ∈ (C.cut P).keptDarts rs → (C.cut P).flip d ∈ (C.cut P).keptDarts rs ∧
      (C.cut P).next d ∈ (C.cut P).keptDarts rs := fun d hd => by
    simp only [mem_keptDarts] at hd ⊢
    refine ⟨fun r hr e => hd r hr ?_, fun r hr e => hd r hr ?_⟩
    · have := (h.collapse.collapsible r hr).closed.2 _ e
      rwa [(C.cut P).flip_flip] at this
    · exact mem_of_next_mem (fun z hz => (h.collapse.collapsible r hr).next_mem hz) e
  have hglue : ∀ u, P.IsParallelGap u → C.kind u.1 = .glued →
      cutEquiv P (.seg u) ∈ (C.cut P).keptDarts rs →
      cutEquiv P (.seg (P.glueGap u)) ∈ (C.cut P).keptDarts rs := fun u hu hk hd => by
    have := h.glue_seg_mem_keptDarts hout hd (mem_productDarts_iff.2
      (.inl (mem_bundleVerticals.2 ⟨u, mem_parallelGaps.2 hu, rfl⟩)))
    rwa [cut_glue, cutGlue, if_pos hk] at this
  have hmate : ∀ u, P.IsParallelGap u → cutEquiv P (.seg u) ∈ (C.cut P).keptDarts rs →
      cutEquiv P (.seg (P.stripMate u)) ∈ (C.cut P).keptDarts rs := fun u hu hd => by
    obtain ⟨-, q, -, hq, -, -⟩ := hu.isStrip
    have := (hclosed _ (hclosed _ hd).2).2
    rw [← hq, next_seg_gapBefore, cut_next] at this
    rwa [stripMate_eq hq]
  have hflip : ∀ u, cutEquiv P (.seg u) ∈ (C.cut P).keptDarts rs →
      cutEquiv P (.seg (P.flipGap u)) ∈ (C.cut P).keptDarts rs := fun u hd => by
    have := (hclosed _ hd).1
    rwa [cut_flip_seg] at this
  induction hxy with
  | rel u v huv =>
    obtain ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ := huv
    · exact ⟨hflip u, fun e => P.flipGap_flipGap u ▸ hflip _ e⟩
    · exact ⟨hmate u hu, fun e => hu.isStrip.stripMate.2 ▸ hmate _ hv e⟩
    · exact ⟨hglue u hu hk, fun e => P.glueGap_glueGap u ▸
        hglue _ hv ((C.kind_glue _).trans hk) e⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A rim vertical left in the stage with plates has the dart beside its point after it. -/
theorem flip_next_old_seg_gapBefore {D : (C.cut P).PlateData} (S : (C.cut P).CollapseSetting D)
    {q : Point P.count} (he : cutEquiv P (.seg (P.gapBefore q)) ∈ D.kept) :
    cutEquiv P (.beside q) ∈ D.kept ∧
      ((C.cut P).plated D).flip (((C.cut P).plated D).next
        (S.old (cutEquiv P (.seg (P.gapBefore q))))) = S.old (cutEquiv P (.beside q)) := by
  have hnext : (C.cut P).flip ((C.cut P).next (cutEquiv P (.seg (P.gapBefore q)))) =
      cutEquiv P (.beside q) := by
    rw [next_seg_gapBefore, cut_flip]
    rfl
  exact ⟨hnext ▸ D.flip_mem _ (D.next_mem he),
    by rw [S.next_old he, S.flip_old (D.next_mem he), hnext]⟩

/-- A vertical of the bundle in the stage with plates is an old one below a point, when no group
is collapsed into the bundle. -/
theorem exists_eq_old_seg_gapBefore {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
    (S : (C.cut P).CollapseSetting D)
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {v : Fin ((C.cut P).plated D).size}
    (hv : v ∈ (D.verticals (P.bundleVerticals P.parallelGaps)
      ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) :
    ∃ q : Point P.count, cutEquiv P (.seg (P.gapBefore q)) ∈ D.kept ∧
      P.IsParallelGap (P.gapBefore q) ∧ v = S.old (cutEquiv P (.seg (P.gapBefore q))) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨e, rfl⟩ : ∃ e, w = .old e := by
    rcases w with e | ⟨i, j⟩ | ⟨i, f⟩
    · exact ⟨e, rfl⟩
    · obtain ⟨-, k, -, e, he, heV⟩ : (j = 1 ∨ j = 3) ∧ ∃ k, D.succ.SameCycle i k ∧
          ∃ e, D.side k = some e ∧
            e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
        simpa [PlateData.verticals] using hw
      obtain ⟨r, hr, o, ho, rfl⟩ := hD.exists_of_side he
      exact absurd heV (hout r hr o ho)
    · simp [PlateData.verticals] at hw
  obtain ⟨y, hy, hey⟩ := mem_bundleVerticals.1 ((D.mem_verticals_old _ _ e).1 hw)
  obtain ⟨-, q, -, hq, -, -⟩ := (mem_parallelGaps.1 hy).isStrip
  subst hq
  have he : cutEquiv P (.seg (P.gapBefore q)) ∈ D.kept := hey ▸ e.2
  refine ⟨q, he, mem_parallelGaps.1 hy, ?_⟩
  rw [S.old_of_mem he]
  simp [hey]

/-- A vertical of the bundle left in the stage with plates is glued to one of the bundle exactly
when the gap glued to it is parallel. -/
theorem IsLeafList.glue_old_seg_mem_productDarts_iff (h : IsLeafList hV es rs)
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
    (S : (C.cut P).CollapseSetting D) {q : Point P.count} (hk : C.kind q.1 = .glued)
    (he : cutEquiv P (.seg (P.gapBefore q)) ∈ D.kept) (hpar : P.IsParallelGap (P.gapBefore q)) :
    (S.old (cutEquiv P (.seg (P.gapBefore q))) ∈ ((C.cut P).plated D).productDarts
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding) ↔
      ((C.cut P).plated D).glue (S.old (cutEquiv P (.seg (P.gapBefore q)))) ∈
        ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding)) ↔
      P.IsParallelGap (P.glueGap (P.gapBefore q)) := by
  have hk' : C.kind (P.gapBefore q).1 = .glued := hk
  set d := cutEquiv P (.seg (P.gapBefore q)) with hddef
  have hdV : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hpar, rfl⟩))
  have hglue : (C.cut P).glue d = cutEquiv P (.seg (P.glueGap (P.gapBefore q))) := by
    rw [hddef, cut_glue, cutGlue, if_pos hk']
    rfl
  have hg : (C.cut P).glue d ∈ D.kept :=
    hD.kept_eq.symm ▸ h.glue_seg_mem_keptDarts hout (hD.kept_eq ▸ he) hdV
  rw [S.glue_old he hg, S.old_of_mem he, S.old_of_mem hg, D.mem_productDarts_old,
    D.mem_productDarts_old]
  refine ⟨fun e => ?_, fun hp => iff_of_true hdV (mem_productDarts_iff.2
    (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hp, hglue.symm⟩)))⟩
  have := Pattern.isParallelGap_glue hV subset_rfl (d := d)
    (by simpa [dartGap, hddef] using hpar) (e.1 hdV)
  rwa [hglue, Equiv.symm_apply_apply] at this

open scoped Classical in
/-- **A disc of the stage with plates that misses the rims on one sheet has a trivial side off
them.** The sheets hold the new lakes by the sign of their points; the disc is carried to the cut,
which is useful off some darts, and trivial sides come back. -/
theorem IsLeafList.exists_isTrivialSide_rims_false (h : IsLeafList hV es rs) (hN : P.IsNormal)
    {t : Point P.count → Bool} (ht : P.IsCoorientation t) (hsteady : C.HasSteadyBridges)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices) (hclosed : (C.cut P).HasClosedMarks)
    (hdisc : ∀ s, P.IsCoorientation s → ∀ A, P.IsBandDisc s A →
      ∀ p, A p → P.HasParallelAbove s p)
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y)
    {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
    (S : (C.cut P).CollapseSetting D) {T : Bool → Finset (Fin ((C.cut P).plated D).size)}
    (hT : ∀ b p, cutEquiv P (.beside p) ∈ D.kept →
      (S.old (cutEquiv P (.beside p)) ∈ T b ↔ t p = b))
    {W : Finset (Fin ((C.cut P).plated D).size)}
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    {N : Finset (Fin (C.cut P).size)} (hu : (C.cut P).IsUsefulOff N)
    {R : ((C.cut P).plated D).Pattern}
    (hlift : ∃ L : (C.cut P).Pattern, L.IsDisc ∧ L.crossings ≤ 3 ∧
      (∀ d ∈ D.kept, L.count d = R.count (S.old d)) ∧ (∀ d ∈ N, L.count d = 0) ∧
      ∀ col, L.IsTrivialSide col → ∃ col', R.IsTrivialSide col' ∧
        ∀ d ∈ D.kept, (C.cut P).kind d = .lake → col' ⟨S.old d, 0⟩ = col ⟨d, 0⟩)
    (b : Bool)
    (hrim : ∀ v ∈ (D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding,
      v ∈ W → ((C.cut P).plated D).flip (((C.cut P).plated D).next v) ∈ T b →
      R.count v = 0 ∧ R.count (((C.cut P).plated D).next v) = 0) :
    ∃ col, R.IsTrivialSide col ∧
      ∀ v ∈ (D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding,
      v ∈ W → ((C.cut P).plated D).flip (((C.cut P).plated D).next v) ∈ T b →
        col ⟨((C.cut P).plated D).flip (((C.cut P).plated D).next v), 0⟩ = false ∧
        col ⟨((C.cut P).plated D).flip (((C.cut P).plated D).next v), Fin.last _⟩ = false := by
  let s : Point P.count → Bool := fun p => xor (t p) b
  have hs : P.IsCoorientation s := by
    cases b
    · simpa [s] using ht
    · simpa [s] using ht.not
  have hinward : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsInwardGap s y := fun y hy hk => by
    cases b
    · simpa [s] using (hcoh y hy hk).1
    · simpa [s] using (hcoh y hy hk).2
  -- the rim of a class left in the stage with plates
  have hrimDart : ∀ q, C.kind q.1 = .glued → s q = false →
      P.IsParallelGap (P.upperGap s q) →
      cutEquiv P (.seg (P.upperGap s q)) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsParallelGap (P.upperGap s (P.gluePoint q)) →
      cutEquiv P (.beside q) ∈ D.kept ∧
      S.old (cutEquiv P (.seg (P.upperGap s q))) ∈ (D.verticals
        (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding ∧
      S.old (cutEquiv P (.seg (P.upperGap s q))) ∈ W ∧
      ((C.cut P).plated D).flip (((C.cut P).plated D).next
        (S.old (cutEquiv P (.seg (P.upperGap s q))))) = S.old (cutEquiv P (.beside q)) ∧
      S.old (cutEquiv P (.beside q)) ∈ T b := by
    intro q hk hsq hpar hkept hno
    rw [upperGap_gluePoint hs hk] at hno
    rw [upperGap_of_down hsq] at hpar hkept hno ⊢
    have hd : cutEquiv P (.seg (P.gapBefore q)) ∈ D.kept := hD.kept_eq.symm ▸ hkept
    obtain ⟨hb, hnext⟩ := flip_next_old_seg_gapBefore S hd
    refine ⟨hb, ?_, (hW _).2 ⟨(S.kind_old hd).trans ((cut_kind P _).trans hk),
      fun e => hno ((h.glue_old_seg_mem_productDarts_iff hout hD S hk hd hpar).1 e)⟩, hnext, ?_⟩
    · rw [S.old_of_mem hd]
      refine Finset.mem_map_equiv.2 ?_
      simpa using (D.mem_verticals_old _ _ ⟨_, hd⟩).2
        (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hpar, rfl⟩)
    · rw [hT b q hb]
      revert hsq
      simp only [s]
      cases t q <;> cases b <;> simp
  obtain ⟨L, hL, hcr, hcount, hLN, hback⟩ := hlift
  obtain ⟨colL, hcolL⟩ := hu L hL hcr hLN
  obtain ⟨col, hcol, hval⟩ := hback colL hcolL
  refine ⟨col, hcol, fun v hv hvW hvT => ?_⟩
  obtain ⟨hzero, hzero'⟩ := hrim v hv hvW hvT
  -- the vertical is an old one over a class left
  obtain ⟨q, he, hyp, rfl⟩ := exists_eq_old_seg_gapBefore hD S hout hv
  obtain ⟨hb, hdart⟩ := flip_next_old_seg_gapBefore S he
  rw [hdart] at hvT ⊢
  have hsq : s q = false := by
    have := (hT b q hb).1 hvT
    simp [s, this]
  have hkq : C.kind q.1 = .glued := by
    have := ((hW _).1 hvW).1
    rwa [S.kind_old he, cut_kind] at this
  have hkept : cutEquiv P (.seg (P.upperGap s q)) ∈ (C.cut P).keptDarts rs := by
    rw [upperGap_of_down hsq]
    exact hD.kept_eq ▸ he
  have hqout : ¬ P.IsParallelGap (P.upperGap s (P.gluePoint q)) := fun hp => by
    rw [upperGap_gluePoint hs hkq, upperGap_of_down hsq] at hp
    exact ((hW _).1 hvW).2 ((h.glue_old_seg_mem_productDarts_iff hout hD S hkq he hyp).2 hp)
  have hcb : R.count (S.old (cutEquiv P (.beside q))) = 0 := by
    rw [← hdart, Pattern.count_flip]
    exact hzero'
  have hfalse : col ⟨S.old (cutEquiv P (.beside q)), 0⟩ = false := by
    rw [hval _ hb (cut_kind P _)]
    refine h.apply_beside_eq_false hN hs hsteady hseam hsep hreg hclosed (hdisc s hs)
      (x := P.upperGap s q) (fun z hz => ?_)
      (fun z hz => (h.seg_mem_keptDarts_of_bundleSetoid hout hz).1 hkept)
      (fun r hr o ho e => hout r hr o ho (productDarts_bundleVerticals_subset (fun z hz => ?_) e))
      hcolL hL hcr (fun u hku hsu hxu hpu hno => ?_) hkq hsq (Setoid.refl' _ _) ?_ hqout
    · refine hinward z ?_ ((h.seg_mem_keptDarts_of_bundleSetoid hout hz).1 hkept)
      rcases bundleSetoid_eq_or hz with rfl | e
      · rwa [upperGap_of_down hsq]
      · exact e.2
    · rcases bundleSetoid_eq_or (Finset.mem_filter.1 hz).2 with rfl | e
      · rwa [upperGap_of_down hsq]
      · exact e.2
    · obtain ⟨hub, hu1, hu2, hu3, hu4⟩ := hrimDart u hku hsu hpu
        ((h.seg_mem_keptDarts_of_bundleSetoid hout hxu).1 hkept) hno
      rw [hcount _ hub, ← hu3, Pattern.count_flip]
      exact (hrim _ hu1 hu2 (hu3.symm ▸ hu4)).2
    · rwa [upperGap_of_down hsq]
  refine ⟨hfalse, ?_⟩
  rwa [show (Fin.last (R.count (S.old (cutEquiv P (.beside q))))) = 0 from
    Fin.ext (by simp [hcb])]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
