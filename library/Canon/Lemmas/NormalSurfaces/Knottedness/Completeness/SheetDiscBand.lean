/-
No sheet disc of a plated cut has a rim when band discs run parallel.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetDiscRim

/-!
# Sheet discs and band discs

The lakes of the cut over a sheet disc of the plated cut are new lakes on one side of the surface,
so the curves along them are an open piece of the surface.  Its frontier sides lie at the rims
beside kept parallel cells, few of its ends are in the lakes and a mark crossed inside gives a
branch of the seams, so it is a band disc.  The surface then runs parallel along it, and the lakes
at its rims are in the product part, which a sheet disc avoids: there is no sheet disc.

## Main results

* `PatternedComplex.Pattern.not_isSheetDisc_plated`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

namespace Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {t : Point P.count → Bool}
  {rs : List (C.cut P).CapRecord} {D : (C.cut P).PlateData}
  (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
  (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
    (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))

variable {S : (C.cut P).CollapseSetting D}
  (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))

include hD hout in
/-- A dart of the product part at a vertex gives a kept new lake of the product part there. -/
theorem exists_beside_of_mem_product {a x : Fin ((C.cut P).plated D).size}
    (hx : ((C.cut P).plated D).vertexSetoid a x)
    (hxp : x ∈ ((C.cut P).plated D).productDarts
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
          D.dartNumber.toEmbedding)) :
    ∃ w : Point P.count, cutEquiv P (.beside (P.arc w)) ∈ D.kept ∧
      cutEquiv P (.beside (P.arc w)) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      ((C.cut P).plated D).vertexSetoid a (S.old (cutEquiv P (.beside (P.arc w)))) := by
  have hrot : ∀ w : Point P.count,
      (C.cut P).rot (cutEquiv P (.beside (P.arc w))) = cutEquiv P (.seg w.place) := fun w => by
    rw [cut_rot_beside, P.arc_arc]
  obtain ⟨z, rfl⟩ := D.dartNumber.surjective x
  rcases z with ⟨z, hz⟩ | ⟨i, j⟩ | ⟨i, f⟩
  rotate_left
  · exact (not_mem_productDarts_plate hD hout (.inl ⟨j, rfl⟩) hxp).elim
  · exact (not_mem_productDarts_plate hD hout (.inr ⟨f, rfl⟩) hxp).elim
  rw [← S.old_of_mem hz] at hx
  have hzp := (D.mem_productDarts_old ⟨z, hz⟩).1 hxp
  have hold : ∀ {y}, y ∈ D.kept →
      ((C.cut P).plated D).vertexSetoid (S.old y) (S.old ((C.cut P).rot y)) := fun {y} hy => by
    refine Relation.EqvGen.rel _ _ (Or.inl ?_)
    rw [← next_flip ((C.cut P).plated D), S.flip_old hy, S.next_old (D.flip_mem _ hy),
      next_flip]
  obtain ⟨y, hyk, hyv, hyp⟩ : ∃ y ∈ D.kept,
      ((C.cut P).plated D).vertexSetoid (S.old z) (S.old y) ∧
        y ∈ P.bundleVerticals P.parallelGaps := by
    rcases mem_productDarts_iff.1 hzp with h | h | h
    · exact ⟨z, hz, Setoid.refl' _ _, h⟩
    · exact ⟨_, D.rot_mem _ hz, hold hz, h⟩
    · exact ⟨_, D.rot_mem _ (D.rot_mem _ hz),
        Setoid.trans' _ (hold hz) (hold (D.rot_mem _ hz)), h⟩
  obtain ⟨g, hg, rfl⟩ := mem_bundleVerticals.1 hyp
  obtain ⟨w, -, hwg, -, -⟩ := (mem_parallelGaps.1 hg).exists_points
  subst hwg
  have hwk : cutEquiv P (.beside (P.arc w)) ∈ D.kept := by
    have := D.rot_mem _ (D.rot_mem _ hyk)
    rwa [← hrot, (C.cut P).rot_rot_rot] at this
  have hwp : cutEquiv P (.beside (P.arc w)) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
    rw [← IsProductSet.rot_mem_productDarts_iff, hrot]
    exact mem_productDarts_iff.2 (.inl hyp)
  refine ⟨w, hwk, hwp, Setoid.trans' _ hx (Setoid.trans' _ hyv ?_)⟩
  rw [← hrot]
  exact Setoid.symm' _ (hold hwk)

include hD hout hV in
open scoped Classical in
/-- **A mark crossed inside the curves gives a seam branch**: three marked lakes of the cut meet
there, all heads, away from the product part. -/
theorem isSeamBranch_below {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hsep : (C.cut P).HasSeparateCaps) (hreg : (C.cut P).HasRegularVertices)
    (hregD : ((C.cut P).plated D).HasRegularVertices) (R : S.Refinements)
    {W T A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W T A) {b : Bool} (hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b)
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    {u : Point P.count} (hk : C.kind u.1 = .lake) (hm : C.mark u.1 = true) (hsu : s u = true)
    (hh : ¬ R.IsHidden (cutEquiv P (.beside (P.arc u))))
    (hex : ((C.cut P).plated D).IsExitOf A (R.below (cutEquiv P (.beside (P.arc u)))))
    (hinner : ∀ w, circleSetoid P.flipPoint P.gluePoint u w → s w = true →
      cutEquiv P (.beside (P.arc w)) ∈ R.overLakes A) :
    R.IsHead (cutEquiv P (.beside (P.arc u))) ∧ ((C.cut P).plated D).IsSeamBranch
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W A (R.below (cutEquiv P (.beside (P.arc u)))) := by
  obtain ⟨v, -, hvk, huv, hvs, -, -⟩ := exists_other_lakePoint hs hk
  let e₀ := cutEquiv P (.beside (P.arc u))
  let e₁ := cutEquiv P (.seg u.place)
  let e₂ := cutEquiv P (.along v)
  have hkq : C.kind (P.arc u).1 = .lake := (P.kind_arc u).trans hk
  have hrot : ∀ w : Point P.count,
      (C.cut P).rot (cutEquiv P (.beside (P.arc w))) = cutEquiv P (.seg w.place) := fun w => by
    rw [cut_rot_beside, P.arc_arc]
  have h₁ : (C.cut P).vertexSetoid e₀ e₁ := Relation.EqvGen.rel _ _ (Or.inl (hrot u).symm)
  have h₂ : (C.cut P).vertexSetoid e₀ e₂ := by
    refine Setoid.trans' _ ((vertexSetoid_beside_iff hs (p' := P.arc (P.flipPoint v))).2
      ⟨by rw [P.arc_arc, P.arc_arc]; exact Setoid.trans' _ huv (circleSetoid_left _ _ v),
        by rw [hs.arc, hs.arc, hsu, hs.flip, hvs, hsu]; rfl⟩) ?_
    exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl (hrot _).symm))
      (Relation.EqvGen.rel _ _ (Or.inl (by rw [cut_rot_seg_place, P.flipPoint_flipPoint])))
  have hdist : e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ :=
    ⟨(cutEquiv P).injective.ne nofun, (cutEquiv P).injective.ne nofun,
      (cutEquiv P).injective.ne nofun⟩
  let M : Finset (Fin (C.cut P).size) := {e₀, e₁, e₂}
  have hM : ∀ e ∈ M, (C.cut P).kind e = .lake ∧ (C.cut P).mark e = true ∧
      (C.cut P).vertexSetoid e₀ e := by
    intro e he
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨cut_kind P _, (cut_mark P _).trans (decide_eq_true hkq), Setoid.refl' _ _⟩
    · exact ⟨(cut_kind P _).trans hk, (cut_mark P _).trans hm, h₁⟩
    · exact ⟨(cut_kind P _).trans hvk, (cut_mark P _).trans (decide_eq_true hvk), h₂⟩
  have hcyc : ∀ e ∈ M, (C.cut P).turn.SameCycle e₀ e ∧ ¬ R.IsHidden e := by
    intro e he
    obtain ⟨hke, hme, hve⟩ := hM e he
    refine ⟨(sameCycle_turn_iff_vertexSetoid hreg (by rw [cut_kind]; exact nofun)
      (by rw [hke]; decide)).2 hve, ?_⟩
    rintro ⟨k, x, hx, hnr, rfl⟩
    exact hnr (R.isRim_of_mark k x hx hme)
  have hhead : R.IsHead e₀ := by
    by_contra hn
    obtain ⟨f, -, -, -, -, -, -, hall⟩ :=
      R.exists_pair_of_not_isHead hsep (cut_kind P _) hh hn
    have hf : ∀ e ∈ M, e = e₀ ∨ e = f := fun e he => hall e (hcyc e he).1 (hcyc e he).2
    exact hdist.2.2 (((hf e₁ (by simp [M])).resolve_left hdist.1.symm).trans
      ((hf e₂ (by simp [M])).resolve_left hdist.2.1.symm).symm)
  have hheads : ∀ e ∈ M, R.IsHead e := fun e he =>
    hhead.of_sameCycle R hsep (hcyc e he).1 (hcyc e he).2
  have hvertex : ∀ {e}, R.IsHead e → ((C.cut P).vertexSetoid e₀ e ↔
      ((C.cut P).plated D).vertexSetoid (R.below e₀) (R.below e)) := fun {e} he =>
    CollapseSetting.Refinements.IsLift.vertexSetoid_below_iff hsep hreg hregD hhead he
  refine ⟨hhead, hex, fun hw => ?_, fun x hx hxp => ?_, ?_⟩
  · obtain ⟨w, hw'⟩ := D.dartNumber.surjective (R.below e₀)
    obtain ⟨q, hkg, hqk, hqe, -, -⟩ := exists_beside_of_flip_mem_frontier (S := S) hD hout hV
      (hsheet w (hw' ▸ hex.1)) (hw' ▸ hA.not_mem_product _ hex.1) hW (hw'.symm ▸ hw)
    have hqh : R.IsHead (cutEquiv P (.beside q)) := ⟨cut_kind P _, .inl hqk⟩
    obtain rfl := CutDart.beside.inj ((cutEquiv P).injective (hqh.eq_of_below R hhead
      ((R.below_of_mem hqk).trans (hqe.trans hw'))))
    rw [hkq] at hkg
    exact RegionKind.noConfusion hkg
  · -- a dart of the product part at the vertex
    obtain ⟨w, hwk, hwp, hxw⟩ := exists_beside_of_mem_product (S := S) hD hout hx hxp
    have hv : ((C.cut P).plated D).vertexSetoid (R.below e₀)
        (R.below (cutEquiv P (.beside (P.arc w)))) := by rwa [R.below_of_mem hwk]
    obtain ⟨hc, hsw⟩ := (vertexSetoid_beside_iff hs).1
      ((hvertex ⟨cut_kind P _, .inl hwk⟩).2 hv)
    rw [P.arc_arc, P.arc_arc] at hc
    have := (R.mem_overLakes.1 (hinner w hc (by
      rw [hs.arc, hs.arc, hsu] at hsw
      revert hsw; cases s w <;> simp))).2
    rw [R.belowRegion_of_mem hwk, S.old_of_mem hwk] at this
    exact hA.not_mem_product _ this ((D.mem_productDarts_old ⟨_, hwk⟩).2 hwp)
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans ?_ (Finset.card_le_card (s := M.image R.below) fun a ha => ?_)
    · rw [Finset.card_image_of_injOn fun e he e' he' h =>
        (hheads e he).eq_of_below R (hheads e' he') h]
      exact (Finset.card_eq_three.2 ⟨_, _, _, hdist.1, hdist.2.1, hdist.2.2, rfl⟩).ge
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hke, hme, hve⟩ := hM e he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, R.kind_below hke (hcyc e he).2,
        (CollapseSetting.Refinements.mark_below hke (hcyc e he).2).trans hme,
        (hvertex (hheads e he)).1 hve⟩

include hD hout hV in
/-- **One crossed mark at most** is inside the curves along the lakes over a sheet disc. -/
theorem innerMarks_le_one_of_isSheetDisc {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hsep : (C.cut P).HasSeparateCaps) (hreg : (C.cut P).HasRegularVertices)
    (hregD : ((C.cut P).plated D).HasRegularVertices) (R : S.Refinements)
    {W T A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W T A) {b : Bool} (hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b)
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    (hnoalong : ∀ q, cutEquiv P (.along q) ∉ R.overLakes A) {A' : Point P.count → Prop}
    (hA' : ∀ p, A' p ↔ cutEquiv P (.beside (if s p then P.arc p else p)) ∈ R.overLakes A) :
    P.innerMarks A' ≤ 1 := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  let G := R.overLakes A
  have hbranch : ∀ u, C.kind u.1 = .lake → C.mark u.1 = true → P.IsInner A' u → s u = true →
      R.IsHead (bd (P.arc u)) ∧ ((C.cut P).plated D).IsSeamBranch
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding) W A (R.below (bd (P.arc u))) := by
    intro u hk hm hi hsu
    have hkq : C.kind (P.arc u).1 = .lake := (P.kind_arc u).trans hk
    have hq : bd (P.arc u) ∈ G := by simpa [bd, G, hA', hsu] using hi u (Setoid.refl' _ u)
    obtain ⟨hh, hex⟩ := R.isExitOf_below hsep hA.next_mem ⟨hq, by
      rw [boundaryMate_beside, if_neg (by rw [hkq]; decide)]
      exact hnoalong _⟩
    exact isSeamBranch_below hD hout hV hs hsep hreg hregD R hA hsheet hW hk hm hsu hh hex
      fun w hw hsw => by simpa [hA', hsw] using hi w hw
  refine innerMarks_le_one hs fun u v hu hv hum hvm hui hvi hus hvs => ?_
  obtain ⟨hdu, hbu⟩ := hbranch u hu hum hui hus
  obtain ⟨hdv, hbv⟩ := hbranch v hv hvm hvi hvs
  have hvert := (CollapseSetting.Refinements.IsLift.vertexSetoid_below_iff hsep hreg hregD
    hdu hdv).2 (hA.branch_unique _ _ hbu hbv)
  simpa only [P.arc_arc] using ((vertexSetoid_beside_iff hs).1 hvert).1

include hD hout hV in
/-- The lakes over a sheet disc have a frontier side, at its rim beside the product part. -/
theorem exists_isFrontier_overLakes {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (R : S.Refinements) {W T A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W T A) {b : Bool} (hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b)
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    (hsign : ∀ {q}, cutEquiv P (.beside q) ∈ R.overLakes A → s q = false)
    {A' : Point P.count → Prop}
    (hA' : ∀ p, A' p ↔ cutEquiv P (.beside (if s p then P.arc p else p)) ∈ R.overLakes A)
    (harcA : ∀ p, A' (P.arc p) ↔ A' p) : ∃ p, P.IsFrontier A' p := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  let G := R.overLakes A
  have hA'0 : ∀ {q}, s q = false → (A' q ↔ bd q ∈ G) := fun {q} hq => by
    rw [hA', hq]
    exact Iff.rfl
  obtain ⟨d, hd, hdW⟩ := hA.exists_rim
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective d
  obtain ⟨q, hkq, hqk, hqe, hgk, hgp⟩ := exists_beside_of_flip_mem_frontier (S := S) hD hout hV
    (hsheet u hd) (hA.not_mem_product _ hd) hW hdW
  have hqG : bd q ∈ G := by
    refine R.mem_overLakes.2 ⟨cut_kind P _, ?_⟩
    rw [R.belowRegion_of_mem hqk]
    exact hqe ▸ hd
  refine ⟨q, (hA'0 (hsign hqG)).2 hqG, fun hg => ?_⟩
  rw [← harcA, P.arc_gluePoint] at hg
  have hr : s (P.gluePoint (P.arc q)) = false := by
    rw [hs.glue _ ((P.kind_arc q).trans hkq), hs.arc, hsign hqG]
    rfl
  have hrk : bd (P.gluePoint (P.arc q)) ∈ D.kept := by
    have := D.flip_mem _ hgk
    rwa [cut_flip] at this
  have hrA := R.mem_overLakes.1 ((hA'0 hr).1 hg)
  rw [R.belowRegion_of_mem hrk, S.old_of_mem hrk] at hrA
  refine hA.not_mem_product _ hrA.2 ((D.mem_productDarts_old ⟨_, hrk⟩).2 ?_)
  have := (hV.flip_mem_productDarts_iff _).2 hgp
  rwa [cut_flip] at this

include hD hout hV in
open scoped Classical in
/-- **There is no sheet disc** in the plated cut of a normal surface whose band discs run
parallel, with coherent kept parallel gaps and no group received in the bundle. -/
theorem not_isSheetDisc_plated (hN : P.IsNormal) (ht : P.IsCoorientation t)
    (hsteady : C.HasSteadyBridges)
    (hsep : (C.cut P).HasSeparateCaps) (hreg : (C.cut P).HasRegularVertices)
    (hregD : ((C.cut P).plated D).HasRegularVertices)
    (hdisc : ∀ s, P.IsCoorientation s → ∀ A, P.IsBandDisc s A →
      ∀ p, A p → P.HasParallelAbove s p)
    (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y)
    (harc : ∀ i e, D.side i = some e → ∃ q, cutEquiv P (.along q) = e ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next e))
    (R : S.Refinements) {T : Bool → Finset (Fin ((C.cut P).plated D).size)}
    (hTE : ((C.cut P).plated D).IsSheetedEnds
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      T)
    (hT : ∀ b u, D.dartNumber u ∈ T b → InSheet t D u b)
    {W : Finset (Fin ((C.cut P).plated D).size)}
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    (b : Bool) (A : Finset (Fin ((C.cut P).plated D).size)) :
    ¬ ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W (T b) A := by
  intro hA
  let s : Point P.count → Bool := fun p => xor (t p) b
  have hsb : ∀ {q}, s q = false ↔ t q = b := fun {q} => by
    show xor (t q) b = false ↔ t q = b
    cases t q <;> cases b <;> decide
  have hs : P.IsCoorientation s := by
    cases b
    · simpa [s] using ht
    · simpa [s] using ht.not
  have hlake : ∀ a ∈ A, ((C.cut P).plated D).kind a = .lake := fun a ha =>
    hTE.lake b a (hA.subset ha)
  have hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b := fun u hu => hT b u (hA.subset hu)
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hbd : ∀ {p q}, bd p = bd q → p = q := fun e =>
    CutDart.beside.inj ((cutEquiv P).injective e)
  let G := R.overLakes A
  have hGnext : ∀ d ∈ G, (C.cut P).next d ∈ G := fun d =>
    R.next_mem_overLakes hA.next_mem
  have hGbd : ∀ d ∈ G, ∃ q, s q = false ∧ cutEquiv P (.beside q) = d := fun d hd => by
    obtain ⟨q, hq, e⟩ := exists_beside_of_mem_overLakes ht harc R hsheet hd
    exact ⟨q, hsb.2 hq, e⟩
  have hsign : ∀ {q}, bd q ∈ G → s q = false := fun {q} hq => by
    obtain ⟨q', hq', e⟩ := hGbd _ hq
    exact hbd (show bd q' = bd q from e) ▸ hq'
  have hnoalong : ∀ q, cutEquiv P (.along q) ∉ G := fun q hq => by
    obtain ⟨q', -, e⟩ := hGbd _ hq
    exact absurd ((cutEquiv P).injective e) (by simp)
  have hnext : ∀ q, (C.cut P).next (bd q) = bd (P.arc (P.flipPoint q)) := fun q => cut_next P _
  -- the curves along the lakes
  let A' : Point P.count → Prop := fun p => bd (if s p then P.arc p else p) ∈ G
  have harcA : ∀ p, A' (P.arc p) ↔ A' p := fun p => by
    cases hp : s p <;> simp [A', hp, hs.arc, P.arc_arc]
  have hflipA : ∀ p, A' (P.flipPoint p) ↔ A' p := by
    have hfwd : ∀ p, s p = false → (A' (P.flipPoint p) ↔ A' p) := fun p hp => by
      simp only [A', hp, hs.flip, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [← hnext]
      exact ⟨fun h => mem_of_next_mem hGnext h, fun h => hGnext _ h⟩
    intro p
    cases hp : s p
    · exact hfwd p hp
    · have := hfwd (P.flipPoint p) (by rw [hs.flip, hp]; rfl)
      rw [P.flipPoint_flipPoint] at this
      exact this.symm
  have hA'0 : ∀ {q}, s q = false → (A' q ↔ bd q ∈ G) := fun {q} hq => by simp [A', hq]
  have hrim := fun q => exists_rim_beside (S := S) hD hout hV R hsep hA hsheet
    (fun a ha h => hTE.seam b a (hA.subset ha) h) hW (q := q)
  have hfr' : ∀ p, P.IsFrontier A' p → ∀ q, q = (if s p then P.arc p else p) →
      bd q ∈ G ∧ s q = false ∧ C.kind q.1 = .glued ∧ bd (P.gluePoint (P.arc q)) ∉ G := by
    intro p hp q hq
    have hqG : bd q ∈ G := hq ▸ hp.1
    refine ⟨hqG, hsign hqG, ?_, fun hg => hp.2 ?_⟩
    · rw [hq]
      split_ifs
      exacts [(P.kind_arc p).trans hp.kind_eq, hp.kind_eq]
    · show bd _ ∈ G
      rw [hq] at hg
      cases hsp : s p <;>
        simpa [hs.glue p hp.kind_eq, hsp, P.arc_gluePoint, P.arc_arc] using hg
  -- the rim beside the product part
  obtain ⟨p₀, hp₀⟩ : ∃ p, P.IsFrontier A' p :=
    exists_isFrontier_overLakes hD hout hV hs R hA hsheet hW (fun {q} hq => hsign hq)
      (fun _ => Iff.rfl) harcA
  -- the gaps above the frontier are across from kept parallel cells
  have hside : ∀ p, P.IsFrontier A' p →
      P.IsStrip (P.upperGap s p) ∧ ¬ P.IsInwardGap s (P.upperGap s p) := by
    intro p hp
    obtain ⟨hqG, hsq, hkq, hrG⟩ := hfr' p hp _ rfl
    obtain ⟨-, -, -, hrk, hrp⟩ := hrim _ hqG hkq hrG
    refine isStrip_upperGap_of_rim hD hV hs (fun y hy hk => ?_) hp.kind_eq rfl hsq hrk hrp
    cases b
    · simpa [s] using (hcoh y hy hk).1
    · simpa [s] using (hcoh y hy hk).2
  have hlakeEnds : P.lakeEnds A' ≤ 2 := lakeEnds_le_two_of_isSheetDisc hD hout hV hs hsteady R
    hsep hA hsheet (fun a ha h => hTE.seam b a (hA.subset ha) h) hW hnoalong (fun _ => Iff.rfl)
    hflipA hfr'
  have hmarks : P.innerMarks A' ≤ 1 := innerMarks_le_one_of_isSheetDisc hD hout hV hs hsep hreg
    hregD R hA hsheet hW hnoalong fun _ => Iff.rfl
  have hband : P.IsBandDisc s A' := isBandDisc_of_beside hs hGbd hGnext
    (fun d hd e he => R.connected_overLakes hA.next_mem hlake hsep hA.connected hd he)
    ((R.euler_overLakes_iff hA.next_mem hlake hsep).2 hA.euler) (fun p => Iff.rfl) ⟨p₀, hp₀⟩ hside
    (by omega)
  -- the surface runs parallel at the rim
  obtain ⟨hqG, hsq, hkq, hrG⟩ := hfr' p₀ hp₀ _ rfl
  obtain ⟨hqk, ⟨hqA, -⟩, -⟩ := hrim _ hqG hkq hrG
  set q := if s p₀ then P.arc p₀ else p₀
  have hcurve : ∀ x, P.SameCurve q x → A' x := fun x hx =>
    (Iff.of_eq (circleSetoid_le (r := Setoid.ker A') (fun p => propext (harcA p).symm)
      (fun p => propext (hflipA p).symm) hx)).1 ((hA'0 hsq).2 hqG)
  have hpar := hN.isParallelGap_upperGap hs (p := q)
    fun x hx => hdisc s hs A' hband x (hcurve x hx)
  rw [upperGap_of_down hsq] at hpar
  refine hA.not_mem_product _ hqA ?_
  rw [S.old_of_mem hqk, D.mem_productDarts_old]
  have h₁ : cutEquiv P (.seg (P.gapBefore q)) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hpar, rfl⟩))
  rw [← hV.next_mem_productDarts_iff, next_seg_gapBefore, ← hV.flip_mem_productDarts_iff,
    cut_flip] at h₁
  exact h₁

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
