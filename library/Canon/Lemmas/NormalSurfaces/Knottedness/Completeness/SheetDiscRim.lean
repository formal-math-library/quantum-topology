/-
The rims and ends of the lakes over a sheet disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Pattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.OverLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.PlatedSheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetExits
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimUntouched
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetBandDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseTurn

/-!
# The lakes over a sheet disc

The lakes of the cut over a sheet disc of the plated cut are new lakes on one side of the surface.
An exit beside a glued side is a kept new lake at a rim, with the product part across, and the gap
above a point there is a strip that does not point inward. The curves along these lakes have at
most two ends in the lakes.

## Main results

* `PatternedComplex.Pattern.exists_beside_of_mem_overLakes`: the lakes are on one side.
* `PatternedComplex.Pattern.lakeEnds_le_two_of_isSheetDisc`: few ends are in the lakes.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

/-- An exit of the lakes over a set lies over an exit of the set. -/
theorem CollapseSetting.Refinements.isExitOf_below {C : PatternedComplex} {D : C.PlateData}
    {S : C.CollapseSetting D} (R : S.Refinements) (hsep : C.HasSeparateCaps)
    {A : Finset (Fin (C.plated D).size)} (hN : ∀ a ∈ A, (C.plated D).next a ∈ A) {d : Fin C.size}
    (hd : C.IsExitOf (R.overLakes A) d) :
    ¬ R.IsHidden d ∧ (C.plated D).IsExitOf A (R.below d) := by
  obtain ⟨hdA, hm⟩ := hd
  have hk := (R.mem_overLakes.1 hdA).1
  have hh : ¬ R.IsHidden d := fun hh => hm (R.boundaryMate_mem_overLakes hN hh hdA)
  exact ⟨hh, (R.mem_overLakes_iff hN hk hh).1 hdA,
    fun h => hm ((R.boundaryMate_mem_overLakes_iff hN hsep hk hh).2 h)⟩

namespace Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {t : Point P.count → Bool}
  {rs : List (C.cut P).CapRecord} {D : (C.cut P).PlateData}
  (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
  (hout : ∀ r ∈ rs, ∀ o ∈ r.out,
    (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))

include hD hout in
/-- The plates are outside the product part, when no group is received in it. -/
theorem not_mem_productDarts_plate {v : D.PlateDart} {i : Fin D.sides}
    (hv : (∃ j, v = .side (i, j)) ∨ ∃ f, v = .cover i f) :
    D.dartNumber v ∉ ((C.cut P).plated D).productDarts
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
          D.dartNumber.toEmbedding) := by
  rw [D.mem_productDarts_side v i hv]
  rintro ⟨k, -, e, he, hep⟩
  obtain ⟨r, hr, o, ho, rfl⟩ := hD.exists_of_side he
  exact hout r hr o ho hep

variable {S : (C.cut P).CollapseSetting D}
  (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))

include hD hout hV in
/-- A dart of a sheet off the product part with its edge in the frontier is a kept new lake, and
across its edge lies the product part. -/
theorem exists_beside_of_flip_mem_frontier {u : D.PlateDart} {b : Bool} (hu : InSheet t D u b)
    (hnp : D.dartNumber u ∉ ((C.cut P).plated D).productDarts
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding))
    {W : Finset (Fin ((C.cut P).plated D).size)}
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    (hf : ((C.cut P).plated D).flip (D.dartNumber u) ∈ W) :
    ∃ q, C.kind q.1 = .glued ∧ cutEquiv P (.beside q) ∈ D.kept ∧
      S.old (cutEquiv P (.beside q)) = D.dartNumber u ∧
      cutEquiv P (.along (P.gluePoint (P.arc q))) ∈ D.kept ∧
      cutEquiv P (.along (P.gluePoint (P.arc q))) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  obtain ⟨hk, hne⟩ := (hW _).1 hf
  rw [PlateData.plated_flip_apply] at hk hne
  rw [PlateData.plated_kind_apply] at hk
  rw [PlateData.plated_glue_apply] at hne
  have hcorner : ∀ {i j c}, D.IsCorner (i, j) c →
      c ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
    rintro i j _ ⟨e, he, rfl⟩ hc
    obtain ⟨r, hr, o, ho, rfl⟩ := hD.exists_of_side he
    refine hout r hr o ho ?_
    obtain ⟨n, hn⟩ := j
    clear he
    induction n with
    | zero => exact hc
    | succ n ih =>
      refine ih (by omega) ?_
      rwa [Function.iterate_succ_apply', hV.next_mem_productDarts_iff] at hc
  rcases u with ⟨d, hd⟩ | x | ⟨i, f⟩
  · obtain ⟨q, hq, -⟩ := hu
    subst hq
    rw [show D.plateFlip (.old ⟨cutEquiv P (.beside q), hd⟩) =
      .old ⟨_, D.flip_mem _ hd⟩ from rfl] at hk hne
    have hflip : (C.cut P).flip (cutEquiv P (.beside q)) = cutEquiv P (.along q) := cut_flip P _
    have hkq : C.kind q.1 = .glued := by
      change (C.cut P).kind ((C.cut P).flip _) = _ at hk
      rw [hflip, cut_kind] at hk
      exact hk
    have hq₁ : (C.cut P).flip (cutEquiv P (.beside q)) ∉
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun h =>
      hnp ((D.mem_productDarts_old ⟨_, hd⟩).2 ((hV.flip_mem_productDarts_iff _).1 h))
    refine ⟨q, hkq, hd, S.old_of_mem hd, ?_⟩
    by_cases hx : ∃ x, D.IsCorner x ((C.cut P).flip (cutEquiv P (.beside q)))
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      rw [D.plateGlue_corner hx, D.mem_productDarts_old] at hne
      exact absurd (iff_of_false hq₁ (not_mem_productDarts_plate hD hout (.inl ⟨j, rfl⟩))) hne
    · rw [D.plateGlue_old (D.flip_mem _ hd) hx, D.mem_productDarts_old,
        D.mem_productDarts_old] at hne
      have hg : (C.cut P).glue ((C.cut P).flip (cutEquiv P (.beside q))) =
          cutEquiv P (.along (P.gluePoint (P.arc q))) := by
        rw [hflip, cut_glue, cutGlue, if_pos hkq]
      refine ⟨hg ▸ D.glue_mem _ (D.flip_mem _ hd) fun i e j he hc => hx ⟨(i, j), e, he, hc⟩, ?_⟩
      rw [← hg]
      exact (iff_false_left hq₁).not.1 hne |> not_not.1
  · exact hu.elim
  · obtain ⟨j, hj⟩ : ∃ j, D.plateFlip (.cover i f) = .side (i, j) := by
      cases f
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    rw [hj] at hk hne
    have hside := not_mem_productDarts_plate (D := D) hD hout (v := .side (i, j)) (.inl ⟨j, rfl⟩)
    refine absurd (iff_of_false hside ?_) hne
    obtain ⟨e, he⟩ : ∃ e, D.side i = some e := by
      simp only [PlateData.plateKind] at hk
      split_ifs at hk with hs
      exact Option.isSome_iff_exists.1 hs
    rw [D.plateGlue_side (x := (i, j)) ⟨e, he, rfl⟩, D.mem_productDarts_old]
    exact hcorner ⟨e, he, rfl⟩

/-- New lakes on one side stay there along a step inside a region of a part. -/
theorem beside_emb_congr (ht : P.IsCoorientation t) {b : Bool} (R : S.Refinements)
    {k : Fin S.count} {z z' : Fin (S.part k).size}
    (hzz : (S.part k).kind z = .lake ∧ (z' = (S.part k).next z ∨
      (¬ (S.part k).IsRim (R.cell k) (R.path k) z ∧ z' = (S.part k).boundaryMate z))) :
    ((S.part k).IsOffChain (S.out k) z ∧ ∃ q, t q = b ∧ cutEquiv P (.beside q) = S.emb k z) =
      ((S.part k).IsOffChain (S.out k) z' ∧
        ∃ q, t q = b ∧ cutEquiv P (.beside q) = S.emb k z') := by
  have hr := R.isRefinement k
  have hnext : ∀ q, (C.cut P).next (cutEquiv P (.beside q)) =
      cutEquiv P (.beside (P.arc (P.flipPoint q))) := fun q => cut_next P _
  have hflipq : ∀ q, t q = b → t (P.arc (P.flipPoint q)) = b := fun q hq => by
    rw [ht.arc, ht.flip, Bool.not_not, hq]
  have hcross : ∀ y, (S.part k).IsOffChain (S.out k) y →
      ¬ (S.part k).IsRim (R.cell k) (R.path k) y →
      (∃ q, t q = b ∧ cutEquiv P (.beside q) = S.emb k y) →
      ∃ q, t q = b ∧ cutEquiv P (.beside q) = S.emb k ((S.part k).boundaryMate y) := by
    rintro y hy hrim ⟨q, hq, hqe⟩
    have hkq : C.kind q.1 = .glued := by
      cases hkq : C.kind q.1 with
      | glued => rfl
      | lake => exact absurd (R.isRim_of_mark k y hy (by simp [← hqe, cutMark, hkq])) hrim
      | cap => exact absurd hkq (P.kind_ne_cap q)
    refine ⟨P.gluePoint (P.arc q), ?_, ?_⟩
    · rw [ht.glue _ ((P.kind_arc q).trans hkq), ht.arc, Bool.not_not, hq]
    · rw [← (R.boundaryMate_of_isHidden hy hrim).2.1, ← hqe, boundaryMate_beside, if_pos hkq]
  obtain ⟨hz, rfl | ⟨hrim, rfl⟩⟩ := hzz
  · refine propext ⟨fun ⟨ho, q, hq, hqe⟩ => ⟨S.isOffChain_next ho, _, hflipq q hq, ?_⟩,
      fun ⟨ho, q, hq, hqe⟩ => ⟨⟨hz, fun hq' =>
        ho.2 ((S.shape k).chain.next_mem_quadDarts_iff.2 hq')⟩, P.flipPoint (P.arc q), ?_, ?_⟩⟩
    · rw [← hnext, hqe, S.emb_next]
    · rw [ht.flip, ht.arc, Bool.not_not, hq]
    · refine (C.cut P).next.injective ?_
      rw [hnext, P.flipPoint_flipPoint, P.arc_arc, hqe, S.emb_next]
  · refine propext ⟨fun ⟨ho, hq⟩ => ⟨(R.boundaryMate_of_isHidden ho hrim).1, hcross z ho hrim hq⟩,
      fun ⟨ho, hq⟩ => ?_⟩
    have hrim' := mt hr.isRim_boundaryMate_iff.1 hrim
    refine ⟨⟨hz, fun hq' => hrim (R.face_quad hq').1⟩, ?_⟩
    simpa only [boundaryMate_boundaryMate] using hcross _ ho hrim' hq

/-- **The lakes over a part of a sheet are new lakes on its side.** -/
theorem exists_beside_of_mem_overLakes (ht : P.IsCoorientation t) {b : Bool}
    (harc : ∀ i e, D.side i = some e → ∃ q, cutEquiv P (.along q) = e ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next e))
    (R : S.Refinements) {A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ∀ u, D.dartNumber u ∈ A → InSheet t D u b) {d : Fin (C.cut P).size}
    (hd : d ∈ R.overLakes A) : ∃ q, t q = b ∧ cutEquiv P (.beside q) = d := by
  obtain ⟨hk, hbA⟩ := R.mem_overLakes.1 hd
  obtain ⟨u, hu⟩ := D.dartNumber.surjective (R.belowRegion d)
  have hsheet := hA u (hu ▸ hbA)
  rcases CollapseSetting.Refinements.lake_cases S hk with hkept | ⟨k, x, hx, rfl⟩
  · rw [R.belowRegion_of_mem hkept, S.old_of_mem hkept] at hu
    obtain rfl := D.dartNumber.injective hu
    obtain ⟨q, hq, hqb⟩ := hsheet
    exact ⟨q, hqb, hq⟩
  rw [R.belowRegion_emb] at hu
  have hr := R.isRefinement k
  rcases u with ⟨z, hz⟩ | y | ⟨i, f⟩
  · exact absurd (S.old_of_mem hz ▸ hu.symm ▸ hr.face_cell x hx.1) (R.not_cell_old k z hz)
  · exact hsheet.elim
  obtain ⟨l, e, hil, he, hlab⟩ := hsheet
  obtain ⟨r, hre, hrb⟩ := (sideLabel_endEdge ht harc he f).2.1 b hlab
  obtain ⟨j, hj, hc⟩ : ∃ j, D.plateFlip (.side (l, j)) = .cover l f ∧
      D.IsCorner (l, j) (endEdge f e) := by
    cases f
    exacts [⟨0, rfl, e, he, rfl⟩, ⟨2, rfl, e, he, rfl⟩]
  have hg : (C.cut P).glue (endEdge f e) ∉ D.kept := by
    obtain ⟨e', he', hce⟩ := id hc
    exact hce ▸ D.glue_side_not_mem l e' j he'
  obtain ⟨k', w, hw, hwe⟩ := S.exists_quad_of_glue hc.mem hg
  obtain ⟨hwk, -, -, hwl⟩ := S.chain_dart k' hw
  have hrk : C.kind r.1 = .glued := by
    rwa [hwe, (C.cut P).kind_glue, ← hre, cut_kind] at hwk
  set r' := P.gluePoint (P.arc r) with hr'def
  have hwr : S.emb k' w = cutEquiv P (.along r') := by
    rw [hwe, ← hre, cut_glue, cutGlue, if_pos hrk]
  have hr't : t r' = b := by
    rw [hr'def, ht.glue _ ((P.kind_arc r).trans hrk), ht.arc, Bool.not_not, hrb]
  have hxe : S.emb k' ((S.part k').flip w) = cutEquiv P (.beside r') := by
    rw [S.emb_flip, hwr, cut_flip]
    rfl
  have hxq : (S.part k').flip w ∉ (S.part k').quadDarts (S.out k') := fun hq => by
    have h := (S.chain_dart k' hq).1
    rw [hxe, cut_kind] at h
    exact RegionKind.noConfusion h
  have hx₀ : (S.part k').IsOffChain (S.out k') ((S.part k').flip w) :=
    ⟨(S.kind_emb k' _ hxq).trans (by rw [hxe, cut_kind]; rfl), hxq⟩
  have hmate : (S.part k').boundaryMate w = (S.part k').flip w :=
    boundaryMate_eq_flip (by rw [hwl]; decide) (by rw [hx₀.1]; decide)
  -- the seed is in the region of the cover
  obtain ⟨hcell, hpath⟩ := R.path_across k' w hw
  have hface := (R.isRefinement k').face_path _ ((R.isRefinement k').cell_flip _ |>.2 hcell)
    ((S.part k').flip w) (by
      rw [(R.isRefinement k').path_flip _ hcell, hpath]
      simp [hmate])
  rw [hwe, S.across_of_isCorner (by rwa [(C.cut P).glue_glue]), PlateData.plated_flip_apply,
    hj] at hface
  have hcover : ((C.cut P).plated D).SameRegion (D.dartNumber (.cover i f))
      (D.dartNumber (.cover l f)) := by
    obtain ⟨n, rfl⟩ := hil.exists_nat_pow_eq
    clear he hlab hc hj hg hwe hface hil hre
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ', Perm.mul_apply]
      cases f
      · refine ⟨1, ?_⟩
        rw [zpow_one, PlateData.plated_next_apply]
        rfl
      · refine Perm.SameCycle.symm ⟨1, ?_⟩
        rw [zpow_one, PlateData.plated_next_apply]
        exact congrArg D.dartNumber (congrArg (PlateData.PlateDart.cover · true)
          (D.succ.symm_apply_apply _))
  have hreg := hcover.trans hface
  rw [hu] at hreg
  obtain rfl := R.eq_of_cell k k' _ (hr.cell_of_sameRegion (hr.face_cell x hx.1) hreg)
    ((R.isRefinement k').face_cell _ hx₀.1)
  -- spread it over the region
  have key := Setoid.eqvGen_le (s := Setoid.ker fun z => (S.part k).IsOffChain (S.out k) z ∧
    ∃ q, t q = b ∧ cutEquiv P (.beside q) = S.emb k z)
    (fun z z' h => beside_emb_congr ht R h)
    (hr.face_connected _ x hx₀.1 hx.1 hreg.symm)
  exact ((Iff.of_eq key).1 ⟨hx₀, r', hr't, hxe.symm⟩).2

/-- The other side of the edge at a rim end in the lakes is on the frontier. -/
theorem isFrontier_flipPoint_of_isRim (hsteady : C.HasSteadyBridges) {A : Point P.count → Prop}
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {p : Point P.count} (hp : A p)
    (hpk : C.kind p.1 = .lake) (hpr : P.IsRim A p) : P.IsFrontier A (P.flipPoint p) := by
  set g := P.gluePoint (P.flipPoint p) with hgdef
  have hfg : C.kind (P.flipPoint g).1 ≠ .glued := by
    rw [hgdef, fst_flipPoint, fst_gluePoint, fst_flipPoint]
    by_cases hk : C.kind (C.flip p.1) = .glued
    · rw [hsteady _ hk, C.flip_flip, hpk]
      decide
    · rw [glue_eq_self_iff.2 hk, C.flip_flip, hpk]
      decide
  refine ⟨(hflip p).2 hp, fun hg => ?_⟩
  obtain ⟨-, x, hx, hxA⟩ := hpr
  let M : Point P.count → Prop := fun y =>
    y = p ∨ y = P.flipPoint p ∨ y = g ∨ y = P.flipPoint g
  have hf : ∀ y, M y → M (P.flipPoint y) := by
    rintro y (rfl | rfl | rfl | rfl) <;> simp [M, P.flipPoint_flipPoint]
  have hgl : ∀ y, M y → M (P.gluePoint y) := by
    rintro y (rfl | rfl | rfl | rfl)
    · simp [M, P.gluePoint_eq_self (p := y) (by rw [hpk]; decide)]
    · exact .inr (.inr (.inl rfl))
    · simp [M, hgdef, P.gluePoint_gluePoint]
    · simp [M, P.gluePoint_eq_self hfg]
  have hM : M p ↔ M x := Iff.of_eq (circleSetoid_le (r := Setoid.ker M)
    (fun y => propext ⟨hf y, fun h => P.flipPoint_flipPoint y ▸ hf _ h⟩)
    (fun y => propext ⟨hgl y, fun h => P.gluePoint_gluePoint y ▸ hgl _ h⟩) hx)
  refine hxA ?_
  rcases hM.1 (.inl rfl) with rfl | rfl | rfl | rfl
  exacts [hp, (hflip p).2 hp, hg, (hflip g).2 hg]

include hV in
/-- Beside a kept arc of the product part both gaps above are kept and parallel. -/
theorem isParallelGap_of_along_mem_product {s : Point P.count → Bool} {r g : Point P.count}
    (hsr : s r = false) (hs : P.IsCoorientation s) (hrk : cutEquiv P (.along r) ∈ D.kept)
    (hrp : cutEquiv P (.along r) ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hg : g = r ∨ g = P.arc r) :
    P.IsParallelGap (P.upperGap s g) ∧ cutEquiv P (.seg (P.upperGap s g)) ∈ D.kept := by
  rcases hg with rfl | rfl
  · rw [upperGap_of_down hsr]
    have hk : cutEquiv P (.seg (P.gapBefore g)) ∈ D.kept :=
      mem_of_next_mem (fun _ => D.next_mem) (by rwa [next_seg_gapBefore])
    refine ⟨?_, hk⟩
    rw [← next_seg_gapBefore, hV.next_mem_productDarts_iff,
      isBundleClosed_parallelGaps.mem_productDarts_iff, symm_apply_apply,
      mem_parallelGaps] at hrp
    exact hrp
  · rw [upperGap_of_up (by rw [hs.arc, hsr]; rfl)]
    refine ⟨?_, ?_⟩
    · rw [isBundleClosed_parallelGaps.mem_productDarts_iff, symm_apply_apply,
        mem_parallelGaps] at hrp
      exact hrp
    · have hb := D.rot_mem _ (D.flip_mem _ hrk)
      rwa [cut_flip, cutFlip, cut_rot_beside] at hb

include hD hV in
/-- The gap above a point at a rim, across from a kept arc of the product part, is a strip that
does not point inward, when the kept parallel gaps do not. -/
theorem isStrip_upperGap_of_rim {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsInwardGap s y) {p q : Point P.count} (hkp : C.kind p.1 = .glued)
    (hq : q = if s p then P.arc p else p) (hsq : s q = false)
    (hrk : cutEquiv P (.along (P.gluePoint (P.arc q))) ∈ D.kept)
    (hrp : cutEquiv P (.along (P.gluePoint (P.arc q))) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    P.IsStrip (P.upperGap s p) ∧ ¬ P.IsInwardGap s (P.upperGap s p) := by
  have hkq : C.kind q.1 = .glued := by
    rw [hq]
    split_ifs
    exacts [(P.kind_arc p).trans hkp, hkp]
  have hsr : s (P.gluePoint (P.arc q)) = false := by
    rw [hs.glue _ ((P.kind_arc _).trans hkq), hs.arc, hsq]
    rfl
  have hg : P.gluePoint p = P.gluePoint (P.arc q) ∨
      P.gluePoint p = P.arc (P.gluePoint (P.arc q)) := by
    subst hq
    cases hsp : s p
    · right
      simp [P.arc_gluePoint, P.arc_arc]
    · left
      simp [P.arc_arc]
  obtain ⟨hpar, hkept⟩ := isParallelGap_of_along_mem_product hV hsr hs hrk hrp hg
  have hk : C.kind (P.gluePoint p).1 = .glued := by
    rw [fst_gluePoint, C.kind_glue, hkp]
  have hup := upperGap_gluePoint hs hk
  rw [P.gluePoint_gluePoint] at hup
  refine ⟨hup ▸ hpar.isStrip.glueGap ?_, ?_⟩
  · cases hsg : s (P.gluePoint p)
    · rw [upperGap_of_down hsg]
      exact hk
    · rw [upperGap_of_up hsg]
      exact hk
  · rw [isInwardGap_upperGap_congr hs (circleSetoid_right _ _ p)]
    exact hcoh _ hpar (hD.kept_eq ▸ hkept)

include hD hout hV in
/-- An exit of the lakes over a sheet disc beside a glued side is a kept new lake at a rim, with
the product part across. -/
theorem exists_rim_beside (R : S.Refinements) (hsep : (C.cut P).HasSeparateCaps)
    {W T A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W T A)
    {b : Bool} (hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b)
    (hseam : ∀ a ∈ A, ((C.cut P).plated D).boundaryMate a ∉ T →
      ((C.cut P).plated D).mark a = true)
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    {q : Point P.count} (hq : cutEquiv P (.beside q) ∈ R.overLakes A) (hkq : C.kind q.1 = .glued)
    (hr : cutEquiv P (.beside (P.gluePoint (P.arc q))) ∉ R.overLakes A) :
    cutEquiv P (.beside q) ∈ D.kept ∧
      ((C.cut P).plated D).IsExitOf A (S.old (cutEquiv P (.beside q))) ∧
      ((C.cut P).plated D).flip (S.old (cutEquiv P (.beside q))) ∈ W ∧
      cutEquiv P (.along (P.gluePoint (P.arc q))) ∈ D.kept ∧
      cutEquiv P (.along (P.gluePoint (P.arc q))) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  obtain ⟨hh, hex⟩ := R.isExitOf_below hsep hA.next_mem (d := cutEquiv P (.beside q))
    ⟨hq, by rwa [boundaryMate_beside, if_pos hkq]⟩
  have hf : ((C.cut P).plated D).flip (R.below (cutEquiv P (.beside q))) ∈ W := by
    refine (hA.exit _ hex).resolve_right fun hT' => ?_
    have := hseam _ hex.1 hT'
    rw [CollapseSetting.Refinements.mark_below (cut_kind P _) hh, cut_mark] at this
    simp [cutMark, hkq] at this
  obtain ⟨u, hu⟩ := D.dartNumber.surjective (R.below (cutEquiv P (.beside q)))
  obtain ⟨q', -, hq'k, hq'e, hgk, hgp⟩ := exists_beside_of_flip_mem_frontier (S := S) hD hout hV
    (hsheet u (hu ▸ hex.1)) (hu ▸ hA.not_mem_product _ hex.1) hW (hu.symm ▸ hf)
  have hqk : cutEquiv P (.beside q) ∈ D.kept := by
    refine (CollapseSetting.Refinements.lake_cases S (cut_kind P _)).resolve_right ?_
    rintro ⟨k, x, hx, e⟩
    obtain ⟨a, ha, hxa⟩ : (S.part k).IsRim (R.cell k) (R.path k) x :=
      by_contra fun hx' => hh ⟨k, x, hx, hx', e⟩
    rw [← e, R.below_emb ha hxa] at hu
    exact R.not_cell_old k _ hq'k (hq'e ▸ hu.symm ▸ ha)
  rw [R.below_of_mem hqk] at hu hex hf
  obtain rfl : q' = q :=
    CutDart.beside.inj ((cutEquiv P).injective (S.old_inj hq'k hqk (hq'e.trans hu)))
  exact ⟨hqk, hex, hf, hgk, hgp⟩

include hD hout hV in
/-- **The curves over a sheet disc have two ends in the lakes at most**: at each the frontier of
the disc changes between a rim and a seam, and it changes an even number of times. -/
theorem lakeEnds_le_two_of_isSheetDisc {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hsteady : C.HasSteadyBridges) (R : S.Refinements) (hsep : (C.cut P).HasSeparateCaps)
    {W T A : Finset (Fin ((C.cut P).plated D).size)}
    (hA : ((C.cut P).plated D).IsSheetDisc
      ((D.verticals (P.bundleVerticals P.parallelGaps)
        ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
      W T A)
    {b : Bool} (hsheet : ∀ u, D.dartNumber u ∈ A → InSheet t D u b)
    (hseamT : ∀ a ∈ A, ((C.cut P).plated D).boundaryMate a ∉ T →
      ((C.cut P).plated D).mark a = true)
    (hW : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding)))
    (hnoalong : ∀ q, cutEquiv P (.along q) ∉ R.overLakes A) {A' : Point P.count → Prop}
    (hA' : ∀ p, A' p ↔ cutEquiv P (.beside (if s p then P.arc p else p)) ∈ R.overLakes A)
    (hflip : ∀ p, A' (P.flipPoint p) ↔ A' p)
    (hfr : ∀ p, P.IsFrontier A' p → ∀ q, q = (if s p then P.arc p else p) →
      cutEquiv P (.beside q) ∈ R.overLakes A ∧ s q = false ∧ C.kind q.1 = .glued ∧
        cutEquiv P (.beside (P.gluePoint (P.arc q))) ∉ R.overLakes A) :
    P.lakeEnds A' ≤ 2 := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hnext : ∀ q, (C.cut P).next (bd q) = bd (P.arc (P.flipPoint q)) := fun q => cut_next P _
  -- the seam at a lake end and its type
  have hseam : ∀ z, bd z ∈ R.overLakes A → C.kind z.1 = .lake → bd z ∈ D.kept →
      ((C.cut P).plated D).IsExitOf A (S.old (bd z)) ∧
        ((C.cut P).plated D).flip (S.old (bd z)) ∉ W := by
    intro z hz hzk hzd
    obtain ⟨-, hex⟩ := R.isExitOf_below hsep hA.next_mem (d := bd z) ⟨hz, by
      rw [boundaryMate_beside, if_neg (by rw [hzk]; decide)]
      exact hnoalong z⟩
    rw [R.below_of_mem hzd] at hex
    refine ⟨hex, fun hw => ?_⟩
    have := ((hW _).1 hw).1
    rw [S.flip_old hzd, S.kind_old (D.flip_mem _ hzd), cut_flip, cut_kind] at this
    simp [cutKind, cutFlip, hzk] at this
  have hchg : ∀ p, A' p → C.kind p.1 = .lake → P.IsRim A' p →
      bd (if s p then P.flipPoint p else p) ∈ D.kept ∧ C.kind (P.flipPoint p).1 = .glued ∧
      ∃ e, ((C.cut P).plated D).IsExitOf A (S.old (bd (if s p then P.flipPoint p else p))) ∧
        ((C.cut P).plated D).IsRimStep (((C.cut P).plated D).IsExitOf A)
          (S.old (bd (if s p then P.flipPoint p else p))) e ∧
        ¬ (((C.cut P).plated D).flip (S.old (bd (if s p then P.flipPoint p else p))) ∈ W ↔
          ((C.cut P).plated D).flip e ∈ W) := by
    intro p hp hpk hpr
    have hfront := isFrontier_flipPoint_of_isRim hsteady hflip hp hpk hpr
    obtain ⟨hqG, -, hkq, hrG⟩ := hfr _ hfront _ rfl
    obtain ⟨hqk, hqx, hqW, -, -⟩ :=
      exists_rim_beside (S := S) hD hout hV R hsep hA hsheet hseamT hW hqG hkq hrG
    rw [hs.flip] at hqk hqx hqW
    have hup := (hA' p).1 hp
    cases hsp : s p
    · simp only [hsp, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hqk hqx hqW hup ⊢
      change bd _ ∈ D.kept at hqk
      rw [← hnext] at hqk
      have hk : bd p ∈ D.kept := mem_of_next_mem (fun _ => D.next_mem) hqk
      obtain ⟨hex, hnW⟩ := hseam p hup hpk hk
      refine ⟨hk, hfront.kind_eq, _, hex, ⟨0, rfl, ?_, nofun⟩, fun e => hnW (e.2 ?_)⟩
      · rw [Function.iterate_zero_apply, S.next_old hk, hnext]
        exact hqx
      · rw [S.next_old hk, hnext]
        exact hqW
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hqk hqx hqW hup ⊢
      have hn : (C.cut P).next (bd (P.flipPoint p)) = bd (P.arc p) := by
        rw [hnext, P.flipPoint_flipPoint]
      have hk : bd (P.arc p) ∈ D.kept := hn ▸ D.next_mem hqk
      obtain ⟨hex, hnW⟩ := hseam (P.arc p) hup ((P.kind_arc p).trans hpk) hk
      refine ⟨hqk, hfront.kind_eq, _, hqx, ⟨0, rfl, ?_, nofun⟩, fun e => hnW ?_⟩
      · rw [Function.iterate_zero_apply, S.next_old hqk, hn]
        exact hex
      · have := e.1 hqW
        rwa [S.next_old hqk, hn] at this
  have hle : P.lakeEnds A' ≤ Nat.card {d // ((C.cut P).plated D).IsExitOf A d ∧
      ∃ e, ((C.cut P).plated D).IsRimStep (((C.cut P).plated D).IsExitOf A) d e ∧
        ¬ (((C.cut P).plated D).flip d ∈ W ↔ ((C.cut P).plated D).flip e ∈ W)} := by
    refine Nat.card_le_card_of_injective (fun p =>
      ⟨S.old (bd (if s p.1 then P.flipPoint p.1 else p.1)), ?_⟩) fun p p' e => ?_
    · obtain ⟨-, -, e, h₁, h₂, h₃⟩ := hchg _ p.2.1 p.2.2.1 p.2.2.2
      exact ⟨h₁, e, h₂, h₃⟩
    · have e' := CutDart.beside.inj ((cutEquiv P).injective
        (S.old_inj (hchg _ p.2.1 p.2.2.1 p.2.2.2).1 (hchg _ p'.2.1 p'.2.2.1 p'.2.2.2).1
          (congrArg Subtype.val e)))
      have hne : ∀ u v : {p // A' p ∧ C.kind p.1 = .lake ∧ P.IsRim A' p},
          u.1 ≠ P.flipPoint v.1 := fun u v h => by
        have := (hchg _ v.2.1 v.2.2.1 v.2.2.2).2.1
        rw [← h, u.2.2.1] at this
        exact RegionKind.noConfusion this
      cases hp : s p.1 <;> cases hp' : s p'.1 <;> simp only [hp, hp', Bool.false_eq_true,
        if_false, if_true] at e'
      · exact Subtype.ext e'
      · exact absurd e' (hne p p')
      · exact absurd e'.symm (hne p' p)
      · exact Subtype.ext (P.flipPoint.injective e')
  obtain ⟨m, hm⟩ := even_card_changes (fun d => hA.next_mem d)
    (fun d => ((C.cut P).plated D).flip d ∈ W)
  have := hA.changes_le
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
