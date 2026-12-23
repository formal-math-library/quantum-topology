/-
The children of the prism cells obey the rules on pieces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Counts
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PrismShapes

/-!
# The children of pieces

A curve that misses an end of a prism makes all its children prisms with a new lake as an end, and
so do parallel cells.  The other children come from curves through both ends: their excess is no
more, they are at most twice the weight many and a cell below twenty-four is not cut.  A child of
weight twenty-four of a cell that is cut keeps one side of one curve with old tails, with two of
them at a bridge or with four at an uncrossed side, which is glued and is then the only glued side,
unless the child has a new lake as an end.  Hence a cell of weight twenty-four has at most two of
them and gains no multiplicity.

## Main results

* `Pattern.IsNormal.exists_side_of_weight_le`, `Pattern.IsNormal.isBesidePrism_or_card_glued_le`.
* `Pattern.IsNormal.hasPieceChildren`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- The bridge darts of a cell come in pairs. -/
private theorem two_le_card_bridgeDarts {C' : PatternedComplex} {e : Fin C'.size}
    (hb : (bridgeDarts (cellDarts e)).card ≠ 0) : 2 ≤ (bridgeDarts (cellDarts e)).card := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hb)
  obtain ⟨hxe, hxb⟩ := Finset.mem_filter.1 hx
  refine le_trans ?_ (Finset.card_le_card (s := {x, C'.flip x}) fun y hy => ?_)
  · rw [Finset.card_pair (C'.flip_ne x).symm]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · rw [Finset.mem_singleton.1 hy]
      exact Finset.mem_filter.2 ⟨flip_mem_cellDarts hxe, hxb.2, by
        rw [C'.flip_flip]; exact hxb.1⟩

/-- A bridge of a prism is a vertical, between two glued sides. -/
private theorem eight_le_of_bridge {d : Fin C.size} {V N : Finset (Fin C.size)}
    (hB : C.IsBridgeless) (hd : IsPrism d V) (hsub : N ⊆ cellDarts d)
    (hb : {x ∈ N | C.IsBridge x}.card ≠ 0) :
    8 ≤ ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card ∧
      ∃ x ∈ N, x ∈ V ∧ C.IsBridge x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hb)
  obtain ⟨hxN, hxb⟩ := Finset.mem_filter.1 hx
  have hxd := hsub hxN
  have hxV : x ∈ V := by
    rcases hd.cases_of_mem hxd with hv | hv | hv
    · exact absurd hxb fun h => by simp [IsBridge, hd.kind_end_dart hv] at h
    · exact hv
    · exact absurd hxb fun h => by simp [IsBridge, hd.kind_end_dart hv] at h
  exact ⟨hd.eight_le_card_glued hxV (hd.flip_mem x hxV) hxd (flip_mem_cellDarts hxd) hxb.1 hxb.2
    (Finset.disjoint_left.2 fun y hy hy' => hB x ((sameRegion_of_mem_sideDarts hy).trans
      (sameRegion_of_mem_sideDarts hy').symm)), x, hxN, hxV, hxb⟩

namespace Pattern

variable {P : C.Pattern} {d : Fin C.size} {V : Finset (Fin C.size)}

/-- The children of a cell without points are its darts at the starts of their edges. -/
theorem card_filter_le_of_forall_count_eq {u : P.CutDart} (hu : C.cellSetoid d (P.origin u))
    (h0 : ∀ q : Point P.count, q.1 ∉ cellDarts d) (p : Fin (C.cut P).size → Prop)
    [DecidablePred p] (π : Fin C.size → Prop) [DecidablePred π]
    (hp : ∀ x : Place P.count, p (cutEquiv P (.seg x)) → π x.1) :
    {e ∈ cellDarts (cutEquiv P u) | p e}.card ≤ {x ∈ cellDarts d | π x}.card := by
  refine (Finset.card_le_card (t := ({e | C.cellSetoid d (P.origin ((cutEquiv P).symm e)) ∧ p e} :
    Finset (Fin (C.cut P).size))) fun e he => ?_).trans ?_
  · obtain ⟨he, hpe⟩ := Finset.mem_filter.1 he
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hpe⟩
    rw [Equiv.symm_apply_apply]
    exact Setoid.trans' _ hu (SameCutCell.cellSetoid_origin (PatternedComplex.mem_cellDarts.1 he))
  rw [card_origin_filter]
  simp only [h0, false_and, Finset.filter_false, Finset.card_empty, Nat.add_zero]
  refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨-, hxd, hpx⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxd, hp x hpx⟩
  · obtain ⟨-, hxd, -⟩ := Finset.mem_filter.1 hx
    have hc : P.count x.1 = 0 := by
      by_contra hne
      exact h0 ⟨x.1, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ hxd
    refine Place.ext_val e ?_
    have := x.2.2
    have := y.2.2
    have : P.count y.1 = 0 := (congrArg P.count e).symm.trans hc
    omega

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- A cell without points is cut into one. -/
theorem sameCutCell_of_forall_count_eq (h0 : ∀ q : Point P.count, q.1 ∉ cellDarts d)
    {u v : P.CutDart} (hu : C.cellSetoid d (P.origin u)) (hv : C.cellSetoid d (P.origin v)) :
    P.SameCutCell u v := by
  by_contra hne
  obtain ⟨q, hq, -⟩ := hP.exists_bounds_label_ne hC (Setoid.trans' _ (Setoid.symm' _ hu) hv) hne
  refine h0 q ?_
  rw [cellDarts_eq_of_cellSetoid hu]
  exact (hP.farSide_at_point hC hq).1

variable (hV : C.IsVertexCapped) (hB : C.IsBridgeless) (hd : IsPrism d V)
include hV hB hd

variable (hcr : ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
    C.Crosses (P.curveDarts q) e)
include hcr

omit hV hB in
/-- The bridge darts of the cell are those kept and those cut off. -/
private theorem card_bridge_split {u : P.CutDart} {q : Point P.count}
    (hsub : P.farSide u q ⊆ cellDarts d) :
    {x ∈ cellDarts d \ P.farSide u q | C.IsBridge x}.card +
        (bridgeDarts (innerDarts (P.curveDarts q) (P.farSide u q))).card =
      (bridgeDarts (cellDarts d)).card := by
  rw [← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [bridgeDarts, innerDarts, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨?_, fun ⟨hx, hxb⟩ => ?_⟩
    · rintro (⟨⟨hx, -⟩, hxb⟩ | ⟨⟨hx, -⟩, hxb⟩)
      exacts [⟨hx, hxb⟩, ⟨hsub hx, hxb⟩]
    · by_cases hxT : x ∈ P.farSide u q
      · refine Or.inr ⟨⟨hxT, fun hxX => ?_⟩, hxb⟩
        obtain ⟨j, -⟩ := mem_curveDarts.1 hxX
        exact hP.not_isBridge_of_point hC hd hcr (q := ⟨x, j⟩) hx hxb
      · exact Or.inl ⟨⟨hx, hxT⟩, hxb⟩
  · exact Finset.disjoint_left.2 fun x hx hx' =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2
        (Finset.mem_filter.1 (Finset.mem_filter.1 hx').1).1

/-- **A child of weight twenty-four outside the parallel cells keeps one side of one curve**, with
the darts and bridges that make the twenty-four. -/
theorem exists_side_of_weight_le {u : P.CutDart} (hu : C.cellSetoid d (P.origin u))
    (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d)
    (hw : weight (cellDarts (cutEquiv P u)) ≤ 24)
    (hprod : cutEquiv P u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ∃ q, P.Bounds u q ∧ (∀ r, P.Bounds u r → P.SameCurve q r) ∧
      (cellDarts d \ P.farSide u q).Nonempty ∧
      (∀ x ∈ cellDarts d \ P.farSide u q, P.SameCutCell u (.seg ⟨x, 0⟩)) ∧
      (bridgeDarts (cellDarts (cutEquiv P u))).card =
        {x ∈ cellDarts d \ P.farSide u q | C.IsBridge x}.card ∧
      (cellDarts d \ P.farSide u q).card + 3 * (bridgeDarts (cellDarts (cutEquiv P u))).card = 12 ∧
      (legDarts (P.curveDarts q) (cellDarts d \ P.farSide u q)).card = 4 := by
  have hK : cellDarts (P.origin u) = cellDarts d := (cellDarts_eq_of_cellSetoid hu).symm
  have h24 := hP.le_weight_child hC hV hB hd hcr hu hne
  obtain ⟨n, c, hc⟩ := P.exists_isBoundingFamily u
  have hpiece := hP.isPiece hC hc
  have hleg : ∀ i, (legDarts (P.curveDarts (c i)) (P.farSide u (c i))).card = 4 ∧
      (legDarts (P.curveDarts (c i)) (cellDarts d \ P.farSide u (c i))).card = 4 := fun i => by
    have hq : (c i).1 ∈ cellDarts d := hK ▸ (hP.farSide_at_point hC (hc.bounds i)).1
    have h8 := hd.card_crossed_eq hC (hP.isNormalCrossing (c i))
      (hP.isCrossingPotential hC (c i)) (hcr _ hq)
    have hT := hP.isCurveSide_farSide hC u (c i)
    have hN := hP.isCurveSide_nearSide hC u (c i)
    rw [hK] at hN
    have hflip := (hP.isNormalCrossing (c i)).flip_mem
    have hKflip : ∀ x ∈ cellDarts d, C.flip x ∈ cellDarts d := fun x hx => flip_mem_cellDarts hx
    have hsub : P.farSide u (c i) ⊆ cellDarts d := hK ▸ hpiece.subset i
    have h₁ := hT.two_mul_card_legs hflip hN hsub hKflip
    have h₂ := hN.two_mul_card_legs hflip (by rwa [Finset.sdiff_sdiff_eq_self hsub])
      Finset.sdiff_subset hKflip
    omega
  have htot := hP.card_cellDarts_cut hC hc
  simp only [hK, fun i => (hleg i).1, Finset.sum_const, Finset.card_fin, smul_eq_mul] at htot
  have hall : ∀ x ∈ cellDarts d, (∀ i, x ∉ P.farSide u (c i)) →
      P.SameCutCell u (.seg ⟨x, 0⟩) := fun x hx hxf =>
    hP.sameCutCell_seg_zero hC (hK ▸ hx) fun q hq hqf => by
      obtain ⟨i, hi⟩ := hc.covers q hq
      exact hxf i (hi.farSide_eq u ▸ hqf)
  have hsub : ∀ i, P.farSide u (c i) ⊆ cellDarts d := fun i => hK ▸ hpiece.subset i
  simp only [weight] at hw h24
  rcases n with - | - | n
  · obtain ⟨q, hq⟩ := hne
    exfalso
    by_cases h : P.SameCutCell u (.beside q)
    · obtain ⟨i, -⟩ := hc.covers q h
      exact i.elim0
    · obtain ⟨r, hr, -⟩ := hP.exists_bounds_label_ne hC (u := u) (v := .beside q)
        (Setoid.trans' _ (Setoid.symm' _ hu) (PatternedComplex.mem_cellDarts.1 hq)) h
      obtain ⟨i, -⟩ := hc.covers r hr
      exact i.elim0
  · have e₁ : ∀ f : Fin (0 + 1) → ℕ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
    have hbt := hP.card_bridgeDarts_cut hC hc
    simp only [e₁, hK] at htot hbt
    have hdisj := Finset.card_sdiff_add_card_eq_card (hsub 0)
    have hbr := hP.card_bridge_split hC hd hcr (hsub 0)
    refine ⟨c 0, hc.bounds 0, fun r hr => ?_, ⟨(c 0).1, Finset.mem_sdiff.2
      ⟨hK ▸ (hP.farSide_at_point hC (hc.bounds 0)).1, (hP.farSide_at_point hC (hc.bounds 0)).2.1⟩⟩,
      fun x hx => hall x (Finset.mem_sdiff.1 hx).1 fun i => ?_, ?_, ?_, (hleg 0).2⟩
    · obtain ⟨i, hi⟩ := hc.covers r hr
      rwa [Fin.fin_one_eq_zero i] at hi
    · rw [Fin.fin_one_eq_zero i]
      exact (Finset.mem_sdiff.1 hx).2
    · omega
    · omega
  · exfalso
    by_cases htail : ∃ x ∈ cellDarts d, ∀ i, x ∉ P.farSide u (c i)
    · obtain ⟨x, hx, hxf⟩ := htail
      have hlt : ∑ i, (P.farSide u (c i)).card < (cellDarts d).card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij => hpiece.disjoint hij)]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (Finset.biUnion_subset.2 fun i _ => hsub i) |>.2 ⟨x, hx, fun hm => ?_⟩)
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hm
        exact hxf i hi
      omega
    · rcases n with - | n
      · refine hprod ?_
        rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
          mem_parallelGaps]
        have hu2 : cellDarts (P.origin u) ⊆ P.farSide u (c 0) ∪ P.farSide u (c 1) := fun x hx => by
          by_contra hn
          refine htail ⟨x, hK ▸ hx, fun i hi => hn (Finset.mem_union.2 ?_)⟩
          fin_cases i <;> simp_all
        exact hP.isParallelGap_band hC (hc.bounds 0) (hc.bounds 1)
          (fun h => absurd (hc.injective 0 1 h) (by decide))
          (fun _ => hP.sameCurve_or_of_complement hC (hc.bounds 0) (hc.bounds 1) hu2)
          (hP.not_sameCutCell_seg_zero_of_complement hC hu2) (sameCutCell_seg_dartGap u)
      · have hsum : ∑ i, (P.farSide u (c i)).card ≤ (cellDarts d).card := by
          rw [← Finset.card_biUnion (fun i _ j _ hij => hpiece.disjoint hij)]
          exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => hsub i)
        omega

omit hV in
/-- **The cube**: a child of weight twenty-four without bridge has a new lake as an end, or it has
four glued darts at most and they are one side of the prism, uncrossed, with no bridge at it. -/
theorem isBesidePrism_or_card_glued_le (hsep : C.HasSeparateCaps) {u : P.CutDart}
    (hu : C.cellSetoid d (P.origin u))
    {q : Point P.count} (hq : P.Bounds u q) (hall : ∀ r, P.Bounds u r → P.SameCurve q r)
    (hb : {x ∈ cellDarts d \ P.farSide u q | C.IsBridge x}.card = 0)
    (h12 : (cellDarts d \ P.farSide u q).card = 12)
    (hleg : (legDarts (P.curveDarts q) (cellDarts d \ P.farSide u q)).card = 4) :
    P.IsBesidePrism u ∨ (({e ∈ cellDarts (cutEquiv P u) | (C.cut P).kind e = .glued}.card ≤ 4) ∧
      ∃ v ∈ V, C.kind v = .glued ∧ (∀ a ∈ sideDarts v, a ∈ cellDarts d \ P.farSide u q) ∧
        ∀ a ∈ sideDarts v, a ∈ V → ¬ C.IsBridge a) := by
  have hK : cellDarts (P.origin u) = cellDarts d := (cellDarts_eq_of_cellSetoid hu).symm
  have hN := hP.isCurveSide_nearSide hC u q
  rw [hK] at hN
  set N := cellDarts d \ P.farSide u q with hNdef
  have hqd : q.1 ∈ cellDarts d := hK ▸ (hP.farSide_at_point hC hq).1
  have hX := hP.isNormalCrossing q
  rcases hd.isPrismSide_of_lake hB hX (hP.isCrossingPotential hC q) (hcr q hqd) hsep hN
      Finset.sdiff_subset hleg h12 with hp | ⟨v, hv, hk, hA, hcov⟩
  · exact Or.inl (hP.isBesidePrism_cap_off hC (hC.cut P) hB hq hall (hK.symm ▸ hp))
  have hnb : ∀ x ∈ N, x ∈ V → ¬ C.IsBridge x := fun x hx _ hxb =>
    absurd (Finset.card_eq_zero.1 hb) (Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨hx, hxb⟩))
  refine Or.inr ⟨?_, v, hv, hk, fun a ha => (hA a ha).1, fun a ha haV => hnb a (hA a ha).1 haV⟩
  obtain ⟨hin, hout⟩ := hd.kind_of_glued hX hv hk hnb hA hcov
  let c : Fin 1 → Point P.count := fun _ => q
  have hc : P.IsBoundingFamily u c :=
    ⟨fun _ => hq, fun i j _ => Subsingleton.elim i j, fun r hr => ⟨0, hall r hr⟩⟩
  have h₁ := hP.card_seg_filter hC hc fun x => C.kind x = .glued
  have h₂ := hP.card_bounds_filter hC hc fun x => C.kind x = .glued
  simp only [Fin.sum_univ_one, c] at h₁ h₂
  have hlegT : ({x ∈ legDarts (P.curveDarts q) (P.farSide u q) | C.kind x = .glued} :
      Finset (Fin C.size)) = ∅ := by
    refine Finset.filter_false_of_mem fun x hx hxk => ?_
    obtain ⟨hxT, hxX⟩ := Finset.mem_filter.1 hx
    have hfx : C.flip x ∈ N := Finset.mem_sdiff.2 ⟨flip_mem_cellDarts
      (hK ▸ (Finset.filter_subset _ _ hxT)), fun hf =>
        ((hP.isCurveSide_farSide hC u q).flip_mem_iff x hxT).1 hf hxX⟩
    exact hout _ hfx (hX.flip_mem x hxX) (by rwa [C.flip_flip])
  rw [hlegT, Finset.card_empty] at h₂
  rw [hK] at h₁
  have hsplit : ({x ∈ cellDarts d | C.kind x = .glued} : Finset _).card ≤
      ({x ∈ N | C.kind x = .glued} : Finset _).card +
        {x ∈ innerDarts (P.curveDarts q) (P.farSide u q) | C.kind x = .glued}.card := by
    refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hxd, hxk⟩ := Finset.mem_filter.1 hx
    by_cases hxT : x ∈ P.farSide u q
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxT, fun hxX =>
        Finset.notMem_empty x (hlegT ▸ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxT, hxX⟩, hxk⟩)⟩,
        hxk⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨hxd, hxT⟩, hxk⟩)
  have h4 : ({x ∈ N | C.kind x = .glued} : Finset _).card ≤ 4 :=
    (Finset.card_le_card fun x hx => hin x (Finset.mem_filter.1 hx).1
      (Finset.mem_filter.1 hx).2).trans (hd.card_sideDarts hv).le
  rw [card_cutCell_filter]
  simp only [cut_kind, cutKind, P.kind_arc] at h₁ h₂ ⊢
  simp only [reduceCtorEq, and_false, Finset.filter_false, Finset.card_empty, Nat.add_zero]
  have h₃ : ({q | P.Bounds u q ∧ C.kind q.1 = .glued} : Finset (Point P.count)).card = 0 := by
    rw [← h₂]
  omega

variable {s : Finset (Fin (C.cut P).size)}

omit hP hC hV hB hd hcr in
/-- The children of one cell in a set of chosen darts have cells of their own. -/
theorem injOn_cellDarts (hs : s ⊆ (C.cut P).pieceCells) :
    Set.InjOn (cellDarts (C := C.cut P))
      ↑(s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))) :=
  fun a ha b hb e => eq_of_mem_cellReps (hs (Finset.mem_filter.1 ha).1)
    (hs (Finset.mem_filter.1 hb).1) (PatternedComplex.mem_cellDarts.1
      (e ▸ PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ b) : b ∈ cellDarts a))

/-- A chosen child of a prism of weight twenty-four keeps a side of one curve. -/
private theorem exists_kept_side (hsep : C.HasSeparateCaps)
    (hprod : ∀ e ∈ s, e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hbeside : ∀ e ∈ s, ¬ P.IsBesidePrism ((cutEquiv P).symm e))
    (h24 : weight (cellDarts d) = 24) (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d)
    (e : Fin (C.cut P).size)
    (he : e ∈ s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))) :
    ∃ N : Finset (Fin C.size), N ⊆ cellDarts d ∧ N.Nonempty ∧
    (∀ x ∈ N, (C.cut P).cellSetoid e (cutEquiv P (.seg ⟨x, 0⟩))) ∧
    (bridgeDarts (cellDarts e)).card = {x ∈ N | C.IsBridge x}.card ∧
    N.card + 3 * (bridgeDarts (cellDarts e)).card = 12 ∧
    weight (cellDarts e) = 24 ∧
    ((bridgeDarts (cellDarts e)).card = 0 →
      {x ∈ cellDarts e | (C.cut P).kind x = .glued}.card ≤ 4 ∧
      ∃ v ∈ V, C.kind v = .glued ∧ (∀ a ∈ sideDarts v, a ∈ N) ∧
        ∀ a ∈ sideDarts v, a ∈ V → ¬ C.IsBridge a) := by
  obtain ⟨hes, hu⟩ := Finset.mem_filter.1 he
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  rw [Equiv.symm_apply_apply] at hu
  have hle : weight (cellDarts (cutEquiv P u)) ≤ 24 := by
    have h₁ := hP.sum_weight_sub_le hC hV hB hd hcr
    have h₂ := Finset.single_le_sum (f := fun c => weight c - 24) (fun _ _ => Nat.zero_le _)
      (cellDarts_mem_childCells hu)
    omega
  obtain ⟨q, hq, hall, hne', htail, hbr, h12, hleg⟩ :=
    hP.exists_side_of_weight_le hC hV hB hd hcr hu hne hle (hprod _ hes)
  refine ⟨_, Finset.sdiff_subset, hne', htail, hbr, h12,
    le_antisymm hle (hP.le_weight_child hC hV hB hd hcr hu hne), fun hb0 => ?_⟩
  exact (hP.isBesidePrism_or_card_glued_le hC hB hd hcr hsep hu hq hall (hbr ▸ hb0)
    (by omega) hleg).resolve_left fun hp => hbeside _ hes (by rwa [Equiv.symm_apply_apply])

/-- **A prism of weight twenty-four gains no multiplicity.** -/
theorem sum_pieceMultiplicity_le (hsep : C.HasSeparateCaps) (hs : s ⊆ (C.cut P).pieceCells)
    (hprod : ∀ e ∈ s, e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hbeside : ∀ e ∈ s, ¬ P.IsBesidePrism ((cutEquiv P).symm e))
    (h24 : weight (cellDarts d) = 24) (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d) :
    ∑ e ∈ s with C.cellSetoid d (P.origin ((cutEquiv P).symm e)), pieceMultiplicity e ≤
      pieceMultiplicity d := by
  set f := s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))
  have hex := fun e (he : e ∈ f) =>
    hP.exists_kept_side hC hV hB hd hcr hsep hprod hbeside h24 hne e he
  choose! N hsubN hneN hcellN hbrN h12N hwN hcubeN using hex
  have hdisj : Set.PairwiseDisjoint (↑f : Set (Fin (C.cut P).size)) N := fun a ha b hb hab =>
    Finset.disjoint_left.2 fun x hx hx' => hab (injOn_cellDarts hs ha hb
      (cellDarts_eq_of_cellSetoid (Setoid.trans' _ (hcellN a ha x hx)
        (Setoid.symm' _ (hcellN b hb x hx')))))
  have hcardN : ∑ e ∈ f, (N e).card ≤ (cellDarts d).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 hsubN)
  have hbN : ∑ e ∈ f, (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts d)).card := by
    rw [Finset.sum_congr rfl hbrN, ← Finset.card_biUnion (fun a ha b hb hab =>
      (hdisj ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hxN, hxb⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hsubN e he hxN, hxb⟩
  have htwo : f.card ≤ 2 := by
    have h := Finset.sum_congr rfl h12N
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h
    simp only [weight] at h24
    omega
  have hle2 : ∀ e ∈ f, (bridgeDarts (cellDarts e)).card < 4 ∧ pieceMultiplicity e ≤ 2 := by
    intro e he
    have hb4 : (bridgeDarts (cellDarts e)).card < 4 := by
      have := Finset.card_pos.2 (hneN e he)
      have := h12N e he
      omega
    refine ⟨hb4, ?_⟩
    simp only [pieceMultiplicity, hwN e he, lt_irrefl, if_false, if_neg (not_le.2 hb4)]
    split_ifs <;> omega
  have hone : ∀ e ∈ f, (bridgeDarts (cellDarts e)).card = 0 → pieceMultiplicity e ≤ 1 := by
    intro e he hb
    have := (hcubeN e he hb).1
    simp only [pieceMultiplicity, hwN e he, lt_irrefl, if_false, hb]
    split_ifs <;> omega
  have heven := fun e (_ : e ∈ f) => two_le_card_bridgeDarts (C' := C.cut P) (e := e)
  -- two glued sides at a bridge
  have hbridge : ∀ e ∈ f, (bridgeDarts (cellDarts e)).card ≠ 0 →
      8 ≤ ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card ∧
        ∃ x ∈ N e, x ∈ V ∧ C.IsBridge x := fun e he hb =>
    eight_le_of_bridge hB hd (hsubN e he) (hbrN e he ▸ hb)
  by_cases hb4 : 4 ≤ (bridgeDarts (cellDarts d)).card
  · have hd4 : pieceMultiplicity d = 4 := by simp [pieceMultiplicity, h24, hb4]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun e he => (hle2 e he).2).trans ?_
    rw [smul_eq_mul, hd4]
    omega
  have hdb : pieceMultiplicity d =
      if 8 ≤ ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card then 2 else 1 := by
    simp [pieceMultiplicity, h24, hb4]
  -- two children keep no bridge and two sides
  have hfree : 1 < f.card →
      8 ≤ ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card ∧
        ∀ e ∈ f, (bridgeDarts (cellDarts e)).card = 0 := by
    intro hf
    have hno : ∀ a ∈ f, (bridgeDarts (cellDarts a)).card = 0 := by
      intro a ha
      by_contra hba
      obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne hf a
      by_cases hbb : (bridgeDarts (cellDarts b)).card = 0
      · obtain ⟨-, x, hxN, hxV, hxb⟩ := hbridge a ha hba
        obtain ⟨-, v, hv, hvk, hvN, hvb⟩ := hcubeN b hb hbb
        have := hd.twentyfour_lt_weight_of_bridge hB (hsubN a ha hxN) hxV hxb hv hvk
          (hsubN b hb (hvN v (mem_sideDarts.2 (Or.inl rfl))))
          (fun hx => Finset.disjoint_left.1 (hdisj ha hb hab.symm) hxN (hvN x hx)) hvb
        omega
      · have := heven a ha hba
        have := heven b hb hbb
        have := (Finset.add_le_sum (f := fun e => (bridgeDarts (cellDarts e)).card)
          (fun _ _ => Nat.zero_le _) ha hb hab.symm).trans hbN
        omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hf
    obtain ⟨-, v, hv, hvk, hvN, -⟩ := hcubeN a ha (hno a ha)
    obtain ⟨-, w, hw, hwk, hwN, -⟩ := hcubeN b hb (hno b hb)
    exact ⟨hd.eight_le_card_glued hv hw (hsubN a ha (hvN v (mem_sideDarts.2 (Or.inl rfl))))
      (hsubN b hb (hwN w (mem_sideDarts.2 (Or.inl rfl)))) hvk hwk
      (Finset.disjoint_left.2 fun y hy hy' =>
        Finset.disjoint_left.1 (hdisj ha hb hab) (hvN y hy) (hwN y hy')), hno⟩
  rw [hdb]
  split_ifs with h8
  · rcases Nat.lt_or_ge 1 f.card with hf | hf
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun e he => hone e he ((hfree hf).2 e he)).trans ?_
      rwa [smul_eq_mul, Nat.mul_one]
    · refine (Finset.sum_le_card_nsmul _ _ 2 fun e he => (hle2 e he).2).trans ?_
      rw [smul_eq_mul]
      omega
  · have hf : f.card ≤ 1 := Nat.le_of_not_lt fun hf => h8 (hfree hf).1
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e he => hone e he ?_).trans ?_
    · by_contra hb
      exact h8 (hbridge e he hb).1
    · rwa [smul_eq_mul, Nat.mul_one]

omit hd hcr in
/-- **The children of the prism cells obey the rules on pieces**, outside the parallel cells and
without the prisms with a new lake as an end. -/
theorem hasPieceChildren (hsep : C.HasSeparateCaps) (hs : s ⊆ (C.cut P).pieceCells)
    (horigin : ∀ e ∈ s, ¬ C.IsCore (P.origin ((cutEquiv P).symm e)))
    (hprod : ∀ e ∈ s, e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hbeside : ∀ e ∈ s, ¬ P.IsBesidePrism ((cutEquiv P).symm e)) :
    HasPieceChildren (fun e => P.origin ((cutEquiv P).symm e)) s := by
  have hcase : ∀ d ∈ C.pieceCells, ∃ V, IsPrism d V ∧
      ((s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))) = ∅ ∨
        ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
          C.Crosses (P.curveDarts q) e) := by
    intro d hdp
    have hcore : ¬ C.IsCore d := by
      simp only [pieceCells, cellReps, Finset.mem_filter] at hdp
      exact hdp.2.1
    obtain ⟨V, hd⟩ := not_not.1 hcore
    refine ⟨V, hd, (em _).symm.imp_left fun hn => Finset.filter_false_of_mem fun e he hde => ?_⟩
    simp only [not_forall] at hn
    obtain ⟨q, hq, x, hx, hmiss⟩ := hn
    exact hbeside e he
      (hP.isBesidePrism_of_not_crosses hC hV hB hd hq ⟨x, hx, hmiss⟩ hde)
  have hmem : ∀ (d : Fin C.size),
      ∀ e ∈ s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e)),
        cellDarts e ∈ P.childCells d := fun d e he => by
    have := cellDarts_mem_childCells (Finset.mem_filter.1 he).2
    rwa [Equiv.apply_symm_apply] at this
  have huncut : ∀ (d : Fin C.size), (∀ q : Point P.count, q.1 ∉ cellDarts d) →
      (s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))).card ≤ 1 ∧
      ∀ e ∈ s.filter fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e)),
        weight (cellDarts e) ≤ weight (cellDarts d) ∧
        (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts d)).card ∧
        {x ∈ cellDarts e | (C.cut P).kind x = .glued}.card ≤
          {x ∈ cellDarts d | C.kind x = .glued}.card := by
    intro d h0
    refine ⟨Finset.card_le_one.2 fun a ha b hb => injOn_cellDarts hs ha hb
      (cellDarts_eq_of_cellSetoid ?_), fun e he => ?_⟩
    · have := hP.sameCutCell_of_forall_count_eq hC h0 (Finset.mem_filter.1 ha).2
        (Finset.mem_filter.1 hb).2
      simpa only [SameCutCell, Equiv.apply_symm_apply] using this
    · obtain ⟨-, hde⟩ := Finset.mem_filter.1 he
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
      rw [Equiv.symm_apply_apply] at hde
      have hcard := card_filter_le_of_forall_count_eq hde h0 (fun _ => True) (fun _ => True)
        fun _ _ => trivial
      have hbr := card_filter_le_of_forall_count_eq hde h0 (C.cut P).IsBridge C.IsBridge
        fun x hx => by simpa [IsBridge, cutFlip, cutKind] using hx
      have hg := card_filter_le_of_forall_count_eq hde h0
        (fun x => (C.cut P).kind x = .glued) (fun x => C.kind x = .glued)
        fun x hx => by simpa [cutKind] using hx
      simp only [Finset.filter_true] at hcard
      refine ⟨?_, hbr, hg⟩
      simp only [weight, bridgeDarts] at *
      omega
  refine ⟨horigin, fun d hdp => ?_, fun d hdp => ?_, fun d hdp h24 => ?_, fun d hdp hlt => ?_⟩ <;>
    obtain ⟨V, hd, h0 | hcr⟩ := hcase d hdp
  · rw [h0, Finset.sum_empty]
    exact Nat.zero_le _
  · refine le_trans ?_ (hP.sum_weight_sub_le hC hV hB hd hcr)
    rw [← Finset.sum_image (f := fun c => weight c - 24) (injOn_cellDarts hs)]
    refine Finset.sum_le_sum_of_subset fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    exact hmem d e he
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · by_cases hne : ∃ q : Point P.count, q.1 ∈ cellDarts d
    · refine (Finset.card_le_card_of_injOn (cellDarts (C := C.cut P)) (fun e he => ?_)
        (injOn_cellDarts hs)).trans (hP.card_unparallel_children_le hC hV hB hd hcr hne)
      exact Finset.mem_filter.2 ⟨hmem d e he, e,
        PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ e), hprod e (Finset.mem_filter.1 he).1⟩
    · refine ((huncut d (not_exists.1 hne)).1).trans ?_
      have := (card_le_weight (cellDarts d)).1
      have := Finset.card_pos.2 ⟨d, PatternedComplex.mem_cellDarts.2 (Setoid.refl' C.cellSetoid d)⟩
      omega
  · rw [h0, Finset.sum_empty]
    exact Nat.zero_le _
  · by_cases hne : ∃ q : Point P.count, q.1 ∈ cellDarts d
    · exact hP.sum_pieceMultiplicity_le hC hV hB hd hcr hsep hs hprod hbeside h24 hne
    · obtain ⟨h1, hle⟩ := huncut d (not_exists.1 hne)
      refine (Finset.sum_le_card_nsmul _ _ (pieceMultiplicity d) fun e he => ?_).trans ?_
      · obtain ⟨hw, hb, hg⟩ := hle e he
        exact pieceMultiplicity_mono h24 hw hb hg
      · rw [smul_eq_mul]
        exact (Nat.mul_le_mul_right _ h1).trans_eq (Nat.one_mul _)
  · rw [h0]
    exact ⟨Nat.zero_le _, fun e he hde =>
      absurd (Finset.mem_filter.2 ⟨he, hde⟩) (h0 ▸ Finset.notMem_empty e)⟩
  · have hne : ∀ q : Point P.count, q.1 ∉ cellDarts d := fun q hq => by
      have h₁ := hP.sum_weight_le hC hd hcr
      have h₂ := Nat.mul_le_mul_left 24 (hP.card_curves_succ_le hC (d := d))
      have h₃ := Finset.card_nsmul_le_sum (P.childCells d) (fun c => weight c) 24 fun c hc => by
        obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
        exact hP.le_weight_child hC hV hB hd hcr hu ⟨q, hq⟩
      rw [smul_eq_mul] at h₃
      omega
    obtain ⟨h1, hle⟩ := huncut d hne
    exact ⟨h1, fun e he hde => (hle e (Finset.mem_filter.2 ⟨he, hde⟩)).1.trans_lt hlt⟩

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
