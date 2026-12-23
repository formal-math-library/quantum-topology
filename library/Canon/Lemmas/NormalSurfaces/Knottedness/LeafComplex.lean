/-
The complex of the cells of a group inside the parallelity bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupPart
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafChain

/-!
# The complex of a group inside the bundle

The cells of a group inside the bundle, with the chain unglued, make a complex without plates. Its
product part consists of the verticals at the gaps of the group, and these make a group part on
codes, so that its numbers are read from the census and the ports.

## Main results

* `IsGroupChain.exists_plateData`, `IsGroupChain.isMapsOf`: the complex and its codes.
* `IsGroupChain.isGroupPart`, `IsGroupChain.isProductSet`: its product part.
* `IsGroupChain.isBaseConnected`: the base is connected when ports of all components are joined.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset CompressedPattern StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern}
  {s : Finset (Place P.count)} {out : List (Fin (C.cut P).size)}

/-- The heads of steps along a list are joined to all of its members. -/
private theorem eqvGen_of_zip_tail {α β : Type*} {R : β → β → Prop} {f : α → β} :
    ∀ (l : List α), (∀ p ∈ l.zip l.tail, Relation.EqvGen R (f p.1) (f p.2)) →
      ∀ a ∈ l.head?, ∀ b ∈ l, Relation.EqvGen R (f a) (f b) := by
  intro l
  induction l with
  | nil => simp
  | cons c t ih =>
    intro hl a ha b hb
    obtain rfl := Option.mem_some_iff.1 ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .refl _
    · cases t with
      | nil => simp at hb
      | cons c' t =>
        exact .trans _ _ _ (hl (c, c') (by simp))
          (ih (fun p hp => hl p (by
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
            exact .inr hp)) c' rfl b hb)

namespace IsGroupChain

/-- The unglued cells of a group are closed, so they are plate data without plates. -/
theorem exists_plateData (hc : P.IsGroupChain m s out) (h : P.IsCompressedBy m)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts out)) :
    ∃ D : ((C.cut P).unglue hQ).PlateData,
      D.IsPlateOf ((C.cut P).productDarts (P.bundleVerticals s)) [] := by
  classical
  suffices key : ∀ d : Fin (C.cut P).size, d ∈ (C.cut P).productDarts (P.bundleVerticals s) →
      (C.cut P).rot d ∈ (C.cut P).productDarts (P.bundleVerticals s) ∧
      (C.cut P).flip d ∈ (C.cut P).productDarts (P.bundleVerticals s) ∧
      ((C.cut P).unglue hQ).glue d ∈ (C.cut P).productDarts (P.bundleVerticals s) from
    PatternedComplex.exists_plateData_nil (C := (C.cut P).unglue hQ) (fun d hd => (key d hd).1)
      (fun d hd => (key d hd).2.1) fun d hd => (key d hd).2.2
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · rw [PatternedComplex.mem_productDarts_iff] at hd ⊢
    rw [(C.cut P).rot_rot_rot]
    tauto
  · rw [hc.closed.mem_productDarts_iff] at hd ⊢
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [Equiv.symm_apply_apply] at hd
    rw [cut_flip, Equiv.symm_apply_apply]
    rcases u with x | p | p
    exacts [(hc.closed.mem_flipGap_iff x).1 hd, hd, hd]
  · rw [glue_unglue]
    split_ifs with hW
    · exact hd
    · exact (h.glue_mem hedge hc hd).resolve_left hW

variable {hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts out)}
  {D : ((C.cut P).unglue hQ).PlateData}

/-- The code of a kept dart. -/
theorem plateCode_old (d : D.kept) :
    D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber (.old d))) =
      (some (P.cutCode d.1), 0, 0) :=
  congrArg (D.plateCode P.cutCode) (D.dartNumber.symm_apply_apply _)

variable (hD : D.IsPlateOf ((C.cut P).productDarts (P.bundleVerticals s)) [])
include hD

/-- Every dart is a kept one. -/
theorem exists_dartNumber_old (u : Fin (((C.cut P).unglue hQ).plated D).size) :
    ∃ d : D.kept, u = D.dartNumber (.old d) := by
  obtain ⟨d, hd⟩ := hD.exists_old (D.dartNumber.symm u)
  exact ⟨d, by rw [← hd, Equiv.apply_symm_apply]⟩

/-- The kept darts are those of the cells. -/
theorem mem_kept_iff (d : Fin (C.cut P).size) :
    d ∈ D.kept ↔ d ∈ (C.cut P).productDarts (P.bundleVerticals s) := by
  rw [hD.kept_eq]
  rfl

omit hD in
/-- The flip on kept darts. -/
theorem flip_old (d : D.kept) : ∃ e : D.kept,
    (((C.cut P).unglue hQ).plated D).flip (D.dartNumber (.old d)) = D.dartNumber (.old e) ∧
      e.1 = (C.cut P).flip d.1 :=
  ⟨_, PlateData.plated_flip_apply _, rfl⟩

omit hD in
/-- The rims on kept darts. -/
theorem next_old (d : D.kept) : ∃ e : D.kept,
    (((C.cut P).unglue hQ).plated D).next (D.dartNumber (.old d)) = D.dartNumber (.old e) ∧
      e.1 = (C.cut P).next d.1 := by
  rw [PatternedComplex.next_apply, PlateData.plated_flip_apply, PlateData.plated_rot_apply]
  exact ⟨_, rfl, congrArg (C.cut P).next ((C.cut P).flip_flip (d.1 : Fin (C.cut P).size))⟩

/-- The gluing on kept darts. -/
theorem glue_old (d : D.kept) : ∃ e : D.kept,
    (((C.cut P).unglue hQ).plated D).glue (D.dartNumber (.old d)) = D.dartNumber (.old e) ∧
      e.1 = ((C.cut P).unglue hQ).glue d.1 := by
  obtain ⟨d, hd⟩ := d
  rw [PlateData.plated_glue_apply, D.plateGlue_old hd
    fun ⟨x, _⟩ => absurd x.1.2 (by simp [hD.sides_eq_zero])]
  exact ⟨_, rfl, rfl⟩

/-- The vertical at a gap of the group is a kept dart. -/
private theorem exists_old_seg {x : Place P.count} (hx : x ∈ s) :
    ∃ d : D.kept, d.1 = cutEquiv P (.seg x) :=
  ⟨⟨cutEquiv P (.seg x), (mem_kept_iff hD _).2 (PatternedComplex.mem_productDarts_iff.2
    (.inl (mem_bundleVerticals.2 ⟨x, hx, rfl⟩)))⟩, rfl⟩

variable (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
  {V : Finset (Fin (((C.cut P).unglue hQ).plated D).size)}
  (hV : ∀ d : D.kept, D.dartNumber (.old d) ∈ V ↔ d.1 ∈ P.bundleVerticals s)
include h

/-- The maps on codes are those of the complex. -/
theorem isMapsOf {r : List CutCode} (hmap : out.map P.cutCode = r) :
    (m.nodeMaps [] r).IsMapsOf (((C.cut P).unglue hQ).plated D)
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) := by
  have hU : (m.cutMaps.unglued (m.inChain r) (m.table.length + 1)).IsMapsOf
      ((C.cut P).unglue hQ) P.cutCode :=
    h.isMapsOf_cutMaps.unglued hQ (fun d => by rw [← hmap]; exact h.inChain_cutCode _ d)
      fun d => by rw [h.table_eq, length_table]; exact P.exists_edgeList d
  rw [CompressedPattern.nodeMaps, show m.innerRows [] = [] from rfl]
  refine hU.plated ?_
  rw [List.ofFn_congr hD.sides_eq_zero]
  rfl

/-- The edges are short. -/
theorem exists_edgeList (u : Fin (((C.cut P).unglue hQ).plated D).size) :
    ∃ L : List (Fin (((C.cut P).unglue hQ).plated D).size), L.length ≤ m.edgeBound [] ∧
      u ∈ L ∧
      (∀ x ∈ L, (((C.cut P).unglue hQ).plated D).flip x ∈ L) ∧
      ∀ x ∈ L, (((C.cut P).unglue hQ).plated D).glue x ∈ L := by
  have hb : ∀ d : Fin (C.cut P).size, ∃ L : List (Fin (C.cut P).size),
      L.length ≤ m.table.length + 1 ∧ d ∈ L ∧ (∀ x ∈ L, (C.cut P).flip x ∈ L) ∧
      ∀ x ∈ L, ((C.cut P).unglue hQ).glue x ∈ L := fun d => by
    obtain ⟨L, hl, hd, hf, hg⟩ := P.exists_edgeList d
    refine ⟨L, by rw [h.table_eq, length_table]; exact hl, hd, hf, fun x hx => ?_⟩
    rw [glue_unglue]
    split_ifs
    exacts [hx, hg x hx]
  obtain ⟨L, hl, hu⟩ := D.exists_edgeList hb u
  refine ⟨L, hl.trans ?_, hu⟩
  obtain ⟨d, -⟩ := exists_dartNumber_old hD u
  have hd : 0 < C.size :=
    Fin.pos (Pattern.origin (P := P) ((cutEquiv P).symm (d.1 : Fin (C.cut P).size)))
  rw [hD.sides_eq_zero, CompressedPattern.edgeBound, h.table_eq, length_table, List.length_nil]
  omega

include hedge hV

/-- **The group part.** -/
theorem isGroupPart (hc : P.IsGroupChain m s out) {r : List CutCode}
    (hmap : out.map P.cutCode = r) {group : List ℕ}
    (hgroup : ∀ j, j ∈ group ↔ ∃ x ∈ s, m.portGaps[j]? = some (gapPair x))
    (hcov : ∀ x ∈ s, ∃ y ∈ s, gapPair y ∈ m.portGaps ∧ P.bundleSetoid x y) :
    IsGroupPart P m (((C.cut P).unglue hQ).plated D) (m.nodeMaps [] r)
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) [] (Equiv.refl _) group s V := by
  classical
  have hM := isMapsOf hD h hmap
  have hseg : ∀ x ∈ s, ∃ d : D.kept, d.1 = cutEquiv P (.seg x) :=
    fun x hx => exists_old_seg hD hx
  have hcode : ∀ (x : Place P.count) (d : D.kept), d.1 = cutEquiv P (.seg x) →
      D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber (.old d))) =
        bundleCode (gapPair x) := fun x d e => by
    rw [plateCode_old, e, cutCode_cutEquiv]
    rfl
  have hgluegap : ∀ (x : Place P.count) (d : D.kept), d.1 = cutEquiv P (.seg x) →
      (m.nodeMaps [] r).glue (bundleCode (gapPair x)) =
        (some (P.cutCode (((C.cut P).unglue hQ).glue (cutEquiv P (.seg x)))), 0, 0) :=
    fun x d e => by
    obtain ⟨e', he', he''⟩ := glue_old hD d
    rw [← hcode x d e, hM.glue, he', plateCode_old, he'', e]
  refine ⟨hM, rfl, rfl, fun i => i.elim0, hc.closed, hcov, hgroup, fun u => ?_,
    fun x hx => ?_, fun i hi => absurd hi (by simp [sidesInto]), fun x hx hne => ?_,
    fun x hx hfix => .inl ?_, fun i hi => absurd hi (by simp [sidesInto]), fun i => i.elim0,
    fun d _ => exists_edgeList hD h d, fun x hx hfree => ?_⟩
  · obtain ⟨d, rfl⟩ := exists_dartNumber_old hD u
    refine (hV d).trans (Iff.trans
      (mem_bundleVerticals (d := (d.1 : Fin (C.cut P).size))) ?_)
    constructor
    · rintro ⟨x, hx, e⟩
      exact .inl ⟨x, hx, hcode x d e.symm⟩
    · rintro (⟨x, hx, e⟩ | ⟨i, hi, -⟩)
      · refine ⟨x, hx, P.cutCode_injective ?_⟩
        rw [plateCode_old, CompressedPattern.bundleCode, Prod.mk.injEq, Option.some.injEq] at e
        rw [cutCode_cutEquiv]
        exact e.1.symm
      · simp [sidesInto] at hi
  · obtain ⟨d, hd⟩ := hseg x hx
    exact ⟨_, hcode x d hd⟩
  · obtain ⟨d, hd⟩ := hseg x hx
    have hp : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x) := by
      by_contra hp
      exact hne (if_neg hp)
    have hW : cutEquiv P (.seg x) ∉ (C.cut P).chainDarts out := fun e =>
      ((h.mem_portGaps_iff hedge x).1 ((h.seg_mem_chainDarts_iff hedge hc hx).1 e)).2.2 hp.2.2
    rw [hgluegap x d hd, glue_unglue, if_neg hW, cut_glue, cutGlue, if_pos hp.2.1,
      cutCode_cutEquiv, glueIn, if_pos hp]
    rfl
  · obtain ⟨d, hd⟩ := hseg x hx
    rw [hgluegap x d hd, glue_unglue]
    have hseg' : ((some (P.cutCode (cutEquiv P (.seg x))), 0, 0) : PlateCode CutCode) =
        bundleCode (gapPair x) := by
      rw [cutCode_cutEquiv]
      rfl
    split_ifs with hW
    · exact hseg'
    · rw [← hseg', cut_glue, cutGlue]
      split_ifs with hk
      · by_cases hp : P.IsParallelGap (P.glueGap x)
        · rw [glueIn, if_pos ⟨hc.closed.parallel x hx, hk, hp⟩] at hfix
          have e : (CutDart.seg (P.glueGap x) : P.CutDart) = .seg x := congrArg CutDart.seg hfix
          exact congrArg (fun u => ((some (P.cutCode (cutEquiv P u)), 0, 0) : PlateCode CutCode)) e
        · exact absurd ((h.seg_mem_chainDarts_iff hedge hc hx).2
            ((h.mem_portGaps_iff hedge x).2 ⟨hc.closed.parallel x hx, hk, hp⟩)) hW
      · rfl
  · obtain ⟨d, hd⟩ := hseg x hx
    obtain ⟨hm₁, hm₂⟩ := h.mark_unglue_seg hedge hc hQ hx hfree
    have hW : cutEquiv P (.seg x) ∉ (C.cut P).chainDarts out := fun e =>
      hfree x hx (Setoid.refl' _ x) ((h.seg_mem_chainDarts_iff hedge hc hx).1 e)
    rw [← hcode x d hd]
    refine ⟨?_, ?_, ?_⟩
    · rw [hM.kind, show ((0 : Fin 3), gapPair x) = P.code (.seg x) from rfl,
        ← P.cutCode_cutEquiv,
        h.kindCode_cutCode]
      refine congrArg RegionKind.code ?_
      show D.plateKind (D.dartNumber.symm (D.dartNumber (.old d))) = _
      rw [Equiv.symm_apply_apply]
      exact (congrArg ((C.cut P).unglue hQ).kind hd).trans (kind_unglue_of_not_mem hQ hW)
    · rw [hM.mark, show ((0 : Fin 3), gapPair x) = P.code (.seg x) from rfl,
        ← P.cutCode_cutEquiv,
        h.markCode_cutCode, ← hm₁]
      show D.plateMark (D.dartNumber.symm (D.dartNumber (.old d))) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg ((C.cut P).unglue hQ).mark hd
    · obtain ⟨e, he, he'⟩ := next_old d
      rw [hM.next, hM.mark, show ((0 : Fin 3), gapPair x) = P.code (.seg x) from rfl,
        ← P.cutCode_cutEquiv, h.next_cutCode, h.markCode_cutCode, ← hm₂, he]
      show D.plateMark (D.dartNumber.symm (D.dartNumber (.old e))) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg ((C.cut P).unglue hQ).mark (he'.trans (congrArg (C.cut P).next hd))

omit h in
/-- **The product part.** -/
theorem isProductSet (hc : P.IsGroupChain m s out)
    (hglue : ∀ u ∈ V, (((C.cut P).unglue hQ).plated D).glue u ∈ V) :
    (((C.cut P).unglue hQ).plated D).IsProductSet V := by
  classical
  have hB := hc.closed.isProductSet hedge
  have hinj : ∀ a b : D.kept, D.dartNumber (.old a) = D.dartNumber (.old b) ↔ a.1 = b.1 :=
    fun a b => ⟨fun e => congrArg Subtype.val (PlateData.PlateDart.old.inj
      (D.dartNumber.injective e)), fun e => congrArg (fun v => D.dartNumber (.old v))
        (Subtype.ext e)⟩
  have hold : ∀ u, u ∈ V → ∃ d : D.kept, u = D.dartNumber (.old d) ∧
      d.1 ∈ P.bundleVerticals s := fun u hu => by
    obtain ⟨d, rfl⟩ := exists_dartNumber_old hD u
    exact ⟨d, rfl, (hV d).1 hu⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu _ => hglue u hu⟩ <;>
    obtain ⟨d, rfl, hd⟩ := hold u hu <;> obtain ⟨e, he, he'⟩ := next_old d
  · obtain ⟨f, hf, hf'⟩ := flip_old d
    rw [hf, hV, hf']
    exact hB.flip_mem _ hd
  · obtain ⟨e₂, he₂, he₂'⟩ := next_old e
    obtain ⟨e₃, he₃, he₃'⟩ := next_old e₂
    obtain ⟨e₄, he₄, he₄'⟩ := next_old e₃
    rw [he, he₂, he₃, he₄, hinj, he₄', he₃', he₂', he']
    exact hB.rim _ hd
  · obtain ⟨e₂, he₂, he₂'⟩ := next_old e
    rw [he, he₂, hV, he₂', he']
    exact hB.next_next_mem _ hd
  · obtain ⟨e₂, he₂, he₂'⟩ := next_old e
    rw [he, he₂, ne_eq, hinj, he₂', he']
    exact hB.next_next_ne _ hd
  · rw [he, hV, he']
    exact hB.next_not_mem _ hd
  · obtain ⟨f, hf, hf'⟩ := flip_old e
    rw [he, hf]
    show D.plateKind (D.dartNumber.symm (D.dartNumber (.old f))) = _
    rw [Equiv.symm_apply_apply]
    show ((C.cut P).unglue hQ).kind f.1 = _
    rw [hf', he', kind_unglue_of_not_mem hQ fun hW => ?_]
    · exact hB.kind_end _ hd
    · exact absurd ((hQ.kind _ hW).symm.trans (hB.kind_end _ hd)) (by decide)

/-- Gaps of one class of the bundle in the group have verticals joined in the base. -/
private theorem eqvGen_base_of_bundleSetoid (hc : P.IsGroupChain m s out) {x y : Place P.count}
    (hxy : P.bundleSetoid x y) : ∀ d e : D.kept, x ∈ s → d.1 = cutEquiv P (.seg x) →
      e.1 = cutEquiv P (.seg y) → Relation.EqvGen ((((C.cut P).unglue hQ).plated D).BaseStep V)
        (D.dartNumber (.old d)) (D.dartNumber (.old e)) := by
  have hsame : ∀ (d e : D.kept), d.1 = e.1 → D.dartNumber (.old d) = D.dartNumber (.old e) :=
    fun d e he => congrArg (fun v => D.dartNumber (.old v)) (Subtype.ext he)
  induction hxy with
  | rel x y hxy =>
    intro d e hx hd he
    have hy := (hc.closed.mem_iff_of_bundleSetoid (.rel _ _ hxy)).1 hx
    refine .rel _ _ ⟨(hV d).2 (hd ▸ mem_bundleVerticals.2 ⟨x, hx, rfl⟩),
      (hV e).2 (he ▸ mem_bundleVerticals.2 ⟨y, hy, rfl⟩), ?_⟩
    obtain ⟨hpx, hpy, rfl | rfl | ⟨hk, rfl⟩⟩ := hxy
    · obtain ⟨f, hf, hf'⟩ := flip_old d
      refine .inl ?_
      rw [hf]
      exact hsame e f ((he.trans (cut_flip_seg x).symm).trans
        ((congrArg (C.cut P).flip hd).symm.trans hf'.symm))
    · obtain ⟨f, hf, hf'⟩ := next_old d
      obtain ⟨g, hg, hg'⟩ := next_old f
      refine .inr (.inl ?_)
      rw [hf, hg]
      exact hsame e g ((he.trans (hc.closed.next_next_seg hx).symm).trans
        ((congrArg (fun u => (C.cut P).next ((C.cut P).next u)) hd).symm.trans
          ((congrArg (C.cut P).next hf').symm.trans hg'.symm)))
    · obtain ⟨f, hf, hf'⟩ := glue_old hD d
      refine .inr (.inr ?_)
      rw [hf]
      refine hsame e f (he.trans (Eq.trans ?_
        ((congrArg ((C.cut P).unglue hQ).glue hd).symm.trans hf'.symm)))
      show _ = ((C.cut P).unglue hQ).glue (cutEquiv P (.seg x))
      rw [glue_unglue, if_neg fun hW => ((h.mem_portGaps_iff hedge x).1
        ((h.seg_mem_chainDarts_iff hedge hc hx).1 hW)).2.2 hpy, cut_glue, cutGlue,
        if_pos hk]
      rfl
  | refl x =>
    intro d e _ hd he
    rw [hsame d e (hd.trans he.symm)]
    exact .refl _
  | symm x y hxy ih =>
    exact fun d e hy hd he => .symm _ _
      (ih e d ((hc.closed.mem_iff_of_bundleSetoid hxy).2 hy) he hd)
  | trans x y z hxy _ ih ih' =>
    intro d e hx hd he
    have hy := (hc.closed.mem_iff_of_bundleSetoid hxy).1 hx
    obtain ⟨f, hf⟩ := exists_old_seg hD hy
    exact .trans _ _ _ (ih d f hx hd hf) (ih' f e hy hf he)

/-- **The base is connected** when each component has a port in the chain: consecutive regions of
the chain meet at an edge. -/
theorem isBaseConnected (hc : P.IsGroupChain m s out)
    (hP : (((C.cut P).unglue hQ).plated D).IsProductSet V)
    (hglue : ∀ u ∈ V, (((C.cut P).unglue hQ).plated D).glue u ∈ V)
    {out' : List (Fin (((C.cut P).unglue hQ).plated D).size)} {closed : Bool}
    (hchain : (((C.cut P).unglue hQ).plated D).IsOuterChain out' closed)
    (hfor : List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) out out')
    (hout : ∀ o ∈ out, ∃ x ∈ s, (C.cut P).next o = cutEquiv P (.seg x))
    (hseed : ∀ x ∈ s, ∃ o ∈ out, ∃ y, (C.cut P).next o = cutEquiv P (.seg y) ∧
      P.bundleSetoid x y) :
    (((C.cut P).unglue hQ).plated D).IsBaseConnected V := by
  classical
  let R := (((C.cut P).unglue hQ).plated D).BaseStep V
  have hV' : ∀ (d : D.kept) (x : Place P.count), x ∈ s → d.1 = cutEquiv P (.seg x) →
      D.dartNumber (.old d) ∈ V := fun d x hx e =>
    (hV d).2 (e ▸ mem_bundleVerticals.2 ⟨x, hx, rfl⟩)
  have hlist : ∀ o ∈ out, ∃ (x : Place P.count) (d : D.kept)
      (u : Fin (((C.cut P).unglue hQ).plated D).size),
      x ∈ s ∧
      u ∈ out' ∧ (C.cut P).next o = cutEquiv P (.seg x) ∧ d.1 = cutEquiv P (.seg x) ∧
      (((C.cut P).unglue hQ).plated D).next u = D.dartNumber (.old d) := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
    have hi' : i < out'.length := hfor.length_eq ▸ hi
    obtain ⟨ho', hu⟩ := List.forall₂_iff_get.1 hfor |>.2 i hi hi'
    obtain ⟨x, hx, hn⟩ := hout _ ho
    obtain ⟨f, hf, hf'⟩ := next_old (⟨out.get ⟨i, hi⟩, ho'⟩ : D.kept)
    exact ⟨x, f, _, hx, List.get_mem _ _, hn, hf'.trans hn,
      (congrArg (((C.cut P).unglue hQ).plated D).next hu).trans hf⟩
  have hzip := eqvGen_of_zip_tail (R := R) (f := (((C.cut P).unglue hQ).plated D).next)
  have hVnext : ∀ u ∈ out', (((C.cut P).unglue hQ).plated D).next u ∈ V := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have hi' : i < out.length := hfor.length_eq.symm ▸ hi
    obtain ⟨ho', hu'⟩ := List.forall₂_iff_get.1 hfor |>.2 i hi' hi
    obtain ⟨x, hx, hn⟩ := hout _ (List.get_mem out ⟨i, hi'⟩)
    obtain ⟨f, hf, hf'⟩ := next_old (⟨out.get ⟨i, hi'⟩, ho'⟩ : D.kept)
    rw [show (((C.cut P).unglue hQ).plated D).next out'[i] = D.dartNumber (.old f) from
      (congrArg (((C.cut P).unglue hQ).plated D).next hu').trans hf]
    exact hV' f x hx (hf'.trans hn)
  have hstep : ∀ p ∈ out'.zip out'.tail,
      Relation.EqvGen R ((((C.cut P).unglue hQ).plated D).next p.1)
        ((((C.cut P).unglue hQ).plated D).next p.2) := by
    intro p hp
    have hb : ∀ d e, circleSetoid (((C.cut P).unglue hQ).plated D).flip
        (((C.cut P).unglue hQ).plated D).glue d e →
          (d ∈ V ↔ e ∈ V) ∧ (d ∈ V → Relation.EqvGen R d e) := fun d e hde => by
      induction hde with
      | rel d e hde =>
        have hin : d ∈ V → e ∈ V := fun hd => by
          rcases hde with rfl | rfl
          exacts [hP.flip_mem d hd, hglue d hd]
        refine ⟨⟨hin, fun he => ?_⟩, fun hd => .rel _ _ ⟨hd, hin hd, hde.imp id .inr⟩⟩
        rcases hde with rfl | rfl
        · simpa [flip_flip] using hP.flip_mem _ he
        · simpa [glue_glue] using hglue _ he
      | refl d => exact ⟨Iff.rfl, fun _ => .refl _⟩
      | symm d e _ ih => exact ⟨ih.1.symm, fun he => .symm _ _ (ih.2 (ih.1.2 he))⟩
      | trans d e f _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hd => .trans _ _ _ (ih.2 hd) (ih'.2 (ih.1.1 hd))⟩
    have hv := hVnext _ (List.of_mem_zip hp).1
    refine .trans _ _ _ (.rel _ _ ⟨hv, hP.next_next_mem _ hv, .inr (.inl rfl)⟩) ?_
    rw [← (hchain.follows p hp).2]
    exact (hb _ _ (PatternedComplex.circleSetoid_boundaryMate _)).2 (hP.next_next_mem _ hv)
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out'.head? := by
    cases e : out'.head? with
    | none => exact absurd (List.head?_eq_none_iff.1 e) hchain.ne_nil
    | some a => exact ⟨a, rfl⟩
  have hroot : ∀ v ∈ V, Relation.EqvGen R v ((((C.cut P).unglue hQ).plated D).next a) := by
    intro v hv
    obtain ⟨d, rfl⟩ := exists_dartNumber_old hD v
    obtain ⟨x, hx, hd⟩ := mem_bundleVerticals.1 ((hV d).1 hv)
    obtain ⟨o, ho, y, hn, hxy⟩ := hseed x hx
    obtain ⟨y', f, u, -, hu, hn', hf, hnu⟩ := hlist o ho
    obtain rfl : y = y' := by simpa using hn.symm.trans hn'
    refine .trans _ _ _ (eqvGen_base_of_bundleSetoid hD h hedge hV hc hxy d f hx hd.symm hf) ?_
    rw [← hnu]
    exact .symm _ _ (hzip out' hstep a ha u hu)
  exact fun u hu v hv => .trans _ _ _ (hroot u hu) (.symm _ _ (hroot v hv))

end IsGroupChain

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
