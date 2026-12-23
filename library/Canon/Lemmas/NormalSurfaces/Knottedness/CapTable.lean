/-
The test of caps on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapTest

/-!
# Caps on tables

The labels of orbits of darts and flags that the test of caps reads are those of the complex. So
whether a list of darts is the outer chain of a cap is a function of the table.

## Main results

* `PatternedComplex.isOuterChain_table`, `PatternedComplex.isCap_table`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity

namespace PatternedComplex

variable (C : PatternedComplex)

/-- The dart before a dart along its rim, read off the table. -/
@[simp]
theorem prevAt_table (d : Fin C.size) : C.table.prevAt d = C.next.symm d := by
  have h : C.next.symm d = C.flip (C.rot (C.rot d)) := by
    rw [Equiv.symm_apply_eq, next_apply, C.flip_flip, C.rot_rot_rot]
  rw [DartTable.prevAt, rotAt_table, rotAt_table, flipAt_table, h]

/-- The four sides, read off the table. -/
theorem quadAt_table (o : Fin C.size) : C.table.quadAt o =
    [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))].map Fin.val := by
  simp [DartTable.quadAt, -next_apply]

/-- Outer chains, read off the table. -/
theorem isOuterChain_table (out : List (Fin C.size)) (closed : Bool) :
    C.table.isOuterChain (out.map Fin.val) closed = true ↔ C.IsOuterChain out closed := by
  rcases eq_or_ne out [] with rfl | hne
  · exact iff_of_false (by simp [DartTable.isOuterChain]) fun h => h.ne_nil rfl
  obtain ⟨a, ha⟩ : ∃ a, out.head? = some a := ⟨_, (List.head?_eq_some_head hne)⟩
  obtain ⟨z, hz⟩ : ∃ z, out.getLast? = some z := ⟨_, (List.getLast?_eq_some_getLast hne)⟩
  have hnd : ((out.map Fin.val).flatMap C.table.quadAt).dedup.length =
      ((out.map Fin.val).flatMap C.table.quadAt).length ↔
      (out.flatMap fun o => [o, C.next o, C.next (C.next o),
        C.next (C.next (C.next o))]).Nodup := by
    rw [length_dedup_eq_iff, List.flatMap_map, ← List.nodup_map_iff Fin.val_injective,
      List.map_flatMap]
    simp only [quadAt_table]
  simp only [DartTable.isOuterChain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hnd,
    List.all_eq_true, List.forall_mem_map, ← List.map_tail, List.zip_map, Prod.forall,
    List.head?_map, List.getLast?_map, ha, hz, Option.map_some, Option.getD_some, Prod.map_apply,
    nextAt_table, markAt_table, mateAt_table, kindAt_table_eq_one, Fin.val_inj,
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨-, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    refine ⟨hne, h₂, fun o ho => (h₃ o ho).1.1.1, fun o ho => (h₃ o ho).1.1.2,
      fun o ho => ⟨(h₃ o ho).1.2, (h₃ o ho).2⟩, fun p hp => h₄ p.1 p.2 hp, ?_⟩
    intro a' ha' z' hz'
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    cases closed <;> simpa [Fin.val_inj, -next_apply] using h₅
  · intro h
    refine ⟨⟨⟨⟨by simpa using hne, h.nodup⟩, fun o ho =>
      ⟨⟨⟨h.kind o ho, h.rim o ho⟩, (h.mark_ends o ho).1⟩, (h.mark_ends o ho).2⟩⟩,
      fun p q hpq => h.follows (p, q) hpq⟩, ?_⟩
    have := h.ends a ha z hz
    cases closed <;> simpa [Fin.val_inj, -next_apply] using this

/-- An unmarked edge between lakes. -/
def IsSlitOpen (d : Fin C.size) : Prop :=
  C.kind d = .lake ∧ C.mark d = false ∧ C.kind (C.boundaryMate d) = .lake

/-- An unmarked edge between lakes, read off the table. -/
theorem isSlitOpenAt_table (d : Fin C.size) :
    C.table.isSlitOpenAt d = true ↔ C.IsSlitOpen d := by
  simp only [DartTable.isSlitOpenAt, IsSlitOpen, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, mateAt_table, markAt_table, kindAt_table_eq_one, and_assoc]

variable {C}

/-- Open edges are open from both sides. -/
theorem IsSlitOpen.boundaryMate {d : Fin C.size} (h : C.IsSlitOpen d) :
    C.IsSlitOpen (C.boundaryMate d) :=
  ⟨h.2.2, (mark_boundaryMate d).trans h.2.1, by rw [boundaryMate_boundaryMate]; exact h.1⟩

variable (C)

open Classical in
/-- The other lake across an unmarked edge, on darts. -/
noncomputable def slitMateDart : Perm (Fin C.size) :=
  let g : Fin C.size → Fin C.size := fun d => if C.IsSlitOpen d then C.boundaryMate d else d
  have hg : Function.Involutive g := fun d => by
    by_cases h : C.IsSlitOpen d
    · simp only [g, if_pos h, if_pos h.boundaryMate, boundaryMate_boundaryMate]
    · simp only [g, if_neg h]
  hg.toPerm g

open Classical in
/-- What that map does. -/
theorem slitMateDart_apply (d : Fin C.size) :
    C.slitMateDart d = if C.IsSlitOpen d then C.boundaryMate d else d :=
  rfl

/-- From a lake the faces are the classes of the rims and of crossing open edges. -/
theorem faceSetoid_iff_circleSetoid {d e : Fin C.size} (hd : C.kind d = .lake) :
    C.faceSetoid d e ↔ circleSetoid C.next C.slitMateDart d e := by
  constructor <;> intro h
  · clear hd
    induction h with
    | rel x y h =>
      rcases h.2.2 with rfl | ⟨hm, rfl⟩
      · exact circleSetoid_left _ _ x
      · have := circleSetoid_right C.next C.slitMateDart x
        rwa [slitMateDart_apply, if_pos ⟨h.1, hm, h.2.1⟩] at this
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · classical
    let g : Fin C.size → Option (Quotient C.faceSetoid) := fun u =>
      if C.kind u = .lake then some (Quotient.mk _ u) else none
    have := circleSetoid_le (r := Setoid.ker g) (fun u => ?_) (fun u => ?_) h
    · rw [Setoid.ker_def] at this
      by_cases he : C.kind e = .lake
      · simp only [g, if_pos hd, if_pos he] at this
        exact Quotient.exact (Option.some.inj this)
      · simp only [g, if_pos hd, if_neg he, reduceCtorEq] at this
    · change g u = g (C.next u)
      have hk : C.kind (C.next u) = C.kind u := by rw [next_apply, C.kind_next]
      by_cases hu : C.kind u = .lake
      · simp only [g, hk, if_pos hu]
        exact congrArg some (Quotient.sound
          (Relation.EqvGen.rel _ _ ⟨hu, hk.trans hu, Or.inl rfl⟩))
      · simp only [g, hk, if_neg hu]
    · change g u = g (C.slitMateDart u)
      rw [slitMateDart_apply]
      split
      · next ho =>
        simp only [g, if_pos ho.1, if_pos ho.2.2]
        exact congrArg some (Quotient.sound
          (Relation.EqvGen.rel _ _ ⟨ho.1, ho.2.2, Or.inr ⟨ho.2.1, rfl⟩⟩))
      · rfl

/-- The keys tell the faces apart. -/
theorem faceKeyAt_table_eq_iff (d e : Fin C.size) :
    C.table.faceKeyAt d = C.table.faceKeyAt e ↔ C.faceSetoid d e := by
  have hv : C.table.valueList DartTable.slitMateAt =
      permTable (Equiv.refl _) C.slitMateDart := by
    refine valueList_table C _ _ fun u => ?_
    rw [DartTable.slitMateAt, slitMateDart_apply]
    by_cases h : C.IsSlitOpen u
    · rw [if_pos h, (isSlitOpenAt_table C u).2 h, cond_true, mateAt_table]
    · rw [if_neg h, Bool.eq_false_iff.2 fun e => h ((isSlitOpenAt_table C u).1 e), cond_false]
  have hlab : C.table.faceLabels.getD d 0 = C.table.faceLabels.getD e 0 ↔
      circleSetoid C.next C.slitMateDart d e := by
    rw [DartTable.faceLabels, valueList_table C DartTable.nextAt C.next (by simp), hv,
      length_table, getD_orbitLabels_pair_iff]
  have hnot : ∀ {x y : Fin C.size}, C.kind x ≠ .lake → C.faceSetoid x y → x = y := by
    intro x y hx h
    suffices ∀ {u v}, C.faceSetoid u v → u = v ∨ (C.kind u = .lake ∧ C.kind v = .lake) from
      (this h).resolve_right fun h' => hx h'.1
    intro u v huv
    induction huv with
    | rel a b h => exact Or.inr ⟨h.1, h.2.1⟩
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      · rcases ih' with rfl | ih'
        exacts [Or.inr ih, Or.inr ⟨ih.1, ih'.2⟩]
  simp only [DartTable.faceKeyAt]
  by_cases hd : C.kind d = .lake
  · rw [decide_eq_true ((kindAt_table_eq_one C d).2 hd), cond_true,
      faceSetoid_iff_circleSetoid C hd, ← hlab]
    by_cases he : C.kind e = .lake
    · rw [decide_eq_true ((kindAt_table_eq_one C e).2 he), cond_true]
      omega
    · rw [decide_eq_false ((kindAt_table_eq_one C e).not.2 he), cond_false]
      refine iff_of_false (by omega) fun h => ?_
      rw [hlab, ← faceSetoid_iff_circleSetoid C hd] at h
      exact he (hnot he (Setoid.symm' _ h) ▸ hd)
  · rw [decide_eq_false ((kindAt_table_eq_one C d).not.2 hd), cond_false]
    by_cases he : C.kind e = .lake
    · rw [decide_eq_true ((kindAt_table_eq_one C e).2 he), cond_true]
      exact iff_of_false (by omega) fun h => hd (hnot hd h ▸ he)
    · rw [decide_eq_false ((kindAt_table_eq_one C e).not.2 he), cond_false]
      exact ⟨fun h => Fin.ext (by omega : (d : ℕ) = e) ▸ Setoid.refl' _ _,
        fun h => by rw [hnot hd h]⟩

/-- Going to the next dart across a glued region keeps glued darts glued. -/
theorem kind_next_glue_iff (d : Fin C.size) :
    C.kind ((C.next * C.glue) d) = .glued ↔ C.kind d = .glued := by
  rw [Perm.mul_apply, next_apply, C.kind_next, C.kind_glue]

/-- The next dart at the vertex across a glued region, other darts kept. -/
def vertexStep : Perm (Fin C.size) :=
  Perm.ofSubtype ((C.next * C.glue).subtypePerm (p := fun d => C.kind d = .glued)
    fun d => C.kind_next_glue_iff d)

/-- What that map does. -/
theorem vertexStep_apply (d : Fin C.size) :
    C.vertexStep d = if C.kind d = .glued then C.next (C.glue d) else d := by
  split
  · next h => exact Perm.ofSubtype_apply_of_mem (p := fun d => C.kind d = .glued) _ h
  · next h => exact Perm.ofSubtype_apply_of_not_mem (p := fun d => C.kind d = .glued) _ h

/-- The labels of vertices tell them apart. -/
theorem vertexLabels_table_eq_iff (d e : Fin C.size) :
    C.table.vertexLabels.getD d 0 = C.table.vertexLabels.getD e 0 ↔ C.vertexSetoid d e := by
  have hv : C.table.valueList DartTable.vertexStepAt = permTable (Equiv.refl _) C.vertexStep := by
    refine valueList_table C _ _ fun u => ?_
    rw [DartTable.vertexStepAt, vertexStep_apply]
    by_cases h : C.kind u = .glued
    · rw [decide_eq_true ((kindAt_table_eq_zero C u).2 h), cond_true,
        if_pos h, glueAt_table, nextAt_table]
    · rw [decide_eq_false ((kindAt_table_eq_zero C u).not.2 h), cond_false,
        if_neg h]
  rw [DartTable.vertexLabels, valueList_table C DartTable.rotAt C.rot (by simp), hv, length_table,
    getD_orbitLabels_pair_iff]
  constructor <;> intro h
  · induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · by_cases hx : C.kind x = .glued
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨hx, (vertexStep_apply C x).trans (if_pos hx)⟩)
        · rw [vertexStep_apply, if_neg hx]
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · induction h with
    | rel x y h =>
      rcases h with rfl | ⟨hx, rfl⟩
      · exact circleSetoid_left _ _ x
      · have := circleSetoid_right C.rot C.vertexStep x
        rwa [vertexStep_apply, if_pos hx] at this
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The number of ends of marks at a vertex, read off the table. -/
theorem markDegreeAt_table (d : Fin C.size) : C.table.markDegreeAt d = C.markDegree d := by
  rw [markDegree, ← Nat.card_coe_set_eq]
  refine (card_eq_length_of_injective (g := fun x => (x.1 : ℕ))
    (fun x y e => Subtype.ext (Fin.ext e)) (List.nodup_range.filter _) fun v => ?_).symm
  simp only [List.mem_filter, List.mem_range, length_table, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, ⟨hk, hm⟩, hl⟩
    lift v to Fin C.size using hv
    exact ⟨⟨v, (kindAt_table_eq_one C v).1 hk, (markAt_table C v).symm.trans hm,
      (vertexLabels_table_eq_iff C d v).1 hl⟩, rfl⟩
  · rintro ⟨⟨e, hk, hm, hl⟩, rfl⟩
    exact ⟨e.isLt, ⟨(kindAt_table_eq_one C e).2 hk, (markAt_table C e).trans hm⟩,
      (vertexLabels_table_eq_iff C d e).2 hl⟩

/-! ### The flags -/

/-- A map of the flags is listed by its values at the tails and at the heads. -/
theorem eq_permTable_flag {σ : Perm (Fin C.size × Bool)} {f g : ℕ → ℕ}
    (hf : ∀ d : Fin C.size, f d = flagNumber C.size (σ (d, false)))
    (hg : ∀ d : Fin C.size, g d = flagNumber C.size (σ (d, true))) :
    ((List.range C.table.length).map f ++ (List.range C.table.length).map g) =
      permTable (flagNumber C.size) σ := by
  refine eq_permTable_of_getD _ _ (by simp) fun a => ?_
  obtain ⟨d, _ | _⟩ := a
  · rw [flagNumber_tail, List.getD_append _ _ _ _ (by simp), ← hf,
      List.getD_eq_getElem _ _ (by simp)]
    simp
  · rw [flagNumber_head, List.getD_append_right _ _ _ _ (by simp), ← hg,
      List.getD_eq_getElem _ _ (by simp)]
    simp

open Classical in
/-- The change of the lake on all flags. -/
noncomputable def flagSlit : Perm (Fin C.size × Bool) :=
  let g : Fin C.size × Bool → Fin C.size × Bool := fun φ =>
    if C.IsSlitOpen φ.1 then (C.boundaryMate φ.1, !φ.2) else φ
  have hg : Function.Involutive g := fun φ => by
    by_cases h : C.IsSlitOpen φ.1
    · simp [g, h, h.boundaryMate, boundaryMate_boundaryMate]
    · simp [g, h]
  hg.toPerm g

/-- The list of changes of ends. -/
theorem flagEndList_table : C.table.flagEndList = permTable (flagNumber C.size) C.cellEnd := by
  refine eq_permTable_flag C (fun d => ?_) fun d => ?_
  · rw [length_table, show C.cellEnd (d, false) = (d, true) from rfl, flagNumber_head]
  · rw [show C.cellEnd (d, true) = (d, false) from rfl, flagNumber_tail]

/-- The list of turns at corners. -/
theorem flagCornerList_table :
    C.table.flagCornerList = permTable (flagNumber C.size) C.cellCorner := by
  refine eq_permTable_flag C (fun d => ?_) fun d => ?_
  · rw [prevAt_table, length_table,
      show C.cellCorner (d, false) = (C.next.symm d, true) from rfl, flagNumber_head]
  · rw [show C.cellCorner (d, true) = (C.next d, false) from rfl, flagNumber_tail, nextAt_table]

open Classical in
/-- The list of changes of lakes. -/
theorem flagSlitList_table : C.table.flagSlitList = permTable (flagNumber C.size) C.flagSlit := by
  have hs : ∀ φ, C.flagSlit φ = if C.IsSlitOpen φ.1 then (C.boundaryMate φ.1, !φ.2) else φ :=
    fun _ => rfl
  refine eq_permTable_flag C (fun d => ?_) fun d => ?_ <;>
    rw [hs] <;> by_cases h : C.IsSlitOpen d
  · rw [if_pos h, (isSlitOpenAt_table C d).2 h, cond_true, length_table, mateAt_table,
      Bool.not_false, flagNumber_head]
  · rw [if_neg h, Bool.eq_false_iff.2 fun e => h ((isSlitOpenAt_table C d).1 e), cond_false,
      flagNumber_tail]
  · rw [if_pos h, (isSlitOpenAt_table C d).2 h, cond_true, mateAt_table, Bool.not_true,
      flagNumber_tail]
  · rw [if_neg h, Bool.eq_false_iff.2 fun e => h ((isSlitOpenAt_table C d).1 e), cond_false,
      length_table, flagNumber_head]

/-- The circles on the flags of lakes are counted by the labels on the list of these flags. -/
theorem flagCount_table {σ τ : Perm (Fin C.size × Bool)} {a b : Perm C.LakeFlag}
    (ha : ∀ x : C.LakeFlag, σ (x.1.1, x.2) = ((a x).1.1, (a x).2))
    (hb : ∀ x : C.LakeFlag, τ (x.1.1, x.2) = ((b x).1.1, (b x).2)) :
    C.table.flagCount (permTable (flagNumber C.size) σ) (permTable (flagNumber C.size) τ) =
      numCircles a b := by
  refine (card_quotient_eq_length_dedup
    (g := fun x : C.LakeFlag => (orbitLabels [permTable (flagNumber C.size) σ,
      permTable (flagNumber C.size) τ] (C.size + C.size)).getD
        (flagNumber C.size (x.1.1, x.2)) 0) (fun x y => ?_) fun v => ?_).symm
  · rw [getD_orbitLabels_circle_iff]
    exact circleSetoid_iff_of_injective (j := fun x : C.LakeFlag => (x.1.1, x.2))
      (fun p q e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :)) ha hb x y
  · simp only [DartTable.lakeFlagList, List.map_append, List.map_map, List.mem_append,
      List.mem_map, Function.comp_apply, List.mem_filter, List.mem_range, length_table,
      decide_eq_true_eq]
    constructor
    · rintro (⟨d, ⟨hd, hk⟩, rfl⟩ | ⟨d, ⟨hd, hk⟩, rfl⟩) <;>
        lift d to Fin C.size using hd <;> rw [kindAt_table_eq_one] at hk
      · exact ⟨(⟨d, hk⟩, false), by rw [flagNumber_tail]⟩
      · exact ⟨(⟨d, hk⟩, true), by rw [flagNumber_head]⟩
    · rintro ⟨⟨⟨d, hk⟩, _ | _⟩, rfl⟩
      · exact Or.inl ⟨d, ⟨d.isLt, (kindAt_table_eq_one C d).2 hk⟩, by rw [flagNumber_tail]⟩
      · exact Or.inr ⟨d, ⟨d.isLt, (kindAt_table_eq_one C d).2 hk⟩, by rw [flagNumber_head]⟩

/-- The Euler characteristic of the cut faces, read off the table. -/
theorem slitEuler_table : C.slitEuler =
    (C.table.flagCount C.table.flagCornerList C.table.flagSlitList : ℤ) -
      C.table.flagCount C.table.flagEndList C.table.flagSlitList +
      C.table.flagCount C.table.flagEndList C.table.flagCornerList := by
  classical
  have hend : ∀ x : C.LakeFlag,
      C.cellEnd (x.1.1, x.2) = ((C.lakeEndPerm x).1.1, (C.lakeEndPerm x).2) := fun _ => rfl
  have hcorner : ∀ x : C.LakeFlag,
      C.cellCorner (x.1.1, x.2) = ((C.lakeCornerPerm x).1.1, (C.lakeCornerPerm x).2) := by
    rintro ⟨d, _ | _⟩ <;> rfl
  have hslit : ∀ x : C.LakeFlag,
      C.flagSlit (x.1.1, x.2) = ((C.slitMatePerm x).1.1, (C.slitMatePerm x).2) := fun x => by
    change (if C.IsSlitOpen x.1.1 then (C.boundaryMate x.1.1, !x.2) else (x.1.1, x.2)) = _
    have e : C.slitMatePerm x =
        if h : C.mark x.1.1 = false ∧ C.kind (C.boundaryMate x.1.1) = .lake then
          (⟨C.boundaryMate x.1.1, h.2⟩, !x.2) else x := rfl
    rw [e]
    by_cases h : C.mark x.1.1 = false ∧ C.kind (C.boundaryMate x.1.1) = .lake
    · rw [if_pos (show C.IsSlitOpen x.1.1 from ⟨x.1.2, h.1, h.2⟩), dif_pos h]
    · rw [if_neg fun ho : C.IsSlitOpen x.1.1 => h ⟨ho.2.1, ho.2.2⟩, dif_neg h]
  rw [slitEuler, flagCornerList_table, flagSlitList_table, flagEndList_table,
    flagCount_table C hcorner hslit, flagCount_table C hend hslit, flagCount_table C hend hcorner]

/-- The darts naming the faces of a plate, read off the table. -/
theorem capFaceList_table (a z : Fin C.size) (lakes : Fin 3) :
    C.table.capFaceList a z lakes = (C.capFaces a z lakes).map Fin.val := by
  fin_cases lakes <;> simp [DartTable.capFaceList, capFaces, -next_apply]

/-- The ends, read off the table. -/
theorem hasCapEnds_table {a : Fin C.size} {out : List (Fin C.size)} (ha : out.head? = some a) :
    C.table.hasCapEnds (out.map Fin.val) = true ↔ ∀ o ∈ out,
      C.faceSetoid (C.boundaryMate a) (C.boundaryMate o) ∧
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate (C.next (C.next o))) := by
  simp only [DartTable.hasCapEnds, List.all_eq_true, List.forall_mem_map, Bool.and_eq_true,
    decide_eq_true_eq, List.head?_map, ha, Option.map_some, Option.getD_some, mateAt_table,
    nextAt_table, faceKeyAt_table_eq_iff]

/-- The faces, read off the table. -/
theorem hasCapFaces_table (a z : Fin C.size) (lakes : Fin 3) :
    C.table.hasCapFaces a z lakes = true ↔
      (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
        (∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) ∧
        (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
          (C.boundaryMate (C.next (C.next (C.next z))))) := by
  have h₁ : ((C.table.capFaceList a z lakes).map C.table.faceKeyAt).dedup.length =
      ((C.table.capFaceList a z lakes).map C.table.faceKeyAt).length ↔
      (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) := by
    rw [length_dedup_eq_iff, capFaceList_table, List.map_map, List.Nodup, List.pairwise_map]
    refine ⟨fun h => h.imp fun {x y} hne he => hne ((faceKeyAt_table_eq_iff C x y).2 he),
      fun h => h.imp fun {x y} hne he => hne ((faceKeyAt_table_eq_iff C x y).1 he)⟩
  have h₂ : ((List.range C.table.length).all fun d => !decide (C.table.kindAt d = 1) ||
      !(C.table.capFaceList a z lakes).all fun x =>
        !decide (C.table.faceKeyAt x = C.table.faceKeyAt d)) = true ↔
      ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d := by
    rw [all_range_table]
    simp only [capFaceList_table, List.all_map, Function.comp_def, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, kindAt_table_eq_one, List.all_eq_false,
      faceKeyAt_table_eq_iff, not_not, ← imp_iff_not_or]
  have h₃ : (!decide (lakes = 1) || decide (C.table.faceKeyAt (C.table.mateAt (C.table.nextAt a)) =
      C.table.faceKeyAt (C.table.mateAt
        (C.table.nextAt (C.table.nextAt (C.table.nextAt z)))))) = true ↔
      (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
        (C.boundaryMate (C.next (C.next (C.next z))))) := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      mateAt_table, nextAt_table, faceKeyAt_table_eq_iff, ← imp_iff_not_or]
  rw [DartTable.hasCapFaces, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, h₁, h₂, h₃,
    and_assoc]

/-- The ends being apart, read off the table. -/
theorem hasApartEnds_table (a : Fin C.size) :
    C.table.hasApartEnds a = true ↔ ∀ d, C.mark d = true →
      C.faceSetoid (C.boundaryMate a) d →
      ¬ C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate d) := by
  rw [DartTable.hasApartEnds, all_range_table]
  refine forall_congr' fun d => ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, markAt_table,
    mateAt_table, nextAt_table, faceKeyAt_table_eq_iff, ← Bool.not_eq_true (C.mark d)]
  tauto

/-- The counts, read off the table. -/
theorem hasCapCounts_table (lakes : Fin 3) :
    C.table.hasCapCounts lakes = true ↔ C.slitEuler = (![2, 4, 5] : Fin 3 → ℤ) lakes ∧
      (∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ)) ∧
      {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
        (![0, 12, 18] : Fin 3 → ℕ) lakes := by
  have hv : ((![2, 4, 5] : Fin 3 → ℕ) lakes : ℤ) = (![2, 4, 5] : Fin 3 → ℤ) lakes := by
    fin_cases lakes <;> rfl
  have hb : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
      ((List.range C.table.length).filter fun d => decide (C.table.kindAt d = 1) &&
        C.table.markAt d && decide (C.table.markDegreeAt d = 3)).length := by
    rw [← Nat.card_coe_set_eq]
    refine card_eq_length_of_injective (g := fun x => (x.1 : ℕ))
      (fun x y e => Subtype.ext (Fin.ext e)) (List.nodup_range.filter _) fun v => ?_
    simp only [List.mem_filter, List.mem_range, length_table, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, ⟨hk, hm⟩, hd⟩
      lift v to Fin C.size using hv
      exact ⟨⟨v, (kindAt_table_eq_one C v).1 hk, (markAt_table C v).symm.trans hm,
        (markDegreeAt_table C v).symm.trans hd⟩, rfl⟩
    · rintro ⟨⟨e, hk, hm, hd⟩, rfl⟩
      exact ⟨e.isLt, ⟨(kindAt_table_eq_one C e).2 hk, (markAt_table C e).trans hm⟩,
        (markDegreeAt_table C e).trans hd⟩
  rw [slitEuler_table, hb, DartTable.hasCapCounts, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, all_range_table, and_assoc]
  refine and_congr (by omega) (and_congr (forall_congr' fun d => ?_) Iff.rfl)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    kindAt_table_eq_one, markDegreeAt_table, Finset.mem_insert, Finset.mem_singleton,
    ← imp_iff_not_or, or_assoc]

/-- **Caps are recognised on the table.** -/
theorem isCap_table (out : List (Fin C.size)) (lakes : Fin 3) :
    C.table.isCap (out.map Fin.val) lakes = true ↔ C.IsCap out lakes := by
  rcases eq_or_ne out [] with rfl | hne
  · exact iff_of_false (by simp [DartTable.isCap, DartTable.isOuterChain])
      fun h => h.chain.ne_nil rfl
  obtain ⟨a, ha⟩ : ∃ a, out.head? = some a := ⟨_, (List.head?_eq_some_head hne)⟩
  obtain ⟨z, hz⟩ : ∃ z, out.getLast? = some z := ⟨_, (List.getLast?_eq_some_getLast hne)⟩
  have hmate : ((List.range C.table.length).all fun d => !decide (C.table.kindAt d = 1) ||
      decide (C.table.kindAt (C.table.mateAt d) = 1)) = true ↔
      ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake := by
    rw [all_range_table]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      mateAt_table, kindAt_table_eq_one, ← imp_iff_not_or]
  simp only [DartTable.isCap, Bool.and_eq_true, isOuterChain_table, hmate, hasCapEnds_table C ha,
    List.head?_map, List.getLast?_map, ha, hz, Option.map_some, Option.getD_some,
    hasCapFaces_table, hasApartEnds_table, hasCapCounts_table]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    refine ⟨h₁, h₂, fun a' ha' => ?_, fun a' ha' z' hz' => ?_, fun a' ha' => ?_, h₆.1, h₆.2.1,
      h₆.2.2⟩ <;> obtain rfl := Option.some.inj (ha.symm.trans ha')
    · exact h₃
    · obtain rfl := Option.some.inj (hz.symm.trans hz')
      exact h₄
    · exact h₅
  · intro h
    exact ⟨⟨⟨⟨⟨h.chain, h.mate_lake⟩, h.ends a ha⟩, h.faces a ha z hz⟩, h.apart a ha⟩, h.euler,
      h.degree, h.branches⟩

end PatternedComplex

end NormalSurfaces.Knottedness
