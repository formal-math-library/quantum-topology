/-
The rest of a purged cut and its table.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.NodeTable
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateEdges
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTable

/-!
# The rest of a purge on codes

After the collapses the regions between the product part and the rest are unglued and the product
part is left out.  Both are read from codes: which darts are in the product part from the listed
cells and the receiving darts of the plates, and the rest from the core.  So the table of the
darts that stay is the table of the complex of a purge.

## Main results

* `PatternedComplex.PlateData.mem_productDarts_old`, `mem_productDarts_side`: the product part
  with plates.
* `PatternedComplex.PlateData.exists_frontier`: the frontier of that part may be unglued.
* `PatternedComplex.Pattern.IsCompressedBy.isMapsOf_topMaps`: the maps after the ungluing.
* `PatternedComplex.Pattern.IsCompressedBy.exists_restList`, `exists_rest`: the rest and its
  table.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex

variable {C : PatternedComplex} {V P : Finset (Fin C.size)}

namespace PlateData

variable (D : C.PlateData)

/-- A dart of the product part with plates, by its plate dart. -/
theorem mem_productDarts_dartNumber (v : D.PlateDart) :
    D.dartNumber v ∈ (C.plated D).productDarts
        ((D.verticals V P).map D.dartNumber.toEmbedding) ↔
      v ∈ D.verticals V P ∨ D.plateNext (D.plateFlip v) ∈ D.verticals V P ∨
        D.plateNext (D.plateFlip (D.plateNext (D.plateFlip v))) ∈ D.verticals V P := by
  have hmem : ∀ w, D.dartNumber w ∈ (D.verticals V P).map D.dartNumber.toEmbedding ↔
      w ∈ D.verticals V P := fun w => Finset.mem_map' _
  rw [mem_productDarts_iff, PlateData.plated_rot_apply, PlateData.plated_rot_apply, hmem, hmem,
    hmem]

/-- A kept dart is in the product part with plates exactly when it is in the product part. -/
theorem mem_productDarts_old (d : D.kept) :
    D.dartNumber (.old d) ∈ (C.plated D).productDarts
        ((D.verticals V P).map D.dartNumber.toEmbedding) ↔ d.1 ∈ C.productDarts V := by
  rw [D.mem_productDarts_dartNumber, mem_productDarts_iff]
  simp [verticals, plateNext, plateFlip, C.flip_flip]

/-- The darts of the sides of a plate are in the product part with plates exactly when one of
its sides is glued into the given cells. -/
theorem mem_productDarts_side (v : D.PlateDart) (i : Fin D.sides)
    (hv : (∃ j, v = .side (i, j)) ∨ ∃ f, v = .cover i f) :
    D.dartNumber v ∈ (C.plated D).productDarts
        ((D.verticals V P).map D.dartNumber.toEmbedding) ↔
      ∃ k, D.succ.SameCycle i k ∧ ∃ d, D.side k = some d ∧ d ∈ P := by
  rw [D.mem_productDarts_dartNumber]
  rcases hv with ⟨j, rfl⟩ | ⟨f, rfl⟩
  · fin_cases j <;> simp [verticals, plateNext, plateFlip, Perm.sameCycle_apply_left,
      show (-1 : Fin 4) = 3 from rfl]
  · cases f <;> simp [verticals, plateNext, plateFlip, Perm.sameCycle_apply_left,
      Perm.sameCycle_symm_apply_left, show (-1 : Fin 4) = 3 from rfl]

/-- The product part with plates is closed under the maps at a cell. -/
theorem mem_productDarts_next_iff (h : C.IsProductSet V) (u : Fin (C.plated D).size) :
    (C.plated D).next u ∈ (C.plated D).productDarts
        ((D.verticals V P).map D.dartNumber.toEmbedding) ↔
      u ∈ (C.plated D).productDarts ((D.verticals V P).map D.dartNumber.toEmbedding) := by
  set V' := (D.verticals V P).map D.dartNumber.toEmbedding with hV'
  have hrot : ∀ x, x ∈ (C.plated D).productDarts V' →
      (C.plated D).rot x ∈ (C.plated D).productDarts V' := fun x => rot_mem_productDarts
  have hrot' : ∀ x, (C.plated D).rot x ∈ (C.plated D).productDarts V' ↔
      x ∈ (C.plated D).productDarts V' := fun x =>
    ⟨fun hx => (C.plated D).rot_rot_rot x ▸ hrot _ (hrot _ hx), hrot x⟩
  have hflip : ∀ x, x ∈ (C.plated D).productDarts V' →
      (C.plated D).flip x ∈ (C.plated D).productDarts V' := by
    intro x hx
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective x
    rw [PlateData.plated_flip_apply]
    rcases w with d | ⟨i, j⟩ | ⟨i, f⟩
    · rw [hV', D.mem_productDarts_old] at hx
      exact (D.mem_productDarts_old _).2 (h.flip_mem_productDarts hx)
    · rw [hV', D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)] at hx
      fin_cases j
      · exact (D.mem_productDarts_side _ i (.inr ⟨false, rfl⟩)).2 hx
      · exact (D.mem_productDarts_side _ (D.succ i) (.inl ⟨3, rfl⟩)).2
          (by simpa [Perm.sameCycle_apply_left] using hx)
      · exact (D.mem_productDarts_side _ i (.inr ⟨true, rfl⟩)).2 hx
      · exact (D.mem_productDarts_side _ (D.succ.symm i) (.inl ⟨1, rfl⟩)).2
          (by simpa [Perm.sameCycle_symm_apply_left] using hx)
    · rw [hV', D.mem_productDarts_side _ i (.inr ⟨f, rfl⟩)] at hx
      cases f
      · exact (D.mem_productDarts_side _ i (.inl ⟨0, rfl⟩)).2 hx
      · exact (D.mem_productDarts_side _ i (.inl ⟨2, rfl⟩)).2 hx
  rw [next_apply, hrot']
  exact ⟨fun hx => (C.plated D).flip_flip u ▸ hflip _ hx, hflip u⟩

/-- The frontier of the product part with plates may be unglued, and what is off that part is
then a closed list. -/
theorem exists_frontier (h : C.IsProductSet V) :
    ∃ (W : Finset (Fin (C.plated D).size)) (hW : (C.plated D).IsUngluable W),
      (∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
        ¬ (d ∈ (C.plated D).productDarts ((D.verticals V P).map D.dartNumber.toEmbedding) ↔
            (C.plated D).glue d ∈
              (C.plated D).productDarts ((D.verticals V P).map D.dartNumber.toEmbedding))) ∧
      ∀ L : List (Fin ((C.plated D).unglue hW).size), L.Nodup →
        (∀ d, d ∈ L ↔
          d ∉ (C.plated D).productDarts ((D.verticals V P).map D.dartNumber.toEmbedding)) →
        ((C.plated D).unglue hW).IsClosedList L := by
  classical
  set Q := C.plated D
  set R := Q.productDarts ((D.verticals V P).map D.dartNumber.toEmbedding)
  have hnext : ∀ d, Q.next d ∈ R ↔ d ∈ R := D.mem_productDarts_next_iff h
  have hrot : ∀ d, Q.rot d ∈ R ↔ d ∈ R := fun d =>
    ⟨fun hd => Q.rot_rot_rot d ▸ rot_mem_productDarts (rot_mem_productDarts hd),
      rot_mem_productDarts⟩
  have hflip : ∀ d, Q.flip d ∈ R ↔ d ∈ R := fun d => by rw [← hrot, ← next_apply, hnext]
  let W : Finset (Fin Q.size) :=
    Finset.univ.filter fun d => Q.kind d = .glued ∧ ¬ (d ∈ R ↔ Q.glue d ∈ R)
  have hWmem : ∀ d, d ∈ W ↔ Q.kind d = .glued ∧ ¬ (d ∈ R ↔ Q.glue d ∈ R) := fun d => by simp [W]
  have hW : Q.IsUngluable W := by
    refine ⟨fun d hd => ((hWmem d).1 hd).1, fun d hd => ?_, fun d hd => ?_⟩ <;>
      obtain ⟨hk, hne⟩ := (hWmem d).1 hd <;> rw [hWmem]
    · refine ⟨by rwa [next_apply, Q.kind_next], ?_⟩
      have hback : Q.next (Q.glue (Q.next d)) = Q.glue d := Q.next_glue_next d hk
      rwa [hnext, ← hnext (Q.glue (Q.next d)), hback]
    · rw [Q.glue_glue, Q.kind_glue]
      exact ⟨hk, fun e => hne e.symm⟩
  refine ⟨W, hW, hWmem, fun L hnd hmem => ⟨hnd, fun d hd => ?_, fun d hd => ?_,
    fun (d : Fin Q.size) hd => ?_⟩⟩ <;> replace hd := (hmem d).1 hd <;> refine (hmem _).2 ?_
  · exact fun hx => hd ((hrot d).1 hx)
  · exact fun hx => hd ((hflip d).1 hx)
  · show hW.keptGlue d ∉ R
    rw [hW.keptGlue_apply]
    split_ifs with hdW
    · exact hd
    · intro hx
      by_cases hk : Q.kind d = .glued
      · exact hdW ((hWmem d).2 ⟨hk, fun e => hd (e.2 hx)⟩)
      · exact hd (Q.glue_eq_self hk ▸ hx)

variable {α : Type*} {code : Fin C.size → α} {rows : List (Option α × ℕ × Bool)}

/-- The sides round the plate of a side, on rows. -/
theorem mem_plateSides_iff
    (hrows : rows = List.ofFn fun i => ((D.side i).map code, (D.succ i : ℕ), D.line i))
    (i : Fin D.sides) (n : ℕ) :
    n ∈ plateSides rows i ↔ ∃ k, D.succ.SameCycle i k ∧ (k : ℕ) = n := by
  let succs : ℕ → List ℕ := fun k => (rows[k]?).elim [] fun r => [r.2.1]
  have hs : ∀ k : Fin D.sides, succs k = [(D.succ k : ℕ)] := fun k => by simp [succs, hrows]
  have hreach : ∀ b, IsReached succs [(i : ℕ)] b →
      ∃ k, D.succ.SameCycle i k ∧ (k : ℕ) = b := by
    rintro b ⟨a, ha, hr⟩
    obtain rfl := List.mem_singleton.1 ha
    induction hr with
    | refl => exact ⟨i, Perm.SameCycle.refl _ _, rfl⟩
    | tail _ hb ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      rw [hs, List.mem_singleton] at hb
      exact ⟨D.succ k, Perm.sameCycle_apply_right.2 hk, hb.symm⟩
  have hclosed : isClosedUnder succs (closeList succs rows.length [(i : ℕ)]) = true := by
    refine isClosedUnder_closeList fun T hT hTr => ?_
    refine (List.Nodup.subperm (l₂ := (List.finRange D.sides).map Fin.val) hT
      fun b hb => ?_).length_le.trans (by simp [hrows])
    obtain ⟨k, -, rfl⟩ := hreach b (hTr b hb)
    exact List.mem_map_of_mem (List.mem_finRange k)
  refine (mem_closeList_iff hclosed).trans ⟨hreach n, ?_⟩
  rintro ⟨k, hk, rfl⟩
  obtain ⟨m, rfl⟩ := hk.exists_nat_pow_eq
  induction m with
  | zero => exact ⟨i, List.mem_singleton_self _, .refl⟩
  | succ m ih =>
    obtain ⟨a, ha, hr⟩ := ih (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
    exact ⟨a, ha, hr.tail (by simp [hs, pow_succ'])⟩

/-- The sides of plates glued at selected darts, on rows. -/
theorem mem_sidesInto_iff
    (hrows : rows = List.ofFn fun i => ((D.side i).map code, (D.succ i : ℕ), D.line i))
    (sel : α → Bool) (i : Fin D.sides) :
    (i : ℕ) ∈ sidesInto rows sel ↔
      ∃ k, D.succ.SameCycle i k ∧ ∃ d, D.side k = some d ∧ sel (code d) = true := by
  simp only [sidesInto, List.mem_filter, List.mem_range, List.any_eq_true,
    D.mem_plateSides_iff hrows]
  constructor
  · rintro ⟨-, _, ⟨k, hk, rfl⟩, hsel⟩
    cases hd : D.side k with
    | none => simp [hrows, hd] at hsel
    | some d => exact ⟨k, hk, d, hd, by simpa [hrows, hd] using hsel⟩
  · rintro ⟨k, hk, d, hd, hsel⟩
    exact ⟨by simp [hrows], _, ⟨k, hk, rfl⟩, by simp [hrows, hd, hsel]⟩

/-- The darts of listed sides of plates have the listed codes. -/
theorem exists_sideDarts (code : Fin C.size → α) (sides : List (Fin D.sides)) :
    ∃ L : List D.PlateDart, L.map (D.plateCode code) = plateDartCodes (sides.map Fin.val) ∧
      ∀ v, v ∈ L ↔ ∃ i ∈ sides, (∃ j, v = .side (i, j)) ∨ ∃ f, v = .cover i f := by
  refine ⟨sides.flatMap fun i => [.side (i, 0), .side (i, 1), .side (i, 2), .side (i, 3),
    .cover i false, .cover i true], ?_, fun v => ?_⟩
  · rw [List.map_flatMap, plateDartCodes, List.flatMap_map]
    rfl
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine exists_congr fun i => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · rintro (⟨j, rfl⟩ | ⟨f, rfl⟩)
      · fin_cases j <;> simp
      · cases f <;> simp

end PlateData

namespace Pattern.IsCompressedBy

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
variable {rs : List CompressedPattern.PurgeRecord} {D : (C.cut P).PlateData}
variable (hrows : m.topRows rs =
    List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
include h hedge hrows

/-- The darts of the product part with the plates after all collapses, read from codes. -/
theorem inTopProduct_plateCode (u : Fin ((C.cut P).plated D).size) :
    m.inTopProduct rs (D.plateCode P.cutCode (D.dartNumber.symm u)) = true ↔
      u ∈ ((C.cut P).plated D).productDarts
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding) := by
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective u
  rw [Equiv.symm_apply_apply]
  have hside : ∀ i : Fin D.sides, (i : ℕ) ∈ sidesInto (m.topRows rs) m.inProduct ↔
      ∃ k, D.succ.SameCycle i k ∧ ∃ d, D.side k = some d ∧
        d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun i => by
    simp only [D.mem_sidesInto_iff hrows, h.inProduct_cutCode_iff hedge]
  rcases v with d | ⟨i, j⟩ | ⟨i, f⟩
  · rw [D.mem_productDarts_old, ← h.inProduct_cutCode_iff hedge]
    rfl
  · rw [D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩), ← hside]
    simp [CompressedPattern.inTopProduct, PlateData.plateCode]
    exact decide_eq_true_iff
  · rw [D.mem_productDarts_side _ i (.inr ⟨f, rfl⟩), ← hside]
    simp [CompressedPattern.inTopProduct, PlateData.plateCode]
    exact decide_eq_true_iff

omit hedge in
/-- **The edges after the collapses are short.** -/
theorem exists_edgeList_topRows (u : Fin ((C.cut P).plated D).size) :
    ∃ L : List (Fin ((C.cut P).plated D).size), L.length ≤ m.edgeBound (m.topRows rs) ∧ u ∈ L ∧
      (∀ x ∈ L, ((C.cut P).plated D).flip x ∈ L) ∧
      ∀ x ∈ L, ((C.cut P).plated D).glue x ∈ L := by
  have hlen : (m.topRows rs).length = D.sides := by simp [hrows]
  have hT : m.table.length = C.size := by rw [h.table_eq, length_table]
  have key : ∀ b, b * (4 * D.sides + 1) + 2 ≤ m.edgeBound (m.topRows rs) →
      (∀ d, ∃ L : List (Fin (C.cut P).size), L.length ≤ b ∧ d ∈ L ∧
        (∀ x ∈ L, (C.cut P).flip x ∈ L) ∧ ∀ x ∈ L, (C.cut P).glue x ∈ L) →
      ∃ L : List (Fin ((C.cut P).plated D).size),
        L.length ≤ m.edgeBound (m.topRows rs) ∧ u ∈ L ∧
        (∀ x ∈ L, ((C.cut P).plated D).flip x ∈ L) ∧
        ∀ x ∈ L, ((C.cut P).plated D).glue x ∈ L := fun b hb hL => by
    obtain ⟨L, hl, hu⟩ := D.exists_edgeList hL u
    exact ⟨L, hl.trans hb, hu⟩
  rw [CompressedPattern.edgeBound, hlen, hT] at key
  rw [CompressedPattern.edgeBound, hlen, hT]
  rcases isEmpty_or_nonempty (Fin (C.cut P).size) with he | ⟨⟨d⟩⟩
  · exact key 0 (by nlinarith [Nat.zero_le C.size]) fun d => (he.false d).elim
  · obtain ⟨L, hl, hd, hf, -⟩ := P.exists_edgeList d
    have h2 : 2 ≤ L.length := by
      have hnd : [d, (C.cut P).flip d].Nodup := by simp [((C.cut P).flip_ne d).symm]
      exact (List.Nodup.subperm hnd (by simp [hd, hf d hd])).length_le
    exact key (C.size + 1) (by nlinarith) P.exists_edgeList

/-- **The maps after the collapses and the ungluing** are those of the complex of the purge. -/
theorem isMapsOf_topMaps {W : Finset (Fin ((C.cut P).plated D).size)}
    (hW : ((C.cut P).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
          ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps)
              ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                D.dartNumber.toEmbedding))) :
    (m.topMaps rs).IsMapsOf (((C.cut P).plated D).unglue hW)
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) := by
  have hM := h.isMapsOf_cutMaps.plated hrows
  refine hM.unglued hW (fun u => ?_) fun u => ?_
  · have hk : (((C.cut P).plated D).kind u).code = 0 ↔ ((C.cut P).plated D).kind u = .glued := by
      cases ((C.cut P).plated D).kind u <;> decide
    simp only [CompressedPattern.inCutOff]
    rw [hM.kind, hM.glue, Bool.eq_iff_iff, decide_eq_true_eq, hWspec,
      ← h.inTopProduct_plateCode hedge hrows, ← h.inTopProduct_plateCode hedge hrows]
    rw [Bool.and_eq_true, decide_eq_true_eq, hk, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      Bool.eq_iff_iff]
  · exact h.exists_edgeList_topRows hrows u

/-- The darts off the product part with plates, in the order of their codes. -/
theorem exists_restDarts
    (hkept : ∀ d, m.inCore (P.cutCode d) = true →
      (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ D.kept)) :
    ∃ L : List (Fin ((C.cut P).plated D).size),
      L.map (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) = m.restCodes rs ∧
      ∀ d, d ∈ L ↔ d ∉ ((C.cut P).plated D).productDarts
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding) := by
  classical
  obtain ⟨Lc, -, hLc, -, -, -⟩ := h.exists_core hedge
  let keep : Fin (C.cut P).size → Bool := fun d =>
    m.isKeptDart rs (P.cutCode d) && !m.inProduct (P.cutCode d)
  have hcore : ∀ d, d ∈ Lc ↔ m.inCore (P.cutCode d) = true := fun d => by
    rw [CompressedPattern.inCore, decide_eq_true_iff, ← hLc]
    exact (List.mem_map_of_injective (f := fun e => P.cutCode e) P.cutCode_injective).symm
  obtain ⟨Ls, hLs, hLsmem⟩ := D.exists_sideDarts P.cutCode ((List.finRange D.sides).filter
    fun i => !decide ((i : ℕ) ∈ sidesInto (m.topRows rs) m.inProduct))
  let Lo : List D.PlateDart := (Lc.filter keep).attach.map fun d =>
    .old ⟨d.1, (hkept d.1 ((hcore _).1 (List.mem_filter.1 d.2).1)).1
      (by
        have := (List.mem_filter.1 d.2).2
        simp only [keep, Bool.and_eq_true] at this
        exact this.1)⟩
  refine ⟨(Lo ++ Ls).map D.dartNumber, ?_, fun u => ?_⟩
  · rw [List.map_map, List.map_append, CompressedPattern.restCodes]
    have hcomp : (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) ∘ D.dartNumber =
        D.plateCode P.cutCode := funext fun v =>
      congrArg (D.plateCode P.cutCode) (D.dartNumber.symm_apply_apply v)
    rw [hcomp, hLs, ← hLc, List.filter_map, List.map_map]
    refine congrArg₂ _ ?_ (congrArg plateDartCodes ?_)
    · simp only [List.map_map]
      exact (Lc.filter keep).attach_map_val
        (f := fun d => ((some (P.cutCode d), 0, 0) : PlateCode CutCode))
    · rw [hrows, List.length_ofFn, ← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
  · obtain ⟨v, rfl⟩ := D.dartNumber.surjective u
    rw [List.mem_map_of_injective D.dartNumber.injective, List.mem_append, hLsmem]
    have hsides : ∀ v (i : Fin D.sides), ((∃ j, v = .side (i, j)) ∨ ∃ f, v = .cover i f) →
        (D.dartNumber v ∉ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
          (i : ℕ) ∉ sidesInto (m.topRows rs) m.inProduct) := fun v i hvi => by
      rw [D.mem_productDarts_side v i hvi, D.mem_sidesInto_iff hrows]
      simp only [h.inProduct_cutCode_iff hedge]
    rcases v with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, f⟩
    · rw [D.mem_productDarts_old, ← h.inProduct_cutCode_iff hedge]
      simp only [Lo, List.mem_map, List.mem_attach, true_and, reduceCtorEq, exists_false,
        or_false, and_false, PlateData.PlateDart.old.injEq, Subtype.exists, List.mem_filter,
        Subtype.mk.injEq, exists_prop, exists_eq_right, hcore, keep, Bool.and_eq_true,
        Bool.not_eq_true', Bool.not_eq_true]
      refine ⟨fun hx => hx.2.2, fun hx => ?_⟩
      have hc : m.inCore (P.cutCode d) = true := by
        simp only [CompressedPattern.inProduct, Bool.not_eq_false'] at hx
        exact hx
      exact ⟨hc, (hkept d hc).2 hd, hx⟩
    · rw [hsides _ i (.inl ⟨j, rfl⟩)]
      simp [Lo, List.mem_filter]
    · rw [hsides _ i (.inr ⟨f, rfl⟩)]
      simp [Lo, List.mem_filter]

/-- **The darts that stay after a purge**: the regions between the product part and the rest may
be unglued, the darts that stay are a closed list with the listed codes, and its table is the
one written from codes. -/
theorem exists_restList (hnd : (m.restCodes rs).Nodup)
    (hkept : ∀ d, m.inCore (P.cutCode d) = true →
      (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ D.kept)) :
    ∃ (W : Finset (Fin ((C.cut P).plated D).size)) (hW : ((C.cut P).plated D).IsUngluable W)
      (L : List (Fin (((C.cut P).plated D).unglue hW).size))
      (hL : (((C.cut P).plated D).unglue hW).IsClosedList L),
      (∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
        ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
              ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                D.dartNumber.toEmbedding) ↔
            ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
              ((D.verticals (P.bundleVerticals P.parallelGaps)
                ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                  D.dartNumber.toEmbedding))) ∧
      (∀ d, d ∈ L ↔ d ∉ ((C.cut P).plated D).productDarts
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding)) ∧
      L.map (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) = m.restCodes rs ∧
      ((((C.cut P).plated D).unglue hW).restrict L hL).table = m.restTable rs := by
  obtain ⟨W, hW, hWmem, hclosed⟩ :=
    D.exists_frontier (P := (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
      (isBundleClosed_parallelGaps.isProductSet hedge)
  obtain ⟨L, hLmap, hLmem⟩ := h.exists_restDarts hedge hrows hkept
  have hL := hclosed L (List.Nodup.of_map (fun u => D.plateCode P.cutCode (D.dartNumber.symm u))
    (hLmap ▸ hnd)) hLmem
  refine ⟨W, hW, L, hL, hWmem, hLmem, hLmap,
    ((h.isMapsOf_topMaps hedge hrows hW hWmem).ofCodes_eq hL).symm.trans ?_⟩
  show DartTable.ofCodes (L.map fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) _ _ _ _ _ = _
  rw [hLmap]
  rfl

/-- **The rest of a purge**: when it has capped corners, its opened bridges may be truncated, and
so they are by the program on tables. -/
theorem exists_rest (hnd : (m.restCodes rs).Nodup)
    (hcap : (m.restTable rs).isVertexCapped = true)
    (hkept : ∀ d, m.inCore (P.cutCode d) = true →
      (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ D.kept)) :
    ∃ (W : Finset (Fin ((C.cut P).plated D).size)) (hW : ((C.cut P).plated D).IsUngluable W)
      (L : List (Fin (((C.cut P).plated D).unglue hW).size))
      (hL : (((C.cut P).plated D).unglue hW).IsClosedList L)
      (hE : ((((C.cut P).plated D).unglue hW).restrict L hL).IsTruncatable
        (openBridge ((((C.cut P).plated D).unglue hW).restrict L hL))),
      (∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
        ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
              ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                D.dartNumber.toEmbedding) ↔
            ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
              ((D.verticals (P.bundleVerticals P.parallelGaps)
                ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                  D.dartNumber.toEmbedding))) ∧
      (∀ d, d ∈ L ↔ d ∉ ((C.cut P).plated D).productDarts
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
            D.dartNumber.toEmbedding)) ∧
      ((((C.cut P).plated D).unglue hW).restrict L hL).table = m.restTable rs ∧
      (m.restTable rs).truncateBoundary =
        (((((C.cut P).plated D).unglue hW).restrict L hL).truncateSeamed hE).table := by
  obtain ⟨W, hW, L, hL, hWmem, hLmem, -, htable⟩ := h.exists_restList hedge hrows hnd hkept
  have hE : ((((C.cut P).plated D).unglue hW).restrict L hL).IsTruncatable
      (openBridge ((((C.cut P).plated D).unglue hW).restrict L hL)) :=
    isTruncatable_openBridge ((isVertexCapped_table _).1 (htable.symm ▸ hcap))
  exact ⟨W, hW, L, hL, hE, hWmem, hLmem, htable, by rw [← htable, table_truncateBoundary hE]⟩

end Pattern.IsCompressedBy

end PatternedComplex

end NormalSurfaces.Knottedness
