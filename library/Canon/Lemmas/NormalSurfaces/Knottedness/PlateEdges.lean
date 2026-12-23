/-
The edges of a plated complex and their lists on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateTable
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate

/-!
# The edges of a plated complex

Along an edge of a plated complex the darts of plates stand for darts of regions at their sides
that are left out, except at the two ends.  So the edges stay short, and lists closed with the
bound of a purge are whole edges.

## Main results

* `PatternedComplex.PlateData.exists_edgeList`: the bound.
* `CodeMaps.IsMapsOf.mem_edgeList_iff`, `CodeMaps.IsMapsOf.mate_code`: the edges on codes.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex.PlateData

variable {C : PatternedComplex} (D : C.PlateData)

/-- The dart of the complex for which a dart of the plated complex stands, at most one. -/
private noncomputable def standsFor (v : Fin (C.plated D).size) : Option (Fin C.size) :=
  match D.dartNumber.symm v with
  | .old d => some d.1
  | .side x => (D.side x.1).map fun d => C.glue (C.next^[x.2] d)
  | .cover _ _ => none

/-- A closed set with all corners is kept by the moves along the edges of the plated complex. -/
private theorem old_mem_plateFlip_iff {U : Finset (Fin C.size)}
    (hUclosed : ∀ d ∈ U, C.flip d ∈ U ∧ C.glue d ∈ U)
    (hcorner : ∀ {x c}, D.IsCorner x c → c ∈ U) (v : D.PlateDart) :
    ((∀ d, D.plateFlip v = .old d → d.1 ∈ U) ↔ ∀ d, v = .old d → d.1 ∈ U) ∧
      ((∀ d, D.plateGlue v = .old d → d.1 ∈ U) ↔ ∀ d, v = .old d → d.1 ∈ U) := by
  let G : D.PlateDart → Prop := fun v => ∀ d, v = .old d → d.1 ∈ U
  revert v
  show ∀ v, (G (D.plateFlip v) ↔ G v) ∧ (G (D.plateGlue v) ↔ G v)
  suffices h : ∀ v, G v → G (D.plateFlip v) ∧ G (D.plateGlue v) from fun v =>
    ⟨⟨fun hv => D.plateFlip_plateFlip v ▸ (h _ hv).1, fun hv => (h _ hv).1⟩,
      fun hv => D.plateGlue_plateGlue v ▸ (h _ hv).2, fun hv => (h _ hv).2⟩
  intro v hv
  rcases v with ⟨d, hd⟩ | x | ⟨i, f⟩
  · have hd' : d ∈ U := hv _ rfl
    refine ⟨fun e he => ?_, ?_⟩
    · cases he
      exact (hUclosed d hd').1
    · by_cases hx : ∃ x, D.IsCorner x d
      · obtain ⟨x, hx⟩ := hx
        rw [D.plateGlue_corner hx]
        exact fun e he => nomatch he
      · rw [D.plateGlue_old hd hx]
        intro e he
        cases he
        exact (hUclosed d hd').2
  · refine ⟨?_, ?_⟩
    · obtain ⟨i, j⟩ := x
      fin_cases j <;> exact fun e he => nomatch he
    · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
      · rw [D.plateGlue_side hc]
        intro e he
        cases he
        exact hcorner hc
      · rwa [D.plateGlue_side_none hn]
  · refine ⟨?_, hv⟩
    cases f <;> exact fun e he => nomatch he

/-- Two darts that stand for the same dart are equal. -/
private theorem standsFor_inj {v w : Fin (C.plated D).size} (hne : standsFor D v ≠ none)
    (e : standsFor D v = standsFor D w) : v = w := by
  have hne' : standsFor D w ≠ none := e ▸ hne
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective v
  obtain ⟨w, rfl⟩ := D.dartNumber.surjective w
  simp only [standsFor, Equiv.symm_apply_apply] at e hne hne'
  refine congrArg D.dartNumber ?_
  have hside : ∀ x : Fin D.sides × Fin 4,
      (D.side x.1).map (fun d => C.glue (C.next^[x.2] d)) ≠ none →
      ∃ c, D.IsCorner x c ∧
        (D.side x.1).map (fun d => C.glue (C.next^[x.2] d)) = some (C.glue c) := fun x hx => by
    cases h0 : D.side x.1 with
    | none => simp [h0] at hx
    | some c => exact ⟨_, ⟨c, h0, rfl⟩, rfl⟩
  have hout : ∀ {x : Fin D.sides × Fin 4} {c}, D.IsCorner x c → C.glue c ∉ D.kept :=
    fun {x c} ⟨d, hd, hc⟩ => hc ▸ D.glue_side_not_mem _ d x.2 hd
  rcases v with d | x | ⟨i, f⟩
  · rcases w with d' | y | ⟨i', f'⟩
    · exact congrArg PlateDart.old (Subtype.ext (Option.some.inj e))
    · obtain ⟨c, hc, hcd⟩ := hside y hne'
      exact absurd (Option.some.inj (e.trans hcd) ▸ d.2) (hout hc)
    · exact absurd rfl hne'
  · obtain ⟨c, hc, hcd⟩ := hside x hne
    rcases w with d' | y | ⟨i', f'⟩
    · exact absurd (Option.some.inj (e.symm.trans hcd) ▸ d'.2) (hout hc)
    · obtain ⟨c', hc', hcd'⟩ := hside y hne'
      obtain rfl : c = c' :=
        C.glue.injective (Option.some.inj (hcd.symm.trans (e.trans hcd')))
      exact congrArg PlateDart.side (hc.unique hc')
    · exact absurd rfl hne'
  · exact absurd rfl hne

open scoped Classical in
/-- Along an edge two darts at most stand for none. -/
private theorem card_standsFor_none_le {u : Fin (C.plated D).size}
    {S : Finset (Fin (C.plated D).size)}
    (hS : ∀ v ∈ S, circleSetoid (C.plated D).flip (C.plated D).glue u v) :
    (S.filter fun v => standsFor D v = none).card ≤ 2 := by
  have hfix : ∀ v ∈ S.filter fun v => standsFor D v = none, (C.plated D).kind v ≠ .glued := by
    intro v hv
    obtain ⟨-, hv⟩ := Finset.mem_filter.1 hv
    obtain ⟨v, rfl⟩ := D.dartNumber.surjective v
    simp only [standsFor, Equiv.symm_apply_apply] at hv
    rw [← PatternedComplex.glue_eq_self_iff, PlateData.plated_glue_apply]
    rcases v with d | x | ⟨i, f⟩
    · simp at hv
    · rw [D.plateGlue_side_none (by simpa using hv)]
    · rfl
  rcases (S.filter fun v => standsFor D v = none).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · simp [h]
  refine (Finset.card_le_card (t := {v, (C.plated D).boundaryMate v}) fun w hw => ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact eq_or_eq_boundaryMate (hfix v hv) (hfix w hw) (Setoid.trans' _ (Setoid.symm' _
    (hS _ (Finset.mem_filter.1 hv).1))
    (hS _ (Finset.mem_filter.1 hw).1))

/-- **An edge of a plated complex is short** when those of the complex are. -/
theorem exists_edgeList {b : ℕ} (hb : ∀ d, ∃ L : List (Fin C.size), L.length ≤ b ∧ d ∈ L ∧
      (∀ x ∈ L, C.flip x ∈ L) ∧ ∀ x ∈ L, C.glue x ∈ L) (u : Fin (C.plated D).size) :
    ∃ L : List (Fin (C.plated D).size), L.length ≤ b * (4 * D.sides + 1) + 2 ∧ u ∈ L ∧
      (∀ x ∈ L, (C.plated D).flip x ∈ L) ∧ ∀ x ∈ L, (C.plated D).glue x ∈ L := by
  classical
  choose E hE hmem hflip hglue using hb
  let S : Finset (Fin (C.plated D).size) :=
    Finset.univ.filter fun v => circleSetoid (C.plated D).flip (C.plated D).glue u v
  refine ⟨S.toList, ?_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Setoid.refl' _ _⟩), fun x hx => ?_, fun x hx => ?_⟩
  rotate_left
  · exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Setoid.trans' _
      (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2 (circleSetoid_left _ _ x)⟩)
  · exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Setoid.trans' _
      (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2 (circleSetoid_right _ _ x)⟩)
  rw [Finset.length_toList]
  -- the darts of `C` that the darts of the edge may stand for
  let start : Finset (Fin C.size) := match D.dartNumber.symm u with
    | .old d => (E d).toFinset
    | _ => ∅
  let U : Finset (Fin C.size) := start ∪ (Finset.univ : Finset (Fin D.sides × Fin 4)).biUnion
    fun x => (D.side x.1).elim ∅ fun d => (E (C.next^[x.2] d)).toFinset
  have hU : U.card ≤ b * (4 * D.sides + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have hs : start.card ≤ b := by
      simp only [start]
      split
      · exact (List.toFinset_card_le _).trans (hE _)
      · simp
    have hc : ((Finset.univ : Finset (Fin D.sides × Fin 4)).biUnion fun x =>
        (D.side x.1).elim ∅ fun d => (E (C.next^[x.2] d)).toFinset).card ≤ D.sides * 4 * b := by
      refine (Finset.card_biUnion_le_card_mul _ _ b fun x _ => ?_).trans (by simp)
      cases D.side x.1 with
      | none => simp
      | some d => exact (List.toFinset_card_le _).trans (hE _)
    have : b * (4 * D.sides + 1) = b + D.sides * 4 * b := by ring
    omega
  have hUclosed : ∀ d ∈ U, C.flip d ∈ U ∧ C.glue d ∈ U := fun d hd => by
    rcases Finset.mem_union.1 hd with hd | hd
    · suffices C.flip d ∈ start ∧ C.glue d ∈ start from
        ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩
      simp only [start] at hd ⊢
      split at hd
      · exact ⟨List.mem_toFinset.2 (hflip _ _ (List.mem_toFinset.1 hd)),
          List.mem_toFinset.2 (hglue _ _ (List.mem_toFinset.1 hd))⟩
      · simp at hd
    · obtain ⟨x, hx, hd⟩ := Finset.mem_biUnion.1 hd
      suffices ∀ e, e = C.flip d ∨ e = C.glue d → e ∈ U from ⟨this _ (.inl rfl), this _ (.inr rfl)⟩
      intro e he
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
      cases hx' : D.side x.1 with
      | none => simp [hx'] at hd
      | some c =>
        simp only [hx', Option.elim_some, List.mem_toFinset] at hd ⊢
        rcases he with rfl | rfl
        exacts [hflip _ _ hd, hglue _ _ hd]
  have hcorner : ∀ {x c}, D.IsCorner x c → c ∈ U := fun {x c} ⟨d, hd, hc⟩ =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, by
      simp [hd, ← hc, hmem]⟩)
  let G : D.PlateDart → Prop := fun v => ∀ d, v = .old d → d.1 ∈ U
  have hG : ∀ v, (G (D.plateFlip v) ↔ G v) ∧ (G (D.plateGlue v) ↔ G v) :=
    old_mem_plateFlip_iff D hUclosed hcorner
  have hGall : ∀ v ∈ S, G (D.dartNumber.symm v) := by
    intro v hv
    have h := circleSetoid_le (r := Setoid.ker fun w => G (D.dartNumber.symm w))
      (fun w => propext (by
        obtain ⟨w, rfl⟩ := D.dartNumber.surjective w
        simp only [PlateData.plated_flip_apply, Equiv.symm_apply_apply]
        exact (hG w).1.symm))
      (fun w => propext (by
        obtain ⟨w, rfl⟩ := D.dartNumber.surjective w
        simp only [PlateData.plated_glue_apply, Equiv.symm_apply_apply]
        exact (hG w).2.symm)) (Finset.mem_filter.1 hv).2
    refine (Iff.of_eq h).1 fun d hd => Finset.mem_union_left _ ?_
    simp [start, hd, hmem]
  -- each dart of the edge but two ends stands for one of these
  have hsome : (S.filter fun v => standsFor D v ≠ none).card ≤ U.card := by
    rw [← Finset.card_image_of_injective U (Option.some_injective _)]
    refine Finset.card_le_card_of_injOn (standsFor D) (fun v hv => ?_) fun v hv w hw e => ?_
    · obtain ⟨hv, hne⟩ := Finset.mem_filter.1 hv
      rw [Finset.mem_coe, Finset.mem_image]
      have hg := hGall v hv
      obtain ⟨v, rfl⟩ := D.dartNumber.surjective v
      simp only [standsFor, Equiv.symm_apply_apply] at hne hg ⊢
      rcases v with d | x | ⟨i, f⟩
      · exact ⟨_, hg d rfl, rfl⟩
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h0 : D.side x.1 = none =>
          hne (by simp [h0])
        exact ⟨_, (hUclosed _ (hcorner ⟨c, hc, rfl⟩)).2, by simp [hc]⟩
      · exact absurd rfl hne
    · exact standsFor_inj D (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2 e
  have hnone := card_standsFor_none_le D (S := S) (u := u)
    fun v hv => (Finset.mem_filter.1 hv).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => standsFor D v = none)
  simp only [ne_eq] at hsome
  omega

end PatternedComplex.PlateData

namespace CodeMaps.IsMapsOf

variable {α : Type*} [DecidableEq α] {M : CodeMaps α} {C : PatternedComplex}
variable {code : Fin C.size → α} (h : M.IsMapsOf C code) {bound : ℕ} {d : Fin C.size}
variable (hd : ∃ L : List (Fin C.size), L.length ≤ bound ∧ d ∈ L ∧
    (∀ x ∈ L, C.flip x ∈ L) ∧ ∀ x ∈ L, C.glue x ∈ L)
include h hd

/-- **The list of an edge on codes** consists of the codes of its darts. -/
theorem mem_edgeList_iff {a : α} :
    a ∈ M.edgeList bound (code d) ↔ ∃ x, circleSetoid C.flip C.glue d x ∧ code x = a := by
  obtain ⟨L, hlen, hdL, hf, hg⟩ := hd
  let succs : α → List α := fun x => [M.flip x, M.glue x]
  have hreach : ∀ a, IsReached succs [code d] a →
      ∃ x, (x ∈ L ∧ circleSetoid C.flip C.glue d x) ∧ code x = a := by
    rintro a ⟨b, hb, hr⟩
    obtain rfl := List.mem_singleton.1 hb
    induction hr with
    | refl => exact ⟨d, ⟨hdL, Setoid.refl' _ _⟩, rfl⟩
    | tail _ hs ih =>
      obtain ⟨x, ⟨hx, hdx⟩, rfl⟩ := ih
      simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, ⟨hf x hx, Setoid.trans' _ hdx (circleSetoid_left _ _ x)⟩, (h.flip x).symm⟩
      · exact ⟨_, ⟨hg x hx, Setoid.trans' _ hdx (circleSetoid_right _ _ x)⟩, (h.glue x).symm⟩
  have hclosed : isClosedUnder succs (closeList succs bound [code d]) = true :=
    isClosedUnder_closeList fun T hT hTr => by
      refine (List.Nodup.subperm (l₂ := L.map code) hT fun a ha => ?_).length_le.trans
        ((List.length_map code).le.trans hlen)
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hreach a (hTr a ha)
      exact List.mem_map_of_mem hx
  refine (mem_closeList_iff hclosed).trans ⟨fun ha => ?_, ?_⟩
  · obtain ⟨x, ⟨-, hx⟩, e⟩ := hreach a ha
    exact ⟨x, hx, e⟩
  rintro ⟨x, hx, rfl⟩
  have hstep : ∀ y, IsReached succs [code d] (code y) →
      IsReached succs [code d] (code (C.flip y)) ∧ IsReached succs [code d] (code (C.glue y)) :=
    fun y ⟨a, ha, hr⟩ => ⟨⟨a, ha, hr.tail (by simp [succs, h.flip])⟩,
      ⟨a, ha, hr.tail (by simp [succs, h.glue])⟩⟩
  have := circleSetoid_le (r := Setoid.ker fun y => IsReached succs [code d] (code y))
    (fun y => propext ⟨fun hy => (hstep y hy).1, fun hy => C.flip_flip y ▸ (hstep _ hy).1⟩)
    (fun y => propext ⟨fun hy => (hstep y hy).2, fun hy => C.glue_glue y ▸ (hstep _ hy).2⟩) hx
  exact (Iff.of_eq this).1 ⟨code d, List.mem_singleton_self _, .refl⟩

/-- **The other lake at an edge on codes** is the other dart in the boundary. -/
theorem mate_code (hk : C.kind d ≠ .glued) :
    M.mate bound (code d) = code (C.boundaryMate d) := by
  have hzero : ∀ k : RegionKind, k.code = 0 ↔ k = .glued := fun k => by cases k <;> decide
  unfold CodeMaps.mate
  set l := (M.edgeList bound (code d)).filter fun x => !decide (x = code d) &&
    !decide (M.kind x = 0)
  have hl : ∀ a, a ∈ l ↔ a = code (C.boundaryMate d) := by
    intro a
    simp only [l, List.mem_filter, h.mem_edgeList_iff hd, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne, hkx⟩
      rw [h.kind, hzero] at hkx
      rcases PatternedComplex.eq_or_eq_boundaryMate hk hkx hx with rfl | rfl
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      refine ⟨⟨_, PatternedComplex.circleSetoid_boundaryMate d, rfl⟩,
        fun e => PatternedComplex.boundaryMate_ne hk (h.injective e), ?_⟩
      rw [h.kind, hzero]
      exact PatternedComplex.kind_boundaryMate_ne hk
  cases hcases : l with
  | nil => exact absurd ((hl _).2 rfl) (by simp [hcases])
  | cons a t => exact (hl a).1 (by simp [hcases])

end CodeMaps.IsMapsOf

end NormalSurfaces.Knottedness
