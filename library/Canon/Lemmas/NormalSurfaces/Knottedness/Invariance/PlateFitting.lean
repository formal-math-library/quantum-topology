/-
The plates of a purge fit into the cells that receive them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate

/-!
# The plates of a purge fit

A group that is collapsed looks like a plate from outside: beyond an end of its chain lie lakes,
the chain goes on through glued regions, and where the plate turns into a lake the seam is marked,
in a cap as the faces are those of a plate, in a product as its ends are full. The gluing carries
this to the cells that receive the plate, so the purge meets the hypothesis of the invariants.

## Main results

* `exists_block_plateRows`: a row of listed plates is in the block of its plate.
* `PlateData.IsPlateOf.exists_block`: the sides next to a side in its block.
* `PlateData.IsPlateOf.succ_ne`: no side follows itself when plates have two sides at least.
* `PatternedComplex.IsCollapseList.isFitting`: the plates of the collapsed groups fit.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- A row of listed plates is in the block of one plate, whose rows follow one another. -/
theorem exists_block_plateRows {α : Type*} :
    ∀ (ps : List (List α × ℕ)) (start i : ℕ), i < (plateRows start ps).length →
      ∃ p ∈ ps, ∃ off m, m < p.1.length + p.2 ∧ i = off + m ∧ ∀ k < p.1.length + p.2,
        (plateRows start ps)[off + k]? = some (p.1[k]?, start + off + (k + 1) % (p.1.length + p.2),
          decide (p.2 = 2) && decide (k = p.1.length))
  | [], _, _, h => absurd h (by simp [plateRows])
  | r :: rs, start, i, h => by
    have hlen : (capRows start r.1 r.2).length = r.1.length + r.2 := by simp [capRows]
    by_cases hi : i < r.1.length + r.2
    · refine ⟨r, List.mem_cons_self, 0, i, hi, (Nat.zero_add i).symm, fun k hk => ?_⟩
      rw [Nat.zero_add, plateRows, List.getElem?_append_left (by omega)]
      simp [capRows, hk]
    · rw [plateRows, List.length_append, hlen] at h
      obtain ⟨p, hp, off, m, hm, he, hrow⟩ := exists_block_plateRows rs
        (start + (r.1.length + r.2)) (i - (r.1.length + r.2)) (by omega)
      refine ⟨p, List.mem_cons_of_mem _ hp, r.1.length + r.2 + off, m, hm, by omega, fun k hk => ?_⟩
      rw [plateRows, List.getElem?_append_right (by omega), hlen,
        show r.1.length + r.2 + off + k - (r.1.length + r.2) = off + k by omega, hrow k hk]
      simp [Nat.add_assoc]

namespace PatternedComplex

variable {C : PatternedComplex}

/-- A side of listed plates is in the block of one of them, with the sides next to it. -/
theorem PlateData.IsPlateOf.exists_block {D : C.PlateData} {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates) (i : Fin D.sides) :
    ∃ p ∈ plates, ∃ m, m < p.1.length + p.2 ∧ D.side i = p.1[m]? ∧
      D.side (D.succ i) = p.1[(m + 1) % (p.1.length + p.2)]? ∧
      D.side (D.succ.symm i) = p.1[(m + (p.1.length + p.2) - 1) % (p.1.length + p.2)]? ∧
      (2 ≤ p.1.length + p.2 → D.succ i ≠ i) := by
  have hi : i.1 < (plateRows 0 plates).length := by simp [← h.rows_eq]
  obtain ⟨p, hp, off, m, hm, he, hrow⟩ := exists_block_plateRows plates 0 i.1 hi
  set n := p.1.length + p.2
  have key : ∀ k < n, ∃ j : Fin D.sides,
      j.1 = off + k ∧ D.side j = p.1[k]? ∧ (D.succ j).1 = off + (k + 1) % n := by
    intro k hk
    have e := hrow k hk
    rw [← h.rows_eq, List.getElem?_ofFn] at e
    split_ifs at e with hj
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at e
    exact ⟨⟨off + k, hj⟩, rfl, e.1, e.2.1⟩
  obtain ⟨j, hj, hside, hsucc⟩ := key m hm
  obtain rfl : j = i := Fin.ext (hj.trans he.symm)
  refine ⟨p, hp, m, hm, hside, ?_, ?_, fun hn e => ?_⟩
  · obtain ⟨l, hl, hs, -⟩ := key ((m + 1) % n) (Nat.mod_lt _ (by omega))
    rw [show D.succ j = l from Fin.ext (hsucc.trans hl.symm), hs]
  · obtain ⟨l, hl, hs, hl'⟩ := key ((m + n - 1) % n) (Nat.mod_lt _ (by omega))
    have hwrap : ((m + n - 1) % n + 1) % n = m := by
      rw [Nat.mod_add_mod, show m + n - 1 + 1 = m + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm]
    rw [hwrap] at hl'
    rw [show D.succ.symm j = l from D.succ.symm_apply_eq.2 (Fin.ext (hj.trans hl'.symm)), hs]
  · rw [e, hj] at hsucc
    rcases Nat.lt_or_ge (m + 1) n with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at hsucc
      omega
    · rw [show m + 1 = n by omega, Nat.mod_self] at hsucc
      omega

/-- No side follows itself when every plate has two sides at least. -/
theorem PlateData.IsPlateOf.succ_ne {D : C.PlateData} {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates)
    (hn : ∀ p ∈ plates, 2 ≤ p.1.length + p.2) (i : Fin D.sides) : D.succ i ≠ i := by
  obtain ⟨p, hp, m, -, -, -, -, hne⟩ := h.exists_block i
  exact hne (hn p hp)

/-- A glued dart whose edge reaches a lake has a lake beyond it in its own cell. -/
theorem HasSteadyBridges.kind_flip_of_lake (hs : C.HasSteadyBridges) {x y : Fin C.size}
    (hx : C.kind x = .glued) (hy : C.kind y = .lake) (h : circleSetoid C.flip C.glue x y) :
    C.kind (C.flip x) = .lake := by
  by_cases hf : C.kind (C.flip x) = .glued
  · have hle := circleSetoid_le
      (r := Setoid.ker fun z => C.kind z = .glued ∧ C.kind (C.flip z) = .glued)
      (fun z => propext (by
        show C.kind z = .glued ∧ _ ↔
          C.kind (C.flip z) = .glued ∧ C.kind (C.flip (C.flip z)) = .glued
        rw [C.flip_flip]
        exact and_comm))
      (fun z => propext (by
        show C.kind z = .glued ∧ _ ↔
          C.kind (C.glue z) = .glued ∧ C.kind (C.flip (C.glue z)) = .glued
        rw [C.kind_glue]
        exact and_congr_right fun hz => by rw [hs z hz])) h
    have hy' := (iff_of_eq hle).1 ⟨hx, hf⟩
    have hy₁ : C.kind y = .glued := hy'.1
    rw [hy] at hy₁
    cases hy₁
  · have hsame : circleSetoid C.flip C.glue (C.flip x) y :=
      Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left C.flip C.glue x)) h
    rcases eq_or_eq_boundaryMate hf (by simp [hy]) hsame with rfl | rfl
    · exact hy
    · rw [hs.boundaryMate_eq_flip_glue_flip hf (by rwa [C.flip_flip]), C.flip_flip, hs x hx] at hy
      exact hy

section Group

variable {Q : Finset (Fin C.size)} {hQ : C.IsUngluable Q} {D : (C.unglue hQ).PlateData}
  {x : Fin C.size}

/-- The dart before one along its rim is kept with it. -/
theorem PlateData.flip_rot_rot_mem (hx : x ∈ D.kept) : C.flip (C.rot (C.rot x)) ∈ D.kept :=
  D.flip_mem _ (D.rot_mem _ (D.rot_mem _ hx))

/-- A lake of the group off the unglued regions is a lake among the plates. -/
theorem plateKind_old_of_lake (hx : x ∈ D.kept) (hk : C.kind x = .lake) :
    D.plateKind (.old ⟨x, hx⟩) = .lake := by
  show (C.unglue hQ).kind x = .lake
  rw [kind_unglue_of_not_mem hQ fun h => by simp [hQ.kind x h] at hk, hk]

/-- An unglued dart is a lake among the plates. -/
theorem plateKind_old_of_mem (hx : x ∈ D.kept) (hxQ : x ∈ Q) :
    D.plateKind (.old ⟨x, hx⟩) = .lake :=
  kind_unglue_of_mem hQ hxQ

/-- Where an unglued dart is marked among the plates a lake lies beyond it. -/
theorem kind_flip_of_mark_plated (hs : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hx : x ∈ D.kept) (hxQ : x ∈ Q)
    (h : ((C.unglue hQ).plated D).mark (D.dartNumber (.old ⟨x, hx⟩)) = true) :
    C.kind (C.flip x) = .lake := by
  rw [PlateData.plated_mark_apply] at h
  rcases (mark_unglue hQ x).1 h with h' | ⟨a, b, -, hb, -, -, hbk⟩
  · exact absurd (hQ.kind x hxQ) (by simp [(hm x h').1])
  · refine hs.kind_flip_of_lake (hQ.kind x hxQ) hbk ?_
    refine (circleSetoid_le (r := circleSetoid C.flip C.glue) (fun z => circleSetoid_left _ _ z)
      (fun z => ?_)) hb
    rw [IsUngluable.keptGlue_apply]
    split_ifs
    · exact Setoid.refl' _ z
    · exact circleSetoid_right _ _ z

/-- An unmarked unglued dart with a lake as its mate among the plates has a glued region beyond
it. -/
theorem kind_flip_of_mark_false_plated (hx : x ∈ D.kept) (hxQ : x ∈ Q)
    (h : ((C.unglue hQ).plated D).mark (D.dartNumber (.old ⟨x, hx⟩)) = false)
    (hmate : ((C.unglue hQ).plated D).kind
      (((C.unglue hQ).plated D).boundaryMate (D.dartNumber (.old ⟨x, hx⟩))) = .lake) :
    C.kind (C.flip x) = .glued := by
  cases hk : C.kind (C.flip x) with
  | glued => rfl
  | lake =>
    rw [PlateData.plated_mark_apply] at h
    have : (C.unglue hQ).mark x = true :=
      (mark_unglue hQ x).2 (.inr ⟨x, C.flip x, Setoid.refl' _ _, circleSetoid_left _ _ x, hxQ,
        fun e => by simp [hQ.kind _ e] at hk, hk⟩)
    have h' : (C.unglue hQ).mark x = false := h
    rw [this] at h'
    cases h'
  | cap =>
    have hf : ((C.unglue hQ).plated D).kind
        (((C.unglue hQ).plated D).flip (D.dartNumber (.old ⟨x, hx⟩))) = .cap := by
      rw [PlateData.plated_flip_apply, PlateData.plated_kind_apply]
      refine (kind_unglue_of_not_mem hQ (d := C.flip x) fun e => ?_).trans hk
      have := hQ.kind _ e
      rw [hk] at this
      cases this
    rw [boundaryMate_eq_flip (by rw [PlateData.plated_kind_apply, plateKind_old_of_mem hx hxQ]
                                 exact nofun) (by rw [hf]; exact nofun), hf] at hmate
    cases hmate

/-- The seam between two lakes at a corner of an unglued dart keeps its mark among the plates. -/
theorem mark_of_mark_plated (hx : x ∈ D.kept) (h₁ : C.kind (C.rot x) = .lake)
    (h₂ : C.kind (C.rot (C.rot x)) = .lake)
    (h : ((C.unglue hQ).plated D).mark (D.dartNumber (.old ⟨C.rot x, D.rot_mem _ hx⟩)) = true) :
    C.mark (C.rot x) = true := by
  rw [PlateData.plated_mark_apply] at h
  rcases (mark_unglue hQ _).1 h with h' | ⟨a, b, ha, -, haQ, -, -⟩
  · exact h'
  · have hnot : ∀ z, C.kind z = .lake → hQ.keptGlue z = z := fun z hz =>
      (hQ.keptGlue_eq_self_iff z).2 (.inr (by simp [hz]))
    have hle := circleSetoid_le
      (r := Setoid.ker fun z => z = C.rot x ∨ z = C.flip (C.rot x))
      (fun z => propext ⟨fun e => by rcases e with rfl | rfl <;> simp [C.flip_flip],
        fun e => by
          rcases e with e | e
          · exact Or.inr (C.flip.injective (by rw [C.flip_flip]; exact e))
          · exact Or.inl (C.flip.injective e)⟩)
      (fun z => propext ⟨fun e => by
          rcases e with rfl | rfl
          · simp [hnot _ h₁]
          · simp [hnot _ (by rw [← kind_rot, h₂] : C.kind (C.flip (C.rot x)) = .lake)],
        fun e => by
          rcases e with e | e
          · exact Or.inl (hQ.keptGlue.injective (e.trans (hnot _ h₁).symm))
          · exact Or.inr (hQ.keptGlue.injective (e.trans
              (hnot _ (by rw [← kind_rot, h₂] : C.kind (C.flip (C.rot x)) = .lake)).symm))⟩) ha
    rcases (iff_of_eq hle).1 (Or.inl rfl) with rfl | rfl
    · simp [hQ.kind _ haQ] at h₁
    · have := hQ.kind _ haQ
      rw [← kind_rot, h₂] at this
      cases this

/-- The corner of an unglued dart between two lakes, in a product: its seam is marked. -/
theorem mark_seam_of_product {V : Finset (Fin C.size)} {S : Finset (Fin C.size)}
    (hV : C.IsProductSet V) (hx : x ∈ D.kept) (hxQ : x ∈ Q)
    (h₁ : C.kind (C.rot x) = .lake) (h₂ : C.kind (C.rot (C.rot x)) = .lake)
    (hP : ((C.unglue hQ).plated D).IsProductSet
      ((D.verticals V S).map D.dartNumber.toEmbedding))
    (hall : ∀ u, u ∈ ((C.unglue hQ).plated D).productDarts
      ((D.verticals V S).map D.dartNumber.toEmbedding))
    (hfull : ((C.unglue hQ).plated D).HasFullEnds
      ((D.verticals V S).map D.dartNumber.toEmbedding)) :
    C.mark (C.rot x) = true := by
  refine mark_of_mark_plated hx h₁ h₂ ?_
  set Z := (C.unglue hQ).plated D
  set N := D.dartNumber
  set W := (D.verticals V S).map N.toEmbedding with hW
  have hold : ∀ (y : Fin C.size) (hy : y ∈ D.kept), N (.old ⟨y, hy⟩) ∈ W ↔ y ∈ V := by
    intro y hy
    simp [hW, PlateData.verticals]
    rfl
  have hrot : ∀ (y : Fin C.size) (hy : y ∈ D.kept),
      Z.rot (N (.old ⟨y, hy⟩)) = N (.old ⟨C.rot y, D.rot_mem _ hy⟩) := by
    intro y hy
    rw [PlateData.plated_rot_apply]
    refine congrArg N (congrArg PlateData.PlateDart.old (Subtype.ext ?_))
    show C.rot (C.flip (C.flip y)) = C.rot y
    rw [C.flip_flip]
  have hflip : ∀ (y : Fin C.size) (hy : y ∈ D.kept),
      Z.flip (N (.old ⟨y, hy⟩)) = N (.old ⟨C.flip y, D.flip_mem _ hy⟩) := fun y hy => by
    rw [PlateData.plated_flip_apply]
    rfl
  have hy : C.rot (C.rot x) ∈ D.kept := D.rot_mem _ (D.rot_mem _ hx)
  have hcast : ∀ {a b : Fin C.size} (_ : a = b) (ha : a ∈ D.kept) (hb : b ∈ D.kept),
      N (.old ⟨a, ha⟩) = N (.old ⟨b, hb⟩) := by
    rintro a _ rfl ha hb
    rfl
  have hnot : C.rot x ∉ V := fun h => by
    have := hV.kind_end _ (hV.flip_mem _ h)
    rw [next_flip, kind_flip_rot_rot, hQ.kind x hxQ] at this
    cases this
  have hcases : x ∈ V ∨ C.rot (C.rot x) ∈ V := by
    have hu := hall (N (.old ⟨x, hx⟩))
    simp only [productDarts, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with (h | ⟨v, hv, e⟩) | ⟨v, hv, e⟩
    · exact Or.inl ((hold x hx).1 h)
    · obtain rfl : v = N (.old ⟨C.rot (C.rot x), hy⟩) := Z.rot.injective
        (e.trans ((hcast (C.rot_rot_rot x).symm _ _).trans (hrot _ hy).symm))
      exact Or.inr ((hold _ hy).1 hv)
    · obtain rfl : v = N (.old ⟨C.rot x, D.rot_mem _ hx⟩) := Z.rot.injective <| Z.rot.injective
        (e.trans ((hcast (C.rot_rot_rot x).symm _ _).trans
          ((congrArg Z.rot (hrot _ (D.rot_mem _ hx))).trans (hrot _ hy)).symm))
      exact absurd ((hold _ _).1 hv) hnot
  rcases hcases with h | h
  · have hf : Z.flip (N (.old ⟨x, hx⟩)) ∈ W := by
      rw [hflip]
      exact (hold _ _).2 (hV.flip_mem x h)
    have hk : Z.kind (Z.flip (N (.old ⟨x, hx⟩))) = .lake := by
      rw [hflip, PlateData.plated_kind_apply]
      exact plateKind_old_of_lake _ (by rw [← kind_rot, h₁])
    have := hfull _ hf
    rw [next_flip, hk] at this
    exact (congrArg Z.mark (hrot x hx)).symm.trans (this.trans (by simp))
  · set v := N (.old ⟨C.rot (C.rot x), hy⟩) with hv
    have hvW : v ∈ W := (hold _ hy).2 h
    have hw := hP.next_next_mem v hvW
    have hkv : Z.kind v = .lake := by
      rw [hv, PlateData.plated_kind_apply]
      exact plateKind_old_of_lake _ h₂
    have hkw : Z.kind (Z.next (Z.next v)) = .lake := by
      rw [next_apply, Z.kind_next, next_apply, Z.kind_next, hkv]
    have hb : Z.next (Z.next (Z.next v)) =
        Z.flip (N (.old ⟨C.rot x, D.rot_mem _ hx⟩)) := Z.next.injective <| by
      rw [hP.rim v hvW, next_flip]
      exact (hrot _ (D.rot_mem _ hx)).symm
    have := hfull _ hw
    rw [hb, hkw, Z.mark_flip] at this
    simpa using this

/-- The corner of an unglued dart between two lakes: the seam is marked unless the lakes beyond
the two edges at the corner are in one face. -/
theorem mark_seam_of_faces (hx : x ∈ D.kept) (hxQ : x ∈ Q) (h₁ : C.kind (C.rot x) = .lake)
    (h₂ : C.kind (C.rot (C.rot x)) = .lake)
    (h : ¬ ((C.unglue hQ).plated D).faceSetoid
      (((C.unglue hQ).plated D).boundaryMate (D.dartNumber (.old ⟨x, hx⟩)))
      (((C.unglue hQ).plated D).boundaryMate
        (D.dartNumber (.old ⟨C.flip (C.rot (C.rot x)), D.flip_rot_rot_mem hx⟩)))) :
    C.mark (C.rot x) = true := by
  refine mark_of_mark_plated hx h₁ h₂ ?_
  set Z := (C.unglue hQ).plated D
  set N := D.dartNumber
  set e := N (.old ⟨C.rot x, D.rot_mem _ hx⟩)
  set y := N (.old ⟨C.flip (C.rot (C.rot x)), D.flip_rot_rot_mem hx⟩)
  cases hm : Z.mark e with
  | true => rfl
  | false =>
    refine absurd ?_ h
    have hflip : ∀ (z : Fin C.size) (hz : z ∈ D.kept),
        Z.flip (N (.old ⟨z, hz⟩)) = N (.old ⟨C.flip z, D.flip_mem _ hz⟩) := fun z hz => by
      rw [PlateData.plated_flip_apply]
      rfl
    have hrot : ∀ (z : Fin C.size) (hz : z ∈ D.kept),
        Z.rot (N (.old ⟨z, hz⟩)) = N (.old ⟨C.rot z, D.rot_mem _ hz⟩) := by
      intro z hz
      rw [PlateData.plated_rot_apply]
      refine congrArg N (congrArg PlateData.PlateDart.old (Subtype.ext ?_))
      show C.rot (C.flip (C.flip z)) = C.rot z
      rw [C.flip_flip]
    have hkx : Z.kind (N (.old ⟨x, hx⟩)) = .lake := by
      rw [PlateData.plated_kind_apply, plateKind_old_of_mem hx hxQ]
    have hkfx : Z.kind (Z.flip (N (.old ⟨x, hx⟩))) = .lake := by
      rw [hflip, PlateData.plated_kind_apply]
      exact plateKind_old_of_lake _ (by rw [← kind_rot, h₁])
    have hyQ : C.flip (C.rot (C.rot x)) ∈ Q :=
      (hQ.next_mem_iff _).1 (by rw [next_flip_rot_rot]; exact hxQ)
    have hky : Z.kind y = .lake := by
      rw [PlateData.plated_kind_apply, plateKind_old_of_mem _ hyQ]
    have hyf : Z.flip y = N (.old ⟨C.rot (C.rot x), D.rot_mem _ (D.rot_mem _ hx)⟩) := by
      rw [hflip]
      simp [C.flip_flip]
    have hkfy : Z.kind (Z.flip y) = .lake := by
      rw [hyf, PlateData.plated_kind_apply]
      exact plateKind_old_of_lake _ h₂
    have hke : Z.kind e = .lake := by
      rw [PlateData.plated_kind_apply]
      exact plateKind_old_of_lake _ h₁
    have hkfe : Z.kind (Z.flip e) = .lake := by
      rw [← kind_rot]
      exact (congrArg Z.kind (hrot _ (D.rot_mem _ hx))).trans
        ((PlateData.plated_kind_apply _).trans (plateKind_old_of_lake _ h₂))
    have hng : ∀ {z}, Z.kind z = .lake → Z.kind z ≠ .glued := fun h e => by
      rw [h] at e
      cases e
    rw [boundaryMate_eq_flip (hng hkx) (hng hkfx), boundaryMate_eq_flip (hng hky) (hng hkfy)]
    have hne : Z.next (Z.flip (N (.old ⟨x, hx⟩))) = e := by
      rw [next_flip]
      exact hrot x hx
    have hnf : Z.next (Z.flip e) = Z.flip y := by
      rw [next_flip, hyf]
      exact hrot _ (D.rot_mem _ hx)
    refine Setoid.trans' _ (Relation.EqvGen.rel _ e ⟨hkfx, hke, .inl hne.symm⟩)
      (Setoid.trans' _ (Relation.EqvGen.rel _ (Z.flip e) ⟨hke, hkfe, .inr ⟨hm, ?_⟩⟩)
        (Relation.EqvGen.rel _ _ ⟨hkfe, hkfy, .inl hnf.symm⟩))
    rw [boundaryMate_eq_flip (hng hke) (hng hkfe)]

/-- The next dart of an old one along its rim among the plates. -/
theorem plated_next_old (hx : x ∈ D.kept) :
    ((C.unglue hQ).plated D).next (D.dartNumber (.old ⟨x, hx⟩)) =
      D.dartNumber (.old ⟨C.next x, D.next_mem hx⟩) :=
  PlateData.plated_next_apply _

/-- Two steps on from an old dart along its rim among the plates. -/
theorem plated_next_next_old (hx : x ∈ D.kept) :
    ((C.unglue hQ).plated D).next
        (((C.unglue hQ).plated D).next (D.dartNumber (.old ⟨x, hx⟩))) =
      D.dartNumber (.old ⟨C.next (C.next x), D.next_mem (D.next_mem hx)⟩) :=
  (congrArg ((C.unglue hQ).plated D).next (plated_next_old hx)).trans (plated_next_old _)

/-- Three steps on from an old dart along its rim among the plates. -/
theorem plated_next_next_next_old (hx : x ∈ D.kept) :
    ((C.unglue hQ).plated D).next (((C.unglue hQ).plated D).next
        (((C.unglue hQ).plated D).next (D.dartNumber (.old ⟨x, hx⟩)))) =
      D.dartNumber (.old ⟨C.next (C.next (C.next x)), D.next_mem (D.next_mem (D.next_mem hx))⟩) :=
  (congrArg ((C.unglue hQ).plated D).next (plated_next_next_old hx)).trans (plated_next_old _)

/-- In a cap the seams are marked where the plate turns into a lake after its last region. -/
theorem mark_seams_last_of_cap {out : List (Fin ((C.unglue hQ).plated D).size)} {lakes : Fin 3}
    (hcap : ((C.unglue hQ).plated D).IsCap out lakes) (hl : lakes ≠ 0) {a z : Fin C.size}
    (ha : a ∈ D.kept) (hz : z ∈ D.kept)
    (hhead : out.head? = some (D.dartNumber (.old ⟨a, ha⟩)))
    (hlast : out.getLast? = some (D.dartNumber (.old ⟨z, hz⟩)))
    (hzQ : z ∈ Q) (hzQ₃ : C.next (C.next (C.next z)) ∈ Q)
    (hrim : C.next (C.next (C.next (C.next z))) = z) (hlake₀ : C.kind (C.flip z) = .lake)
    (hlake₂ : C.kind (C.flip (C.next (C.next z))) = .lake)
    (hlake₃ : C.kind (C.flip (C.next (C.next (C.next z)))) = .lake) :
    C.mark (C.rot z) = true ∧ C.mark (C.rot (C.next (C.next (C.next z)))) = true := by
  obtain ⟨hne, -, hone⟩ := hcap.faces _ hhead _ hlast
  have hE := hcap.ends _ hhead _ (List.mem_of_getLast? hlast)
  simp only [capFaces] at hne hone hE
  simp only [plated_next_next_next_old] at hne hone
  simp only [plated_next_next_old] at hne hone hE
  simp only [plated_next_old] at hne hone
  have hrot₀ : C.kind (C.rot (C.rot z)) = .lake := by
    conv_lhs => rw [← hrim, next_apply, C.rot_rot_rot]
    exact hlake₃
  have hrot₃ : C.kind (C.rot (C.rot (C.next (C.next (C.next z))))) = .lake := by
    rw [next_apply, C.rot_rot_rot]
    exact hlake₂
  have hsep : ¬ ((C.unglue hQ).plated D).faceSetoid
        (((C.unglue hQ).plated D).boundaryMate (D.dartNumber (.old ⟨a, ha⟩)))
        (((C.unglue hQ).plated D).boundaryMate
          (D.dartNumber (.old ⟨C.next (C.next (C.next z)),
          D.next_mem (D.next_mem (D.next_mem hz))⟩))) ∧
      ¬ ((C.unglue hQ).plated D).faceSetoid (((C.unglue hQ).plated D).boundaryMate
        (D.dartNumber (.old ⟨C.next (C.next a),
          D.next_mem (D.next_mem ha)⟩)))
        (((C.unglue hQ).plated D).boundaryMate
          (D.dartNumber (.old ⟨C.next (C.next (C.next z)),
          D.next_mem (D.next_mem (D.next_mem hz))⟩))) := by
    rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with e | e <;>
      simp only [e, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val, List.cons_append, List.nil_append,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hne
    · obtain ⟨-, ⟨-, h₁⟩, h₂, -⟩ := hne
      exact ⟨fun hf => h₁ (Setoid.trans' _ hf (Setoid.symm' _ (hone e))),
        fun hf => h₂ (Setoid.trans' _ hf (Setoid.symm' _ (hone e)))⟩
    · obtain ⟨-, ⟨-, -, h₁⟩, ⟨-, h₂⟩, -⟩ := hne
      exact ⟨h₁, h₂⟩
  refine ⟨mark_seam_of_faces hz hzQ ((kind_rot _).trans hlake₀) hrot₀ fun hf => ?_,
    mark_seam_of_faces (D := D) (D.next_mem (D.next_mem (D.next_mem hz))) hzQ₃
      ((kind_rot _).trans hlake₃) hrot₃ fun hf => ?_⟩
  · refine hsep.1 (Setoid.trans' _ hE.1 ?_)
    convert hf using 6
    exact Subtype.ext (C.next.injective (hrim.trans (next_flip_rot_rot _).symm))
  · refine hsep.2 (Setoid.trans' _ hE.2 (Setoid.symm' _ ?_))
    convert hf using 6
    exact Subtype.ext (C.next.injective (next_flip_rot_rot _).symm)

/-- In a cap the seams are marked where the plate turns into a lake before its first region. -/
theorem mark_seams_first_of_cap {out : List (Fin ((C.unglue hQ).plated D).size)} {lakes : Fin 3}
    (hcap : ((C.unglue hQ).plated D).IsCap out lakes) (hl : lakes ≠ 0) {a z : Fin C.size}
    (ha : a ∈ D.kept) (hz : z ∈ D.kept)
    (hhead : out.head? = some (D.dartNumber (.old ⟨a, ha⟩)))
    (hlast : out.getLast? = some (D.dartNumber (.old ⟨z, hz⟩)))
    (haQ₁ : C.next a ∈ Q) (haQ₂ : C.next (C.next a) ∈ Q) (hlake₀ : C.kind (C.flip a) = .lake)
    (hlake₁ : C.kind (C.flip (C.next a)) = .lake)
    (hlake₂ : C.kind (C.flip (C.next (C.next a))) = .lake) :
    C.mark (C.rot (C.next a)) = true ∧ C.mark (C.rot (C.next (C.next a))) = true := by
  obtain ⟨hne, -, -⟩ := hcap.faces _ hhead _ hlast
  simp only [capFaces, plated_next_next_next_old] at hne
  simp only [plated_next_next_old] at hne
  simp only [plated_next_old] at hne
  have hrot₁ : C.kind (C.rot (C.rot (C.next a))) = .lake := by
    rw [next_apply, C.rot_rot_rot]
    exact hlake₀
  have hrot₂ : C.kind (C.rot (C.rot (C.next (C.next a)))) = .lake := by
    rw [next_apply, C.rot_rot_rot]
    exact hlake₁
  have hsep : ¬ ((C.unglue hQ).plated D).faceSetoid
        (((C.unglue hQ).plated D).boundaryMate (D.dartNumber (.old ⟨a, ha⟩)))
        (((C.unglue hQ).plated D).boundaryMate
          (D.dartNumber (.old ⟨C.next a, D.next_mem ha⟩))) ∧
      ¬ ((C.unglue hQ).plated D).faceSetoid (((C.unglue hQ).plated D).boundaryMate
        (D.dartNumber (.old ⟨C.next (C.next a),
          D.next_mem (D.next_mem ha)⟩)))
        (((C.unglue hQ).plated D).boundaryMate
          (D.dartNumber (.old ⟨C.next a, D.next_mem ha⟩))) := by
    rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with e | e <;>
      simp only [e, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val, List.cons_append, List.nil_append,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hne
    · exact ⟨hne.2.1.2, hne.2.2.1⟩
    · exact ⟨hne.2.1.2.1, hne.2.2.1.1⟩
  refine ⟨mark_seam_of_faces (D := D) (D.next_mem ha) haQ₁ ((kind_rot _).trans hlake₁) hrot₁
      fun hf => ?_,
    mark_seam_of_faces (D := D) (D.next_mem (D.next_mem ha)) haQ₂
      ((kind_rot _).trans hlake₂) hrot₂ fun hf => ?_⟩
  · refine hsep.1 (Setoid.symm' _ ?_)
    convert hf using 6
    exact Subtype.ext (C.next.injective (next_flip_rot_rot _).symm)
  · refine hsep.2 ?_
    convert hf using 6
    exact Subtype.ext (C.next.injective (next_flip_rot_rot _).symm)

/-- Two unmarked mates in the group are beside glued regions. -/
theorem kind_flip_of_boundaryMate {p q : Fin C.size} {hp : p ∈ D.kept} {hq : q ∈ D.kept}
    (hpQ : p ∈ Q) (hqQ : q ∈ Q)
    (hmq : ((C.unglue hQ).plated D).mark (D.dartNumber (.old ⟨q, hq⟩)) = false)
    (hmate : ((C.unglue hQ).plated D).boundaryMate (D.dartNumber (.old ⟨p, hp⟩)) =
      D.dartNumber (.old ⟨q, hq⟩)) :
    C.kind (C.flip p) = .glued ∧ C.kind (C.flip q) = .glued := by
  have hmp : ((C.unglue hQ).plated D).mark (D.dartNumber (.old ⟨p, hp⟩)) = false := by
    rw [← mark_boundaryMate, hmate, hmq]
  have hkp : ((C.unglue hQ).plated D).kind (D.dartNumber (.old ⟨p, hp⟩)) = .lake :=
    (PlateData.plated_kind_apply _).trans (plateKind_old_of_mem hp hpQ)
  have hkq : ((C.unglue hQ).plated D).kind (D.dartNumber (.old ⟨q, hq⟩)) = .lake :=
    (PlateData.plated_kind_apply _).trans (plateKind_old_of_mem hq hqQ)
  refine ⟨kind_flip_of_mark_false_plated hp hpQ hmp
      ((congrArg ((C.unglue hQ).plated D).kind hmate).trans hkq),
    kind_flip_of_mark_false_plated hq hqQ hmq ?_⟩
  rw [← hmate, boundaryMate_boundaryMate]
  exact hkp

/-- A rim of four in the plated complex is a rim of four. -/
theorem val_eq_of_rim (hx : x ∈ D.kept)
    (h : ((C.unglue hQ).plated D).next (((C.unglue hQ).plated D).next
      (((C.unglue hQ).plated D).next (((C.unglue hQ).plated D).next
        (D.dartNumber (.old ⟨x, hx⟩))))) = D.dartNumber (.old ⟨x, hx⟩)) :
    C.next (C.next (C.next (C.next x))) = x := by
  have h' := ((congrArg ((C.unglue hQ).plated D).next (plated_next_next_next_old hx)).trans
    (plated_next_old _)).symm.trans h
  exact congrArg Subtype.val (PlateData.PlateDart.old.inj (D.dartNumber.injective h'))

end Group

/-- The rim of an entry of a chain is in the darts of the chain. -/
theorem rim_mem_chainDarts {l : List (Fin C.size)} (hQ : C.IsUngluable (C.chainDarts l)) {k : ℕ}
    (hk : k < l.length) :
    l[k] ∈ C.chainDarts l ∧ C.next l[k] ∈ C.chainDarts l ∧
      C.next (C.next l[k]) ∈ C.chainDarts l ∧ C.next (C.next (C.next l[k])) ∈ C.chainDarts l := by
  have h₀ : l[k] ∈ C.chainDarts l := by
    simp only [chainDarts, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    exact Or.inl ⟨_, List.getElem_mem hk, List.mem_cons_self⟩
  exact ⟨h₀, hQ.next_mem _ h₀, hQ.next_mem _ (hQ.next_mem _ h₀),
    hQ.next_mem _ (hQ.next_mem _ (hQ.next_mem _ h₀))⟩

/-- Consecutive entries of a list are a pair of it with its tail. -/
theorem getElem_pair_mem_zip_tail {α : Type*} {l : List α} (j : ℕ) (hj : j + 1 < l.length) :
    (l[j], l[j + 1]) ∈ l.zip l.tail := by
  refine List.mem_iff_getElem.2 ⟨j, by simp; omega, ?_⟩
  simp [List.getElem_zip, List.getElem_tail]

/-- What lies beyond the edges of a region of the chain of a group that may be collapsed: lakes at
the ends, glued regions where the chain goes on, and where it stops a lake with marked seams. -/
theorem IsCollapsible.kinds_beyond (hs : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    {V : Finset (Fin C.size)} (hV : C.IsProductSet V) {r : C.CapRecord}
    (h : C.IsCollapsible V r) {k : ℕ} (hk : k < r.out.length) :
    C.kind r.out[k] = .glued ∧ C.next (C.next (C.next (C.next r.out[k]))) = r.out[k] ∧
      C.kind (C.flip r.out[k]) = .lake ∧ C.kind (C.flip (C.next (C.next r.out[k]))) = .lake ∧
      ((k + 1 < r.out.length ∨ r.lakes = 0) →
        C.kind (C.flip (C.next (C.next (C.next r.out[k])))) = .glued) ∧
      ((0 < k ∨ r.lakes = 0) → C.kind (C.flip (C.next r.out[k])) = .glued) ∧
      (k + 1 = r.out.length → r.lakes ≠ 0 →
        C.kind (C.flip (C.next (C.next (C.next r.out[k])))) = .lake ∧
          C.mark (C.rot r.out[k]) = true ∧
          C.mark (C.rot (C.next (C.next (C.next r.out[k])))) = true) ∧
      (k = 0 → r.lakes ≠ 0 → C.kind (C.flip (C.next r.out[k])) = .lake ∧
        C.mark (C.rot (C.next r.out[k])) = true ∧
        C.mark (C.rot (C.next (C.next r.out[k]))) = true) := by
  obtain ⟨hQ, D, out, -, hout, htest⟩ := h
  obtain ⟨hlen₀, hget⟩ := List.forall₂_iff_get.1 hout
  have hlen : r.out.length = out.length := hlen₀
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) := by
    rcases htest with h | ⟨-, -, h, -⟩
    exacts [h.chain, h]
  have hold : ∀ (j : ℕ) (hj : j < r.out.length),
      ∃ h : r.out[j] ∈ D.kept, out[j]'(hlen ▸ hj) = D.dartNumber (.old ⟨r.out[j], h⟩) := fun j hj =>
    hget j hj (hlen ▸ hj)
  obtain ⟨hko, eo⟩ := hold k hk
  obtain ⟨m₀, m₁, m₂, m₃⟩ := rim_mem_chainDarts hQ hk
  obtain ⟨hka, ea⟩ := hold 0 (by omega)
  obtain ⟨a₀, a₁, a₂, a₃⟩ := rim_mem_chainDarts hQ (k := 0) (by omega)
  obtain ⟨hkz, ez⟩ := hold (r.out.length - 1) (by omega)
  obtain ⟨z₀, z₁, z₂, z₃⟩ := rim_mem_chainDarts hQ (k := r.out.length - 1) (by omega)
  have hhead : out.head? = some (out[0]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hlast : out.getLast? = some (out[r.out.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_some_iff.2 ⟨by omega, getElem_congr_idx (by omega)⟩
  have hmark := hchain.mark_ends _ (List.getElem_mem (hlen ▸ hk))
  rw [eo, plated_next_next_old] at hmark
  have hends := hchain.ends _ hhead _ hlast
  rw [ea, ez, plated_next_old, plated_next_next_next_old] at hends
  have hrim : C.next (C.next (C.next (C.next r.out[k]))) = r.out[k] := by
    have h := hchain.rim _ (List.getElem_mem (hlen ▸ hk))
    rw [eo] at h
    exact val_eq_of_rim hko h
  have hlake₀ := kind_flip_of_mark_plated hs hm hko m₀ hmark.1
  have hlake₂ := kind_flip_of_mark_plated hs hm _ m₂ hmark.2
  refine ⟨hQ.kind _ m₀, hrim, hlake₀, hlake₂, fun h => ?_, fun h => ?_, fun hkl hl => ?_,
    fun hk0 hl => ?_⟩
  · by_cases hlt : k + 1 < r.out.length
    · obtain ⟨hkn, en⟩ := hold (k + 1) hlt
      have hf := hchain.follows _ (getElem_pair_mem_zip_tail k (hlen ▸ hlt))
      simp only at hf
      rw [eo, en, plated_next_next_next_old, plated_next_old] at hf
      exact (kind_flip_of_boundaryMate m₃ (rim_mem_chainDarts hQ hlt).2.1 hf.1 hf.2).1
    · rw [if_pos (by simpa using h.resolve_left hlt)] at hends
      obtain rfl : r.out.length - 1 = k := by omega
      exact (kind_flip_of_boundaryMate z₃ a₁ hends.1 hends.2).1
  · by_cases hpos : 0 < k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hkp, ep⟩ := hold j (by omega)
      have hf := hchain.follows _ (getElem_pair_mem_zip_tail j (hlen ▸ hk))
      simp only at hf
      rw [eo, ep, plated_next_next_next_old, plated_next_old] at hf
      exact (kind_flip_of_boundaryMate (rim_mem_chainDarts hQ (k := j) (by omega)).2.2.2
        m₁ hf.1 hf.2).2
    · rw [if_pos (by simpa using h.resolve_left hpos)] at hends
      obtain rfl : k = 0 := by omega
      exact (kind_flip_of_boundaryMate z₃ a₁ hends.1 hends.2).2
  all_goals
    rw [if_neg (by simpa using hl)] at hends
  · obtain rfl : r.out.length - 1 = k := by omega
    have hlake₃ := kind_flip_of_mark_plated hs hm _ z₃ hends.2
    have hrot₀ : C.kind (C.rot (C.rot r.out[r.out.length - 1])) = .lake := by
      conv_lhs => rw [← hrim, next_apply, C.rot_rot_rot]
      exact hlake₃
    have hrot₃ : C.kind (C.rot (C.rot (C.next (C.next (C.next r.out[r.out.length - 1]))))) =
        .lake := by
      rw [next_apply, C.rot_rot_rot]
      exact hlake₂
    refine ⟨hlake₃, ?_⟩
    rcases htest with hcap | ⟨hP, hall, -, -, hfull, -⟩
    · exact mark_seams_last_of_cap hcap hl hka hkz (ea ▸ hhead) (ez ▸ hlast) z₀ z₃ hrim hlake₀
        hlake₂ hlake₃
    · exact ⟨mark_seam_of_product hV hkz z₀ ((kind_rot _).trans hlake₀) hrot₀ hP hall hfull,
        mark_seam_of_product hV (D.next_mem (D.next_mem (D.next_mem hkz))) z₃
          ((kind_rot _).trans hlake₃) hrot₃ hP hall hfull⟩
  · subst hk0
    have hlake₁ := kind_flip_of_mark_plated hs hm _ a₁ hends.1
    have hrot₁ : C.kind (C.rot (C.rot (C.next r.out[0]))) = .lake := by
      rw [next_apply, C.rot_rot_rot]
      exact hlake₀
    have hrot₂ : C.kind (C.rot (C.rot (C.next (C.next r.out[0])))) = .lake := by
      rw [next_apply, C.rot_rot_rot]
      exact hlake₁
    refine ⟨hlake₁, ?_⟩
    rcases htest with hcap | ⟨hP, hall, -, -, hfull, -⟩
    · exact mark_seams_first_of_cap hcap hl hka hkz (ea ▸ hhead) (ez ▸ hlast) a₁ a₂ hlake₀
        hlake₁ hlake₂
    · exact ⟨mark_seam_of_product hV (D.next_mem hka) a₁ ((kind_rot _).trans hlake₁) hrot₁ hP hall
          hfull, mark_seam_of_product hV (D.next_mem (D.next_mem hka)) a₂
          ((kind_rot _).trans hlake₂) hrot₂ hP hall hfull⟩

/-- **The plates of the collapsed groups fit.** -/
theorem IsCollapseList.isFitting (hs : C.HasSteadyBridges) (hsc : C.HasSeparateCaps)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hc : C.HasClosedMarks) {V : Finset (Fin C.size)} (hV : C.IsProductSet V)
    {rs : List C.CapRecord} (hrs : C.IsCollapseList V rs) {D : C.PlateData}
    (hD : D.IsPlateOf (C.keptDarts rs)
      (C.receivedPlates rs)) : D.IsFitting := by
  obtain ⟨-, htwo⟩ := (hs.hasClosedMarks_iff hm fun _ => hsc.kind_flip_ne_cap).1 hc
  have hside : ∀ i d, D.side i = some d → ∃ x : Fin C.size,
      d = C.glue x ∧ C.kind x = .glued ∧ C.next (C.next (C.next (C.next x))) = x ∧
      C.kind (C.flip x) = .lake ∧ C.kind (C.flip (C.next (C.next x))) = .lake ∧
      (D.side (D.succ i) ≠ none → C.kind (C.flip (C.next (C.next (C.next x)))) = .glued) ∧
      (D.side (D.succ.symm i) ≠ none → C.kind (C.flip (C.next x)) = .glued) ∧
      (D.side (D.succ i) = none → C.kind (C.flip (C.next (C.next (C.next x)))) = .lake ∧
        C.mark (C.rot x) = true ∧ C.mark (C.rot (C.next (C.next (C.next x)))) = true) ∧
      (D.side (D.succ.symm i) = none → C.kind (C.flip (C.next x)) = .lake ∧
        C.mark (C.rot (C.next x)) = true ∧ C.mark (C.rot (C.next (C.next x))) = true) := by
    intro i d hd
    obtain ⟨p, hp, m, hmn, hi, hsucc, hpred, -⟩ := hD.exists_block i
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_map] at hmn hsucc hpred
    rw [hd, List.getElem?_map] at hi
    obtain ⟨x, hx, hdx⟩ := Option.map_eq_some_iff.1 hi.symm
    obtain ⟨hmlt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hk, hrim, h₀, h₂, hS, hP, hS', hP'⟩ :=
      (hrs.collapsible _ hr).kinds_beyond hs hm hV hmlt
    refine ⟨_, hdx.symm, hk, hrim, h₀, h₂, fun h => hS ?_, fun h => hP ?_, fun h => ?_,
      fun h => ?_⟩
    · rw [hsucc, ne_eq, List.getElem?_eq_none_iff, List.length_map] at h
      by_contra hcon
      simp only [not_or, not_lt, ← Fin.val_ne_zero_iff] at hcon
      exact h (by rw [Nat.mod_eq_of_lt] <;> omega)
    · rw [hpred, ne_eq, List.getElem?_eq_none_iff, List.length_map] at h
      by_contra hcon
      simp only [not_or, not_lt, ← Fin.val_ne_zero_iff] at hcon
      exact h (by rw [Nat.mod_eq_of_lt] <;> omega)
    · rw [hsucc, List.getElem?_eq_none_iff, List.length_map] at h
      have hlt := Nat.mod_lt (m + 1) (show r.out.length + (r.lakes : ℕ) > 0 by omega)
      by_cases hlast : m + 1 < r.out.length
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      · exact hS' (by omega) fun h0 => by simp [h0] at h hlt; omega
    · rw [hpred, List.getElem?_eq_none_iff, List.length_map] at h
      have hlt := Nat.mod_lt (m + (r.out.length + (r.lakes : ℕ)) - 1)
        (show r.out.length + (r.lakes : ℕ) > 0 by omega)
      by_cases hfirst : m = 0
      · exact hP' hfirst fun h0 => by simp [h0] at h hlt; omega
      · rw [show m + (r.out.length + (r.lakes : ℕ)) - 1 =
          (m - 1) + (r.out.length + (r.lakes : ℕ)) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h
        omega
  have hglue : ∀ x, C.kind x = .glued → C.next (C.next (C.next (C.next x))) = x →
      C.next (C.glue x) = C.glue (C.next (C.next (C.next x))) ∧
      C.next (C.next (C.glue x)) = C.glue (C.next (C.next x)) ∧
      C.next (C.next (C.next (C.glue x))) = C.glue (C.next x) := by
    intro x hx hrim
    have hk : ∀ {y}, C.kind y = .glued → C.next (C.glue (C.next y)) = C.glue y := fun h =>
      C.next_glue_next _ h
    have k₁ : C.kind (C.next x) = .glued := by rw [next_apply, C.kind_next, hx]
    have k₂ : C.kind (C.next (C.next x)) = .glued := by rw [next_apply, C.kind_next, k₁]
    have k₃ : C.kind (C.next (C.next (C.next x))) = .glued := by rw [next_apply, C.kind_next, k₂]
    have e₁ := hk k₃
    rw [hrim] at e₁
    refine ⟨e₁, ?_, ?_⟩
    · rw [e₁, hk k₂]
    · rw [e₁, hk k₂, hk k₁]
  have hk : ∀ {x}, C.kind x = .glued → C.kind (C.next x) = .glued := fun h => by
    rw [next_apply, C.kind_next, h]
  have hseam : ∀ x, C.kind x = .glued → C.kind (C.flip (C.next x)) = .lake →
      C.kind (C.flip x) = .lake → C.mark (C.rot (C.next x)) = true →
      C.mark (C.rot (C.glue x)) = true := fun x hx h₁ h₂ h => by
    have := htwo _ (hk hx) h₁ (by rw [next_apply, C.rot_rot_rot, h₂]) h
    rwa [show C.next (C.glue (C.next x)) = C.glue x from C.next_glue_next x hx] at this
  refine ⟨fun i d hd => ?_, fun i d hd h => ?_, fun i d hd h => ?_, fun i d hd h => ?_,
    fun i d hd h => ?_⟩ <;>
    obtain ⟨x, rfl, hx, hrim, h₀, h₂, hS, hP, hS', hP'⟩ := hside i d hd <;>
    obtain ⟨e₁, e₂, e₃⟩ := hglue x hx hrim
  · rw [e₂, hs x hx, hs _ (hk (hk hx))]
    exact ⟨h₀, h₂⟩
  · rw [e₁, hs _ (hk (hk (hk hx)))]
    exact hS h
  · rw [e₃, hs _ (hk hx)]
    exact hP h
  · obtain ⟨h₃, s₀, s₃⟩ := hS' h
    refine ⟨by rw [e₁, hs _ (hk (hk (hk hx)))]; exact h₃, ?_, ?_⟩
    · rw [e₁]
      exact hseam _ (hk (hk (hk hx))) (by rw [hrim]; exact h₀) h₃ (by rw [hrim]; exact s₀)
    · rw [e₂]
      exact hseam _ (hk (hk hx)) h₃ h₂ s₃
  · obtain ⟨h₁, s₁, s₂⟩ := hP' h
    refine ⟨by rw [e₃, hs _ (hk hx)]; exact h₁, ?_, ?_⟩
    · rw [e₃]
      exact hseam _ (hk hx) h₂ h₁ s₂
    · exact hseam _ hx h₁ h₀ s₁

end PatternedComplex

end NormalSurfaces.Knottedness
