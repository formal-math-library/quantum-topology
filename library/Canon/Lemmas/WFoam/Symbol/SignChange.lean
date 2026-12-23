import Canon.Lemmas.WFoam.Symbol.LocalEdits
import Canon.Lemmas.WFoam.Symbol.SingularSpan
import Canon.Lemmas.WFoam.EndWens

/-!
# The sign of a singular crossing

By the move R2 a singular crossing and the singular crossing of the other sign add up to zero
modulo the singular foams with one more singular crossing
(`WFoamB.IsFoamData.altClass_add_modifyChord_mem`). So modulo these a singular foam is, up to
sign, the singular foam with positive crossings only
(`WFoamB.IsFoamData.altClass_sub_positive_mem`).
-/

namespace WFoamB

open Diagram

namespace Diagram

/-- A second crossing next to the crossing `c` on both strands, of the other sign, numbered
last. -/
def twin (c : ℕ) (d : Diagram Bool) : Diagram Bool :=
  d.reword (fun w => w.flatMap fun z =>
    if z = Mark.over c then [Mark.over c, Mark.over d.chords.length]
    else if z = Mark.under c then [Mark.under c, Mark.under d.chords.length] else [z])
    (d.chords ++ [!sgn d c])

/-- Doubling a crossing keeps a diagram valid. -/
theorem Valid.twin {d : Diagram Bool} (hd : d.Valid) {c : ℕ} (hc : c < d.chords.length) :
    (d.twin c).Valid := by
  refine hd.reword_flatMap (k := 1) [Mark.over c, Mark.under c]
    (by simp [ArrowFlow.over_ne_under]) ?_ ?_ ?_ ?_ (by simp)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨c, hc, hx⟩
  · rw [if_neg (over_ne_wen c).symm, if_neg (under_ne_wen c).symm]
  · intro z _ hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    rw [if_neg hz.1, if_neg hz.2]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true,
      if_neg (ArrowFlow.over_ne_under c c).symm, List.range_one, Nat.add_zero]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)

/-- Doubling a crossing adds no wens. -/
theorem wen_mem_twin {d : Diagram Bool} {c : ℕ} (h : Mark.wen ∈ (d.twin c).marks) :
    Mark.wen ∈ d.marks := by
  refine wen_mem_reword_flatMap (fun z hz => ?_) h
  split_ifs
  · simp [(over_ne_wen _).symm]
  · simp [(under_ne_wen _).symm]
  · simpa using Ne.symm hz

/-- Without the new crossing the doubled diagram is the diagram. -/
theorem kept_twin {d : Diagram Bool} (hd : d.Valid) (c : ℕ) :
    (d.twin c).kept (Finset.range d.chords.length) = d := by
  refine kept_reword_flatMap_eq_self (fun z hz => ?_) ?_
  · rw [Mark.keep_range]
    have hw : Mark.within (Finset.range d.chords.length) z = true := by
      rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩ <;> simp [*]
    split_ifs with h1 h2
    · subst h1
      rw [List.filter_cons_of_pos hw]
      simp
    · subst h2
      rw [List.filter_cons_of_pos hw]
      simp
    · rw [List.filter_cons_of_pos hw, List.filter_nil]
  · rw [keptAttrs_concat, if_neg (by simp), List.append_nil,
      keptAttrs_eq_self fun k hk => Finset.mem_range.2 hk]

/-- With the new crossing in place of the old one the doubled diagram is the diagram with the
sign changed. -/
theorem kept_swapChords_twin {d : Diagram Bool} (hd : d.Valid) {c : ℕ}
    (hc : c < d.chords.length) :
    ((d.twin c).swapChords c d.chords.length).kept (Finset.range d.chords.length) =
      d.modifyChord not c := by
  rw [Diagram.twin, swapChords_reword_flatMap, kept_reword_flatMap,
    reword_flatMap_congr (g' := fun z => [z]) fun z hz => ?_, reword_eq,
    mapWords_eq_self fun w _ => List.flatMap_singleton' w]
  · refine congrArg d.setChords (List.ext_getElem? fun i => ?_)
    have hlen : (d.chords ++ [!sgn d c]).length = d.chords.length + 1 := by simp
    by_cases hi : i < d.chords.length
    · have h := getElem?_keptAttrs (S := Finset.range d.chords.length)
        (l := (List.range (d.chords ++ [!sgn d c]).length).filterMap fun i => (d.chords ++
          [!sgn d c])[if i = c then d.chords.length else if i = d.chords.length then c else i]?)
        (Finset.mem_range.2 hi) ?_
      · rw [rank_eq_self fun k hk => Finset.mem_range.2 (hk.trans hi),
          getElem?_filterMap_swap (by omega) (by omega)] at h
        rw [h, List.getElem?_modify]
        by_cases hic : i = c
        · subst hic
          rw [if_pos rfl, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_eq_getElem hi]
          simp [sgn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        · rw [if_neg hic, if_neg hi.ne, List.getElem?_append_left hi]
          simp [Ne.symm hic]
      · rw [length_filterMap_swap (by omega) (by omega)]
        omega
    · rw [List.getElem?_eq_none, List.getElem?_eq_none (by rw [List.length_modify]; omega)]
      rw [length_keptAttrs]
      refine le_trans (le_of_eq ?_) (Nat.le_of_not_lt hi)
      rw [rank_eq_card fun k hk => ?_, Finset.card_range]
      have hk' := Finset.mem_range.1 hk
      rw [length_filterMap_swap (by omega) (by omega)]
      omega
  · rw [Mark.keep_range]
    rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
    · rw [if_neg (over_ne_wen c).symm, if_neg (under_ne_wen c).symm]
      rfl
    · by_cases h : k = c
      · subst h
        simp [Mark.map, hk.ne', hk]
      · rw [if_neg (fun e : Mark.over k = Mark.over c => h (Sum.inl.inj (Sum.inl.inj e))),
          if_neg (ArrowFlow.over_ne_under k c)]
        simp [Mark.map, h, hk.ne, hk]
    · by_cases h : k = c
      · subst h
        rw [if_neg (ArrowFlow.over_ne_under k k).symm, if_pos rfl]
        simp [Mark.map, hk.ne', hk]
      · rw [if_neg (ArrowFlow.over_ne_under c k).symm,
          if_neg (fun e : Mark.under k = Mark.under c => h (Sum.inr.inj (Sum.inl.inj e)))]
        simp [Mark.map, h, hk.ne, hk]

end Diagram

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}
  {K : Type*} [Field K]

/-- By R2, keeping two parallel crossings of opposite signs is keeping neither. -/
theorem classOf_kept_parallel (hM : ∀ a b, ORel a b → M a b) {e : Diagram Bool} (he : e.Valid)
    {a b : ℕ} (hsgn : sgn e a ≠ sgn e b)
    (ho : Adjacent (Mark.over a) (Mark.over b) e) (hu : Adjacent (Mark.under a) (Mark.under b) e)
    (ha : a < e.chords.length) (hb : b < e.chords.length) {S : Finset ℕ}
    (hS : S ⊆ Finset.range e.chords.length) (haS : a ∉ S) (hbS : b ∉ S) :
    classOf M u (e.kept (insert a (insert b S))) = classOf M u (e.kept S) := by
  set T := insert a (insert b S) with hT
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hTn : ∀ k ∈ T, k < e.chords.length := by
    intro k hk
    simp only [hT, Finset.mem_insert] at hk
    rcases hk with rfl | rfl | hk
    exacts [ha, hb, Finset.mem_range.1 (hS hk)]
  have hlen : (e.kept T).chords.length = T.card := by
    rw [chords_kept, length_keptAttrs, rank_eq_card hTn]
  have hlt : ∀ k ∈ T, rank T k ∈ crossings (e.kept T) := fun k hk => List.mem_range.2 (by
    rw [hlen, ← Finset.mem_range, ← image_rank_eq_range]
    exact Finset.mem_image_of_mem _ hk)
  have hs : ∀ k ∈ T, sgn (e.kept T) (rank T k) = sgn e k := fun k hk => by
    unfold sgn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, chords_kept,
      getElem?_keptAttrs hk (hTn k hk)]
  have heq : (e.kept T).removeChords [rank T a, rank T b] = e.kept S := by
    rw [removeChords_eq_kept (he.kept T), hlen, kept_kept]
    refine kept_congr he fun k _ => ?_
    simp only [keptOf, Finset.mem_filter, Finset.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    constructor
    · rintro ⟨hk, -, hka, hkb⟩
      simp only [hT, Finset.mem_insert] at hk
      rcases hk with rfl | rfl | hk
      exacts [absurd rfl hka, absurd rfl hkb, hk]
    · intro hk
      have hkT : k ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      refine ⟨hkT, ?_, fun h => haS (rank_injOn T hkT haT h ▸ hk),
        fun h => hbS (rank_injOn T hkT hbT h ▸ hk)⟩
      rw [← Finset.mem_range, ← image_rank_eq_range]
      exact Finset.mem_image_of_mem _ hkT
  refine classOf_eq (Cong.of M u (hM _ _ ⟨he.kept T, he.kept S, ?_⟩))
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rank T a, hlt a haT, rank T b, hlt b hbT,
    by rwa [hs a haT, hs b hbT], ho.kept (S := T) (by simp [haT]) (by simp [hbT]),
    hu.kept (S := T) (by simp [haT]) (by simp [hbT]), heq.symm⟩)))

/-- Changing the sign of a singular crossing changes the sign of the singular foam, modulo the
singular foams with one more singular crossing. -/
theorem IsFoamData.altClass_add_modifyChord_mem (h : IsFoamData M u G A) {d : Diagram Bool}
    (hd : d.Valid) (hA : A d) {c : ℕ} (hc : c < d.chords.length) :
    altClass K M u d + altClass K M u (d.modifyChord not c) ∈
      singPart K M u A (d.chords.length + 1) := by
  have he : (d.twin c).Valid := hd.twin hc
  have hn : (d.twin c).chords.length = d.chords.length + 1 := by simp [Diagram.twin]
  generalize hm : d.chords.length = n at *
  set U := (Finset.range n).erase c with hU
  have hrange : Finset.range (n + 1) = insert c (insert n U) := by
    ext k
    simp only [hU, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
    omega
  have h1 : insert c U = Finset.range n := Finset.insert_erase (Finset.mem_range.2 hc)
  have hnU : n ∉ U := fun hk => by simp [hU] at hk
  have hcU : c ∉ U := Finset.notMem_erase _ _
  have hcm : Mark.over c ∈ d.marks ∧ Mark.under c ∈ d.marks := hd.mem_marks (hm.symm ▸ hc)
  have hkey : altClass K M u (d.twin c) =
      -(altSum K (keptClass K M u (d.twin c)) (insert c U) +
        altSum K (keptClass K M u (d.twin c)) (insert n U)) := by
    rw [altClass, hn, hrange]
    refine altSum_insert_insert_eq hc.ne hcU hnU fun S hS => ?_
    unfold keptClass
    rw [classOf_kept_parallel h.orel he ?_ ?_ ?_ (by omega) (by omega)
      (fun k hk => ?_) (fun hk => hcU (hS hk)) fun hk => hnU (hS hk)]
    · have e1 : sgn (d.twin c) c = sgn d c := by
        unfold sgn
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Diagram.twin, chords_reword,
          List.getElem?_append_left (hm.symm ▸ hc)]
      have e2 : sgn (d.twin c) n = !sgn d c := by
        unfold sgn
        rw [List.getD_eq_getElem?_getD, Diagram.twin, chords_reword, ← hm,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      rw [e1, e2]
      cases sgn d c <;> decide
    · exact Or.inl (before_reword_flatMap hcm.1 (by
        rw [if_pos rfl, hm]))
    · exact Or.inl (before_reword_flatMap hcm.2 (by
        rw [if_neg (ArrowFlow.over_ne_under c c).symm, if_pos rfl, hm]))
    · rw [hn, hrange]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS hk))
  have e1 : altSum K (keptClass K M u (d.twin c)) (insert c U) = altClass K M u d := by
    rw [h1, ← altClass_kept (by rw [hn]; exact Finset.range_subset_range.2 n.le_succ), ← hm,
      kept_twin hd]
  have e2 : altSum K (keptClass K M u (d.twin c)) (insert n U) =
      altClass K M u (d.modifyChord not c) := by
    have hv : ((d.twin c).swapChords c n).Valid := he.swapChords (by omega) (by omega)
    have hlen' : ((d.twin c).swapChords c n).chords.length = n + 1 := by
      have := he.length_relabel (f := fun i => if i = c then n else if i = n then c else i)
        (l := ((d.twin c).swapChords c n).chords) hv
      rw [this, hn]
    have himg : (insert n U).image (fun i => if i = c then n else if i = n then c else i) =
        Finset.range n := by
      rw [Finset.image_insert, if_neg hc.ne', if_pos rfl,
        Finset.image_congr (g := id) fun i hi => ?_, Finset.image_id, h1]
      have hi' := Finset.mem_coe.1 hi
      rw [if_neg fun e : i = c => hcU (e ▸ hi'), if_neg fun e : i = n => hnU (e ▸ hi'), id]
    rw [← hm, ← kept_swapChords_twin hd (hm.symm ▸ hc), hm, altClass_kept
      (by rw [hlen']; exact Finset.range_subset_range.2 n.le_succ), ← himg]
    refine (altSum_keptClass_relabel h.orel he hv (fun k hk => ?_) ?_).symm
    · rw [getElem?_filterMap_swap (by omega) (by omega)]
      congr 1
      split_ifs <;> omega
    · rw [hn, hrange]
      exact Finset.subset_insert _ _
  rw [← e1, ← e2, ← neg_neg (altSum K _ _ + altSum K _ _), ← hkey]
  exact Submodule.neg_mem _ (altClass_mem_singPart he
    (h.adm_mono d _ hA Diagram.wen_mem_twin) hn.ge)

/-- Modulo the singular foams with one more singular crossing, a singular foam is the one with
positive crossings, with the sign `-1` to the number of its negative crossings. -/
theorem IsFoamData.altClass_sub_positive_mem (h : IsFoamData M u G A) {d : Diagram Bool}
    (hd : d.Valid) (hA : A d) :
    altClass K M u d - (-1 : K) ^ d.chords.count false •
      altClass K M u (d.mapChords fun _ => true) ∈ singPart K M u A (d.chords.length + 1) := by
  induction hk : d.chords.count false generalizing d with
  | zero =>
    have e : d.mapChords (fun _ => true) = d := by
      refine congrArg d.setChords (List.map_id _ |>.symm.trans ?_).symm
      refine List.map_congr_left fun x hx => ?_
      cases x
      · exact absurd hx (List.count_eq_zero.1 hk)
      · rfl
    rw [e, pow_zero, one_smul, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨c, hc, hcf⟩ := List.mem_iff_getElem.1
      (List.count_pos_iff.1 (by omega : 0 < d.chords.count false))
    have hcount : (d.chords.modify c not).count false = k := by
      rw [List.modify_eq_set, List.count_set hc, List.getElem?_eq_getElem hc, hcf, hk]
      simp
    have hflen : (d.modifyChord not c).chords.length = d.chords.length :=
      List.length_modify ..
    have h2 := ih (d := d.modifyChord not c) (hd.modifyChord not c)
      (h.adm_mono d _ hA fun h => h) hcount
    have hpos : (d.modifyChord not c).mapChords (fun _ => true) = d.mapChords fun _ => true :=
      congrArg d.setChords (List.ext_getElem? fun i => by
        rw [List.getElem?_map, List.getElem?_map]
        change (d.chords.modify c not)[i]?.map _ = _
        rw [List.getElem?_modify]
        cases d.chords[i]? <;> rfl)
    rw [hflen, hpos] at h2
    have h1 := h.altClass_add_modifyChord_mem (K := K) hd hA hc
    convert Submodule.sub_mem _ h1 h2 using 1
    rw [pow_succ, mul_neg_one, neg_smul]
    abel

end WFoamB
