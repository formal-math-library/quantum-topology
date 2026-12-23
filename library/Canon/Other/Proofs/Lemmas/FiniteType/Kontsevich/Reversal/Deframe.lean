import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ConnectSum
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.RenameFramed
import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Deframing

/-!
# Reversal commutes with deframing

Shrinking chords to kinks and deleting chords in favour of powers of `Θ` both commute with reading
circles backwards, kinks keep the number of ends on every circle, and a circle holds an even
number of ends when all chords lie on it.

## Main results

* `Canon.FiniteType.ChordSpace.reverse_deframeOnComponents` on circles.
* `Canon.FiniteType.ChordSpace.reverse_deframe`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

variable {R : Type*} [CommRing R] {N n : ℕ}

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

variable {α : Type*}

/-- Reversed kinks are the kinks of the reversed list. -/
theorem kinks_reverse (k : List α) : (kinks k).reverse = kinks k.reverse := by
  simp [kinks, List.reverse_flatMap, Function.comp_def]

variable [DecidableEq α] [Fintype α]

/-- Shrinking chords to kinks keeps the ends of every component. -/
theorem perm_shrink {X : Skeleton} {J : Finset α} {w : X.Component → List α}
    (h : J ⊆ selfChords w) (hw : ∀ b, ∑ d, (w d).count b = 2) (d : X.Component) :
    (shrink J w d).Perm (w d) := by
  refine List.perm_iff_count.2 fun b => ?_
  rw [shrink, List.count_append, count_kinks]
  by_cases hb : b ∈ J
  · rw [List.count_eq_zero.2 fun h' => by simpa [hb] using (List.mem_filter.1 h').2]
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 (h hb)).2
    by_cases hm : b ∈ w d
    · rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [hb, hm])]
      by_cases hd : d = c
      · subst hd; omega
      have hpos := List.count_pos_iff.2 hm
      have := hw b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc] at this
      have := Finset.single_le_sum (f := fun d => (w d).count b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hd, Finset.mem_univ d⟩)
      omega
    · rw [List.count_eq_zero.2 fun h' => hm (Finset.mem_filter.1 (Finset.mem_toList.1 h')).2,
        List.count_eq_zero.2 hm]
  · rw [List.count_eq_zero.2 fun h' => hb (Finset.mem_filter.1 (Finset.mem_toList.1 h')).1,
      List.count_filter (by simp [hb])]
    omega

/-- On circles the reversed shrunk term is the shrunk term of the reversed words. -/
theorem reverse_shrinkTerm (hn : Fintype.card α = n) (r : (Skeleton.circles N).Component → Bool)
    (J : Finset α) {w : (Skeleton.circles N).Component → List α}
    (hw : ∀ b, ∑ d, (w d).count b = 2) :
    FramedChordSpace.reverse r (shrinkTerm R n J w) =
      endsSign R r w • shrinkTerm R n J (reverseWords r w) := by
  have hs : selfChords (reverseWords r w) = selfChords w :=
    Finset.filter_congr fun a _ => by simp only [count_reverseWords]
  simp only [shrinkTerm, hs]
  split_ifs with h
  swap
  · simp
  rw [map_smul, FramedChordSpace.reverse_classOf,
    endsSign_congr r (v' := w) fun d => (perm_shrink h hw d).length_eq, smul_comm]
  congr 2
  let k : (Skeleton.circles N).Component → List α := fun d => (J.filter (· ∈ w d)).toList
  let u : (Skeleton.circles N).Component → List α := fun d =>
    (reverseWords r w d).filter (· ∉ J)
  have hk : ∀ d, (J.filter (· ∈ reverseWords r w d)).toList = k d := fun d =>
    congrArg Finset.toList (Finset.filter_congr fun a _ => by
      simp only [reverseWords]; split_ifs <;> simp)
  have hfun : shrink J (reverseWords r w) = fun d => u d ++ kinks (k d) :=
    funext fun d => by simp only [shrink, hk, u]
  rw [hfun]
  have hcirc : ∀ d, (Skeleton.circles N).SameOrder d (reverseWords r (shrink J w) d)
      (u d ++ kinks (if r d then (k d).reverse else k d)) := by
    rintro (d | d)
    swap
    · exact d.elim0
    by_cases hr : r (.inl d)
    · simp only [reverseWords, hr, if_true, shrink, u, List.reverse_append, kinks_reverse,
        List.filter_reverse]
      exact List.isRotated_append
    · simp only [reverseWords, hr, shrink, u, if_false, Bool.false_eq_true]
      exact .refl _
  refine (classOf_congr_order hcirc).trans (classOf_kinks_congr hn (fun d => .of_eq rfl)
    (fun d => ?_) fun b => ?_)
  · split_ifs
    exacts [List.reverse_perm _, .refl _]
  · refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
      ((count_shrink h (fun b _ => hw b) b).trans (hw b))
    rw [← (hcirc d).perm.count_eq, count_reverseWords]

end ChordWord

namespace ChordSpace

/-- On circles reversal commutes with deframing on the components. -/
theorem reverse_deframeOnComponents (r : (Skeleton.circles N).Component → Bool)
    (x : ChordSpace R (Skeleton.circles N) n) :
    FramedChordSpace.reverse r (deframeOnComponents x) = deframeOnComponents (reverse r x) := by
  obtain ⟨x, rfl⟩ := ofFramed_surjective (R := R) x
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [ofFramed_ofDiagram, deframeOnComponents_ofDiagram, reverse_ofDiagram, map_smul,
      deframeOnComponents_ofDiagram]
    show FramedChordSpace.reverse r (∑ J : Finset (Fin n), shrinkTerm R n J w.word) =
      endsSign R r w.word • ∑ J : Finset (Fin n), shrinkTerm R n J (reverseWords r w.word)
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ =>
      reverse_shrinkTerm (Fintype.card_fin n) r J w.count_eq_two
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx => simp only [map_smul, hx]

/-- Reversal fixes the signs on one circle. -/
theorem endsSign_circle {α : Type*} [DecidableEq α] [Fintype α]
    {v : Skeleton.circle.Component → List α} (hv : ∀ a, ∑ c, (v c).count a = 2) :
    endsSign R (fun _ => true) v = 1 := by
  have hsum : (v (.inl 0)).length = 2 * Fintype.card α := by
    rw [← List.sum_toFinset_count_eq_length (v (.inl 0)), Finset.sum_congr rfl fun a _ => show
      (v (.inl 0)).count a = 2 by simpa [Fintype.sum_sum_type] using hv a,
      Finset.sum_const, smul_eq_mul, mul_comm]
    refine congrArg _ (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun a => ?_))
    exact List.mem_toFinset.2 (List.count_pos_iff.1 (by
      rw [show (v (.inl 0)).count a = 2 by simpa [Fintype.sum_sum_type] using hv a]; norm_num))
  simp [endsSign, Fintype.prod_sum_type, hsum, pow_mul]

/-- Reversal commutes with deframing on the circle. -/
theorem reverse_deframe (x : ChordSpace R Skeleton.circle n) :
    FramedChordSpace.reverse (fun _ => true) (deframe x) =
      deframe (reverse (fun _ => true) x) := by
  obtain ⟨x, rfl⟩ := ofFramed_surjective (R := R) x
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [ofFramed_ofDiagram, deframe_ofDiagram, reverse_ofDiagram, endsSign_circle w.count_eq_two,
      one_smul, deframe_ofDiagram, ChordDiagram.deframe_mk, ChordDiagram.deframe_mk,
      ChordDiagram.deframeTotal, ChordDiagram.deframeTotal, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hl : ∀ b, (subList J (w.word (.inl 0))).count b = 2 := fun b => by
      rw [count_subList]; simpa [Fintype.sum_sum_type] using w.count_eq_two b
    have hw : (fun c : Skeleton.circle.Component => subList J (w.word c)) =
        fun _ => subList J (w.word (.inl 0)) := funext fun c => by
      rcases c with c | c
      · rw [Subsingleton.elim c 0]
      · exact c.elim0
    have hw' : (fun c : Skeleton.circle.Component =>
        subList J ((w.reverseAt fun _ => true).word c)) =
        fun _ => (subList J (w.word (.inl 0))).reverse := funext fun c => by
      refine List.map_injective_iff.2 Subtype.val_injective ?_
      rcases c with c | c
      · rw [Subsingleton.elim c 0]
        simp only [ChordWord.reverseAt, reverseWords, if_true]
        rw [map_subtype_subList, List.map_reverse, map_subtype_subList, List.filter_reverse]
      · exact c.elim0
    have hle : n - J.card + J.card = n :=
      Nat.sub_add_cancel (J.card_le_univ.trans_eq (Fintype.card_fin n))
    set j := n - J.card
    set l := subList J (w.word (.inl 0))
    have hl' : ∀ b, l.reverse.count b = 2 := fun b => by rw [List.count_reverse]; exact hl b
    rw [hw, hw', neg_theta_pow_mul (Fintype.card_coe J) _ _ hl,
      neg_theta_pow_mul (Fintype.card_coe J) _ _ hl', map_smul, map_smul, map_smul,
      ChordDiagram.lof_classOf_congr hle, ChordDiagram.lof_classOf_congr hle,
      DirectSum.component.lof_self, DirectSum.component.lof_self, FramedChordSpace.reverse_classOf]
    set K := kinks ((List.finRange j).map (Sum.inl : Fin j → Fin j ⊕ {a // a ∈ J}))
    have hK : ∀ b, ∑ c : Skeleton.circle.Component,
        (K ++ l.map Sum.inr).count b = 2 := by
      intro b
      rcases b with i | b
      · simp [K, List.count_append, count_kinks,
          List.count_map_of_injective _ _ Sum.inl_injective, List.count_eq_zero,
          (List.nodup_finRange j).count]
      · simp [K, List.count_append, count_kinks,
          List.count_map_of_injective _ _ Sum.inr_injective, List.count_eq_zero, hl]
    rw [endsSign_circle hK, one_smul]
    refine congrArg _ (classOf_congr (Equiv.sumCongr Fin.revPerm (Equiv.refl _)) fun c => ?_)
    rcases c with c | c
    swap
    · exact c.elim0
    show ((reverseWords (fun _ => true) (fun _ : Skeleton.circle.Component => K ++ l.map Sum.inr))
      (.inl c)).map _ ~r K ++ l.reverse.map Sum.inr
    simp only [reverseWords, if_true, List.reverse_append, List.map_append, K, kinks_reverse,
      map_kinks, ← List.map_reverse, List.map_map, List.finRange_reverse]
    refine List.isRotated_append.trans ?_
    refine (fun {u v : List (Fin j ⊕ {a // a ∈ J})} (h : u = v) => show u ~r v by subst h; rfl) ?_
    simp [Function.comp_def]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx => simp only [map_smul, hx]

end ChordSpace

end Canon.FiniteType
