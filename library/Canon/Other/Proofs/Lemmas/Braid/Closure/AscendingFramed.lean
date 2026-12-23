import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureValues
import Canon.Other.Proofs.Knot.Framed.FramingNumber

/-!
# Ascending framed closures of zero-framed links

Putting in front of a word a cancelling pair of letters in every place gives an ascending word for
the same braid that moves every position, and it changes no framing number of the closure. So a
zero-framed link is the framed closure of an ascending word that moves every position, or of the
word without letters on one strand.

## Main result

* `Canon.SpatialFramedLink.exists_isAscending_representsFramed`
-/

noncomputable section

namespace Canon

namespace BraidWord

open Equiv BraidGroup

variable {n : ℕ}

/-- The sum of the signs of the letters both of whose strands start in the set `S` at the top. -/
def selfExponent (S : Fin n → Prop) : BraidWord n → ℤ
  | [] => 0
  | x :: w =>
    open scoped Classical in
    (if S (left x.1) ∧ S (right x.1) then (if x.2 then 1 else -1) else 0) +
      selfExponent (fun p => S (swap (left x.1) (right x.1) p)) w

/-- The self-exponent as a sum over the letters. -/
theorem selfExponent_eq_sum (w : BraidWord n) : ∀ S : Fin n → Prop,
    open scoped Classical in
    selfExponent S w = ∑ c : Fin w.length,
      if S (topOf w c (left (w.get c).1)) ∧ S (topOf w c (right (w.get c).1)) then
        (if (w.get c).2 then (1 : ℤ) else -1) else 0 := by
  classical
  induction w with
  | nil => intro S; rfl
  | cons x w ih =>
    intro S
    have key : ∀ (k : ℕ) (p : Fin n),
        topOf (x :: w : BraidWord n) (k + 1) p =
          swap (left x.1) (right x.1) (topOf w k p) := fun k p => by
      obtain ⟨i, b⟩ := x
      unfold topOf
      rw [List.take_succ_cons, ofWord_cons, map_mul, Perm.mul_apply]
      cases b <;> simp
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) _).symm
    rw [selfExponent, ih]
    simp only [Fin.val_succ, Fin.val_zero, topOf_zero]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, key]

/-- A cancelling pair in front adds nothing. -/
theorem selfExponent_pair (i : Fin (n - 1)) (w : BraidWord n) (S : Fin n → Prop) :
    selfExponent S ((i, true) :: (i, false) :: w) = selfExponent S w := by
  classical
  rw [selfExponent, selfExponent]
  simp only [swap_apply_left, swap_apply_right, swap_apply_self]
  by_cases h : S (left i) ∧ S (right i)
  · simp [h]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    simp

/-- Cancelling pairs in every place. -/
def cancellingPairs (n : ℕ) : BraidWord n :=
  (List.finRange (n - 1)).flatMap fun i => [(i, true), (i, false)]

/-- Cancelling pairs change neither the braid nor the self-exponents. -/
theorem ofWord_cancellingPairs_append (w : BraidWord n) :
    ofWord (cancellingPairs n ++ w) = ofWord w ∧
      ∀ S, selfExponent S (cancellingPairs n ++ w) = selfExponent S w := by
  unfold cancellingPairs
  induction List.finRange (n - 1) with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons i l ih =>
    refine ⟨?_, fun S => ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, ofWord_cons] at ih ⊢
      simp [ih.1]
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [selfExponent_pair, ih.2]

/-- With cancelling pairs in front a word is ascending. -/
theorem isAscending_cancellingPairs_append (w : BraidWord n) :
    IsAscending (cancellingPairs n ++ w) := by
  intro a x b h
  rcases Nat.eq_zero_or_pos (x.1 : ℕ) with h0 | h0
  · exact .inl h0
  refine .inr ?_
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, -⟩ | ⟨c, ec, hc⟩
  · refine ⟨(⟨(x.1 : ℕ) - 1, by omega⟩, true), List.mem_append_left _ ?_, by simp; omega⟩
    simp [cancellingPairs]
  · cases c with
    | nil =>
      refine ⟨(⟨(x.1 : ℕ) - 1, by omega⟩, true), ?_, by simp; omega⟩
      rw [List.append_nil] at ec
      rw [← ec]
      simp [cancellingPairs]
    | cons y c =>
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      clear h hc b
      -- the letters of the pairs come in increasing order
      obtain ⟨l₁, l₂, hl, hy⟩ : ∃ l₁ l₂ : List (Fin (n - 1)),
          List.finRange (n - 1) = l₁ ++ x.1 :: l₂ ∧
          ∀ i ∈ l₁, (i, true) ∈ a := by
        revert a
        unfold cancellingPairs
        induction List.finRange (n - 1) with
        | nil => intro a ec; simp at ec
        | cons i l ih =>
          intro a ec
          simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ec
          match a, ec with
          | [], ec =>
            simp only [List.nil_append, List.cons.injEq] at ec
            obtain ⟨rfl, -⟩ := ec
            exact ⟨[], l, rfl, by simp⟩
          | [z], ec =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at ec
            obtain ⟨rfl, rfl, -⟩ := ec
            exact ⟨[], l, rfl, by simp⟩
          | z :: z' :: a, ec =>
            simp only [List.cons_append, List.cons.injEq] at ec
            obtain ⟨rfl, rfl, e⟩ := ec
            obtain ⟨l₁, l₂, hl, hy⟩ := ih a e
            refine ⟨i :: l₁, l₂, by simp [hl], fun j hj => ?_⟩
            rcases List.mem_cons.1 hj with rfl | hj
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hy j hj))
      refine ⟨(⟨(x.1 : ℕ) - 1, by omega⟩, true), hy _ ?_, by simp; omega⟩
      have hmem : (⟨(x.1 : ℕ) - 1, by omega⟩ : Fin (n - 1)) ∈ l₁ ++ x.1 :: l₂ := by
        rw [← hl]; exact List.mem_finRange _
      rcases List.mem_append.1 hmem with h' | h'
      · exact h'
      · have hp := List.pairwise_lt_finRange (n - 1)
        rw [hl] at hp
        have hx := (List.pairwise_append.1 hp).2.1
        rcases List.mem_cons.1 h' with e | e
        · have := congrArg Fin.val e; simp at this; omega
        · have := (List.pairwise_cons.1 hx).1 _ e; simp [Fin.lt_def] at this; omega

/-- With cancelling pairs in front every position is moved, on two or more strands. -/
theorem isTouched_cancellingPairs_append (hn : 2 ≤ n) (w : BraidWord n) (p : Fin n) :
    IsTouched (cancellingPairs n ++ w) p := by
  have hmem : ∀ i : Fin (n - 1), (i, true) ∈ cancellingPairs n ++ w := fun i =>
    List.mem_append_left _ (by simp [cancellingPairs])
  by_cases hp : (p : ℕ) < n - 1
  · obtain ⟨c, hc⟩ := List.get_of_mem (hmem ⟨p, hp⟩)
    exact ⟨c, .inl (by rw [hc]; exact Fin.ext rfl)⟩
  · obtain ⟨c, hc⟩ := List.get_of_mem (hmem ⟨p - 1, by omega⟩)
    exact ⟨c, .inr (by rw [hc]; exact Fin.ext (by simp [right]; omega))⟩

/-- The blackboard framing of the component through a position is the self-exponent of the cycle
of the position. -/
theorem framingNumber_eq_selfExponent {w : BraidWord n} {L : Link}
    {strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
    {f : Fin n → Fin L.numComponents} (hg : L.IsGeneric)
    (hs : w.closureDiagram.IsProjectionVia L strand) (hf : w.LabelsPositions L strand f)
    (q : Fin n) :
    (L.blackboard hg.immersed).framingNumber (f q) =
      selfExponent (fun p => (toPerm (ofWord w)).SameCycle p q) w := by
  classical
  let V : w.closureDiagram.Visits L := ⟨hg, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  refine (V.framingNumber_blackboard (f q)).trans ?_
  rw [selfExponent_eq_sum]
  refine Finset.sum_congr rfl fun c => ?_
  intro _
  have hcomp : ∀ b, (strand (c, b)).1 = f q ↔
      (toPerm (ofWord w)).SameCycle
        (topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b))) q := fun b => by
    have e := (component_inSlot (strand := strand) c b).symm.trans
      ((hf.component_eq_slotTop hs _).trans (congrArg f (slotTop_inSlot c b)))
    rw [e, hf.apply_eq_iff hs]
  have hpos : (w.slotPos (c, w.closureDiagram.inSlot c true) = left (w.get c).1 ∧
      w.slotPos (c, w.closureDiagram.inSlot c false) = right (w.get c).1) ∨
      (w.slotPos (c, w.closureDiagram.inSlot c true) = right (w.get c).1 ∧
        w.slotPos (c, w.closureDiagram.inSlot c false) = left (w.get c).1) := by
    obtain ⟨bl, hl⟩ := exists_inSlot (w := w) c (p := left (w.get c).1) (.inl rfl)
    obtain ⟨br, hr⟩ := exists_inSlot (w := w) c (p := right (w.get c).1) (.inr rfl)
    have hne := left_ne_right (w.get c).1
    cases bl <;> cases br
    · exact absurd (hl.symm.trans hr) hne
    · exact .inr ⟨hr, hl⟩
    · exact .inl ⟨hl, hr⟩
    · exact absurd (hl.symm.trans hr) hne
  have hiff : ((V.strand (c, true)).1 = f q ∧ (V.strand (c, false)).1 = f q) ↔
      ((toPerm (ofWord w)).SameCycle (topOf w c (left (w.get c).1)) q ∧
        (toPerm (ofWord w)).SameCycle (topOf w c (right (w.get c).1)) q) := by
    show ((strand (c, true)).1 = f q ∧ (strand (c, false)).1 = f q) ↔ _
    rw [hcomp, hcomp]
    rcases hpos with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exact and_comm
  exact @if_congr _ _ _ (_) (_) _ _ _ _ hiff rfl rfl

end BraidWord

namespace SpatialFramedLink

open BraidGroup BraidWord

/-- A non-empty zero-framed link is the framed closure of an ascending word that moves every
position, or of the word without letters on one strand. -/
theorem exists_isAscending_representsFramed (F : SpatialFramedLink) (h0 : F.IsZeroFramed)
    (hF : F.numComponents ≠ 0) :
    ∃ (m : ℕ) (w : BraidWord (m + 1)), w.closureDiagram.RepresentsFramed F ∧
      (m = 0 ∧ w = [] ∨ 0 < m ∧ IsAscending w ∧ ∀ p, IsTouched w p) := by
  obtain ⟨n, β, w, -, hw⟩ := F.exists_framedClosure
  have hn : 0 < n := w.pos_of_numComponents_closureDiagram_ne_zero
    (hw.represents.numComponents_eq ▸ hF)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, w, hw, .inl ⟨rfl, List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0⟩⟩
  set w' := cancellingPairs (m + 1) ++ w with hw'
  obtain ⟨hof, hself⟩ := ofWord_cancellingPairs_append w
  refine ⟨m, w', ?_, .inr ⟨hm, isAscending_cancellingPairs_append w,
    isTouched_cancellingPairs_append (by omega) w⟩⟩
  obtain ⟨L, ⟨hg, strand, hs⟩, hiso⟩ := hw
  obtain ⟨f, hf⟩ := w.exists_labelsPositions hs
  have hclosure : IsClosure (ofWord w) F.toLink :=
    ⟨w, rfl, L, hiso.toLink.symm, hg, strand, hs⟩
  have htop : F.toLink.IsIsotopic w'.closedLink :=
    hclosure.isIsotopic_closedLink.trans
      (BraidWord.isIsotopic_closedLink_of_ofWord_eq hof.symm)
  have hP := w'.isProjectionOf_closedLink
  obtain ⟨hg', strand', hs'⟩ := id hP
  obtain ⟨f', hf'⟩ := w'.exists_labelsPositions hs'
  obtain ⟨e, he⟩ := hiso.exists_framingNumber_eq
  refine ⟨w'.closedLink, hP, (isIsotopic_blackboard_of_framingNumber_eq hg'.immersed htop
    hP.exists_simple_point fun i j => ?_).symm⟩
  rw [h0 i]
  obtain ⟨q, rfl⟩ := hf'.surjective hs' j
  rw [framingNumber_eq_selfExponent hg' hs' hf' q, hof, hself,
    ← framingNumber_eq_selfExponent hg hs hf q]
  exact ((he _).symm.trans (h0 _)).symm

end SpatialFramedLink

end Canon
