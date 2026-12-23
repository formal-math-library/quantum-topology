import Canon.Lemmas.WFoam.OrientRelation
import Canon.Lemmas.WFoam.ChordRel.Join
import Canon.Lemmas.WFoam.SKTG.Graph

/-!
# An arrow end slides through a directed chord diagram

Close a cut arrow diagram next to a diagram with `k` arrows and sum over the directions of these
arrows. An arrow end `m` of the first diagram moved past the two ends of one of these arrows
changes nothing in the sum: for a head this is 4T, for a tail TC and 4T with the arrow taken in
both directions. With VI at the vertices the values of `m` at the boundary of the second diagram
add up to zero.

## Main definitions

* `WFoamB.ArrowSpace.flipSum`: the sum over the directions of some of the arrows.

## Main results

* `WFoamB.ArrowSpace.flipSum_boundary`: the boundary relation.
-/

namespace WFoamB.ArrowSpace

open Diagram SKTG ArrowFlow ChordRel
open Orientation (around toggle)

variable (K : Type*) [Field K] (o : Bool)

/-- The sum over the directions of the arrows numbered in `B`; zero for a diagram that is not
valid. -/
noncomputable def flipSum (B : Finset ℕ) (X : Diagram Unit) : Raw K o :=
  if X.Valid then ∑ T ∈ B.powerset, of K o (X.mapMarks (flipMark T)) else 0

/-- The numbers of the arrows of `b` placed after those of `A`. -/
def shiftedChords (A b : Diagram Unit) : Finset ℕ :=
  (Finset.range b.chords.length).image (· + A.chords.length)

variable {K o}

/-- The sum does not see the way a diagram is written. -/
theorem flipSum_of_relisted (B : Finset ℕ) {X Y : Diagram Unit} (h : Relisted X Y) :
    flipSum K o B X = flipSum K o B Y := by
  unfold flipSum
  by_cases hX : X.Valid
  · have hY := SKTG.valid_of_relisted h hX
    rw [if_pos hX, if_pos hY]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact Finset.sum_congr rfl fun T _ => Orientation.mk_eq_of_rel (Orientation.valid_flip hX T)
      (Orientation.valid_flip hY T)
      (Or.inl (Same.mapMarks (⟨h1, h2, h3, h4, h5, List.Perm.of_eq h6⟩ : Same X Y) _))
  · rw [if_neg hX, if_neg fun hY => hX (SKTG.valid_of_relisted (relisted_symm h) hY)]

variable {Q : Diagram Unit} {m : Mark} {B : Finset ℕ}

/-- Moving `m` past the two ends of an arrow of `B` changes nothing in the sum. -/
theorem flipSum_pair (hQ : Q.Valid) (hm : m ∈ Q.marks) (hw : m ≠ Mark.wen)
    (hB : ∀ T ∈ B.powerset, flipMark T m = m) {k : ℕ} (hk : k ∈ B) (hkQ : k < Q.chords.length)
    (h1 : m ≠ Mark.over k) (h2 : m ≠ Mark.under k) :
    (flipSum K o B (ArrowRel.reattach Q m (Mark.over k) true) -
        flipSum K o B (ArrowRel.reattach Q m (Mark.over k) false)) +
      (flipSum K o B (ArrowRel.reattach Q m (Mark.under k) true) -
        flipSum K o B (ArrowRel.reattach Q m (Mark.under k) false)) = 0 := by
  have hv := fun b => ArrowFlow.valid_reattach hQ h1 hw (over_ne_wen k) hm
    (over_mem_marks hQ hkQ) b
  have hv' := fun b => ArrowFlow.valid_reattach hQ h2 hw (under_ne_wen k) hm
    (under_mem_marks hQ hkQ) b
  simp only [flipSum, if_pos (hv _), if_pos (hv' _), ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Orientation.mapMarks_reattach (Orientation.flipMark_injective _)]
  refine Eq.trans (Finset.sum_congr rfl (g := fun T =>
    around (K := K) (o := o) (Q.mapMarks (flipMark T)) m (Mark.over k) +
      around (Q.mapMarks (flipMark T)) m (Mark.under k)) fun T hT => ?_) ?_
  · rw [hB T hT]
    by_cases hkT : k ∈ T
    · simp only [flipMark, hkT, if_true, around]
      abel
    · simp only [flipMark, hkT, if_false, around]
  have hg := fun T => Orientation.valid_flip hQ T
  rcases mark_cases m with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · have ha : a < Q.chords.length := hQ.chord_lt hm rfl
    have hak : a ≠ k := fun e => h1 (congrArg Mark.over e)
    rw [Finset.sum_congr rfl fun T _ => by
      rw [Orientation.around_tc (hg T) ha hkQ hak, zero_add]]
    refine Finset.sum_involution (fun T _ => toggle k T) (fun T _ => ?_) (fun T _ _ h => ?_)
      (fun T hT => ?_) fun T _ => Orientation.toggle_toggle k T
    · have e : Q.mapMarks (flipMark (toggle k T)) =
          (Q.mapMarks (flipMark T)).swapMarks (Mark.over k) (Mark.under k) := by
        rw [swapMarks, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
          ChordRel.mapMarks_eq_bindMarks,
          Orientation.bindMarks_bindMarks]
        congr 1
        funext z
        rw [List.flatMap_singleton, Orientation.flipMark_swap]
      rw [e]
      exact Orientation.around_swap (hg T) ha hkQ hak (e ▸ hg _)
    · have := congrArg (k ∈ ·) h
      simp [Orientation.mem_toggle] at this
    · rw [Finset.mem_powerset] at hT ⊢
      intro x hx
      rw [Orientation.mem_toggle] at hx
      split_ifs at hx with e
      · exact e ▸ hk
      · exact hT hx
  · exact Finset.sum_eq_zero fun T _ => Orientation.around_add_eq_zero (hg T)
      (hQ.chord_lt hm rfl) hkQ fun e => h2 (congrArg Mark.under e)
  · exact absurd rfl hw

/-- VI at a vertex, summed over the directions. -/
theorem flipSum_vi (hQ : Q.Valid) (hm : m ∈ Q.marks) (hw : m ≠ Mark.wen)
    (hB : ∀ T ∈ B.powerset, flipMark T m = m) {v : ℕ} (hv : v < Q.vertices.length) :
    ∑ l : Leg, ((if Q.isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
      flipSum K o B (Diagram.insertAt (End.leg v l) m (Q.bindMarks (rmF m))) = 0 := by
  have hI := fun l : Leg => valid_insertAt_rmF hQ hw hm (hQ.exists_strand_leg hv l)
  simp only [flipSum, if_pos (hI _), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hρ := Orientation.flipMark_injective T
  have h0 := Orientation.mk_formalSum_rel (K := K) (o := o)
    (ts := ArrowRel.viTerms (Q.mapMarks (flipMark T)) v m) (by
      unfold ArrowRel
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨_, v, _, Orientation.valid_flip hQ T,
        Finset.mem_range.2 hv, ?_, hw, rfl⟩)))
      rw [marks_mapMarks, ← hB T hT]
      exact List.mem_map_of_mem hm)
  refine Eq.trans ?_ h0
  simp only [ArrowRel.viTerms, List.map_map]
  rw [Fin.sum_univ_three]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Function.comp_apply, ← add_assoc]
  have e : ∀ l : Leg, ((if Q.isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
      of K o ((Diagram.insertAt (End.leg v l) m (Q.bindMarks (rmF m))).mapMarks (flipMark T)) =
      ((if (Q.mapMarks (flipMark T)).isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
        of K o (Diagram.insertAt (End.leg v l) m
          ((Q.mapMarks (flipMark T)).bindMarks fun e => if e = m then [] else [e])) := by
    intro l
    have ho : (Q.mapMarks (flipMark T)).isOut (End.leg v l) = Q.isOut (End.leg v l) := by
      unfold isOut strandInto
      change (List.find? _ (Q.strands.map _)).isSome = _
      rw [List.find?_map, Option.isSome_map]
      rfl
    rw [ho, Orientation.mapMarks_insertAt, hB T hT]
    unfold rmF
    rw [Orientation.mapMarks_drop hρ, hB T hT]
  simp only [e]
  rfl

variable {P : Closing} {A b : Diagram Unit}

/-- The mark that is left out is no end of the arrows of the second diagram. -/
theorem flipMark_eq_self_of_shiftedChords (hb : b.Valid) (hQC : Q.bindMarks (rmF m) =
    P.finish (Diagram.juxt A b)) {T : Finset ℕ} (hT : T ∈ (shiftedChords A b).powerset) :
    flipMark T m = m := by
  have hmC : m ∉ (Diagram.juxt A b).marks := fun h => by
    have h' := (P.marks_finish_perm _).mem_iff.2 h
    rw [← hQC, marks_bindMarks, flatMap_rmF] at h'
    simpa using (List.mem_filter.1 h').2
  have hin : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ∈ (Diagram.juxt A b).marks := fun z hz =>
    (marks_juxt_perm A b).mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hz))
  rcases mark_cases m with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · refine if_neg fun ha => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hT ha)
    exact hmC (hin _ (over_mem_marks hb (Finset.mem_range.1 hc)))
  · refine if_neg fun ha => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hT ha)
    exact hmC (hin _ (under_mem_marks hb (Finset.mem_range.1 hc)))
  · rfl

/-- **The boundary relation**: summed over the directions of the arrows of the second diagram,
the values of `m` at the boundary of that diagram add up to zero. -/
theorem flipSum_boundary (hJ : JoinsAt P A b) (hb : b.Valid) (hbc : b.caps = 0)
    (hbw : Mark.wen ∉ b.marks) (hQ : Q.Valid) (hm : m ∈ Q.marks) (hw : m ≠ Mark.wen)
    (hQC : Q.bindMarks (rmF m) = P.finish (Diagram.juxt A b)) :
    (((List.range b.ends).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => flipSum K o (shiftedChords A b) (P.finish X))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m (Diagram.juxt A b))).sum =
      0 := by
  have hB := fun T => flipMark_eq_self_of_shiftedChords (T := T) hb hQC
  have hne : ∀ z ∈ (Diagram.juxt A b).marks, m ≠ z := fun z hz e => by
    have h' := (P.marks_finish_perm _).mem_iff.2 hz
    rw [← hQC, marks_bindMarks, flatMap_rmF] at h'
    exact (by simpa using (List.mem_filter.1 h').2 : z ≠ m) e.symm
  exact ChordRel.boundary (K := K) _ (fun _ _ => flipSum_of_relisted _) hJ hb hbc hbw hQ hQC
    (fun c hc h1 h2 hlt => flipSum_pair hQ hm hw hB
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 hc)) hlt (hne _ h1) (hne _ h2))
    fun v hv => flipSum_vi hQ hm hw hB hv

end WFoamB.ArrowSpace
