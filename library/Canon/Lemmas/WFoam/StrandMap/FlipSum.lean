import Canon.WFoam.ChordSKTG
import Canon.Lemmas.WFoam.Eval.Frame
import Canon.Lemmas.WFoam.SKTG.Chords
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Directed chords on strands

Chords on strands, given by the marks met on each strand, go to the sum of the arrow diagrams
that direct each chord in one of its two ways. The sum for chords stacked on chords is the
product of the sums.

## Main results

* `WFoamB.ArrowAlgebra.flipSum`: the sum of the directed diagrams.
* `WFoamB.ArrowAlgebra.flipSum_mul`: stacking.
-/

namespace WFoamB

open SKTG

variable {n k : ℕ}

/-- The end of a mark, the tail `0` for a wen. -/
def markEnd : Mark → ℕ ⊕ ℕ :=
  Sum.elim id fun _ => Sum.inl 0

theorem endMark_markEnd {z : Mark} (h : z ≠ Mark.wen) :
    endMark (markEnd z) = z := by
  rcases z with (a | a) | ⟨⟩
  exacts [rfl, rfl, absurd rfl h]

theorem lt_of_mem_allMarks {z : Mark} (h : z ∈ allMarks n) :
    z ≠ Mark.wen ∧ Sum.elim id id (markEnd z) < n := by
  obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> exact ⟨fun e => (by cases e), List.mem_range.1 hc⟩

theorem map_flipMark_perm {ms : List Mark} (h : ms.Perm (allMarks n)) (T : Finset ℕ) :
    (ms.map (flipMark T)).Perm (allMarks n) := by
  refine (h.map _).trans ?_
  rw [allMarks, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun c _ => ?_
  change List.Perm [flipMark T (Mark.over c), flipMark T (Mark.under c)] _
  by_cases hc : c ∈ T <;> simp only [flipMark, hc, if_true, if_false]
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

namespace StrandDiagram

/-- The diagram with the ends of the marks `M` on its strands. -/
def ofMarks (M : Fin k → List Mark) : StrandDiagram k :=
  ofWord fun i => (M i).map markEnd

theorem ofMarks_val {M : Fin k → List Mark} (h : ((List.finRange k).flatMap M).Perm (allMarks n)) :
    (ofMarks M).1 = (fun i => (M i).map markEnd) ∧ (ofMarks M).degree = n := by
  have hp : (ArrowWord.ends fun i => (M i).map markEnd).Perm
      ((List.range n).flatMap fun a => [Sum.inl a, Sum.inr a]) := by
    unfold ArrowWord.ends
    rw [← List.map_flatMap]
    refine (h.map _).trans (List.Perm.of_eq ?_)
    rw [allMarks, List.map_flatMap]
    rfl
  have hv := ArrowWord.isValid_of_perm hp
  have e : (ofMarks M).1 = fun i => (M i).map markEnd := ofWord_val hv.2
  exact ⟨e, by unfold degree; rw [e]; exact hv.1⟩

theorem flatMap_map_flipMark_perm {M : Fin k → List Mark}
    (h : ((List.finRange k).flatMap M).Perm (allMarks n)) (T : Finset ℕ) :
    ((List.finRange k).flatMap fun i => (M i).map (flipMark T)).Perm (allMarks n) := by
  rw [← List.map_flatMap]
  exact map_flipMark_perm h T

end StrandDiagram

namespace ArrowAlgebra

open StrandDiagram

variable (K : Type*) [Field K]

/-- The sum over the ways to direct the `n` chords with the marks `M`. -/
noncomputable def flipSum (M : Fin k → List Mark) (n : ℕ) : ArrowAlgebra K k :=
  ∑ T ∈ (Finset.range n).powerset, of K (ofMarks fun i => (M i).map (flipMark T))

variable {K}

theorem flipSum_mem_degreePart {M : Fin k → List Mark}
    (h : ((List.finRange k).flatMap M).Perm (allMarks n)) :
    flipSum K M n ∈ degreePart K k n :=
  Submodule.sum_mem _ fun T _ => Submodule.subset_span
    ⟨_, (ofMarks_val (flatMap_map_flipMark_perm h T)).2, rfl⟩

theorem flipSum_nil : flipSum K (fun _ : Fin k => []) 0 = 1 := by
  rw [flipSum, Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton]
  have h : ofMarks (fun _ : Fin k => (([] : List Mark).map (flipMark ∅))) = 1 := by
    refine Subtype.ext ?_
    rw [(ofMarks_val (n := 0) (by simp [allMarks])).1]
    rfl
  rw [h]
  exact map_one (ArrowAlgebra.mk K k)

/-- **Stacking directed chords.** -/
theorem flipSum_mul {M M' : Fin k → List Mark} {n' : ℕ}
    (h : ((List.finRange k).flatMap M).Perm (allMarks n))
    (h' : ((List.finRange k).flatMap M').Perm (allMarks n')) :
    flipSum K M n * flipSum K M' n' =
      flipSum K (fun i => M i ++ (M' i).map (Mark.map (· + n))) (n + n') := by
  classical
  have hM : ∀ i, ∀ z ∈ M i, z ≠ Mark.wen ∧ Sum.elim id id (markEnd z) < n := fun i z hz =>
    lt_of_mem_allMarks (h.mem_iff.1 (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hz⟩))
  have hM' : ∀ i, ∀ z ∈ M' i, z ≠ Mark.wen ∧ Sum.elim id id (markEnd z) < n' := fun i z hz =>
    lt_of_mem_allMarks (h'.mem_iff.1 (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hz⟩))
  rw [flipSum, flipSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2.image (· + n))
    (fun S => (S.filter (· < n), (S.filter (n ≤ ·)).image (· - n))) (fun p hp => ?_) (fun S hS => ?_)
    (fun p hp => ?_) (fun S hS => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2 ⊢
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · have := Finset.mem_range.1 (h1 hc)
      exact Finset.mem_range.2 (by omega)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have := Finset.mem_range.1 (h2 hd)
      exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_powerset] at hS
    refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun c hc => ?_,
      Finset.mem_powerset.2 fun c hc => ?_⟩
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hc).2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have := Finset.mem_range.1 (hS (Finset.mem_filter.1 hd).1)
      have := (Finset.mem_filter.1 hd).2
      exact Finset.mem_range.2 (by omega)
  · obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1
    refine Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun c => ?_)
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨hc, hlt⟩ => hc.resolve_right fun ⟨d, _, hd⟩ => by omega,
        fun hc => ⟨Or.inl hc, Finset.mem_range.1 (h1 hc)⟩⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, fun hc => ⟨c + n, ⟨Or.inr ⟨c, hc, rfl⟩, by omega⟩, by omega⟩⟩
      rintro ⟨d, ⟨hd | ⟨e, he, rfl⟩, hle⟩, rfl⟩
      · have := Finset.mem_range.1 (h1 hd)
        omega
      · rwa [Nat.add_sub_cancel]
  · refine Finset.ext fun c => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, fun hc => ?_⟩
    · rintro (⟨hc, -⟩ | ⟨d, ⟨e, ⟨he, hle⟩, rfl⟩, rfl⟩)
      · exact hc
      · rwa [Nat.sub_add_cancel hle]
    · rcases Nat.lt_or_ge c n with hlt | hge
      · exact Or.inl ⟨hc, hlt⟩
      · exact Or.inr ⟨c - n, ⟨c, ⟨hc, hge⟩, rfl⟩, Nat.sub_add_cancel hge⟩
  · obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1
    obtain ⟨T, T'⟩ := p
    dsimp only at h1 ⊢
    rw [← of_mul]
    refine congrArg _ (Subtype.ext ?_)
    obtain ⟨v1, d1⟩ := ofMarks_val (flatMap_map_flipMark_perm h T)
    obtain ⟨v2, -⟩ := ofMarks_val (flatMap_map_flipMark_perm h' T')
    change (stack _ _).1 = _
    rw [stack_val, d1, v1, v2]
    have hp' : ((List.finRange k).flatMap fun i => M i ++ (M' i).map (Mark.map (· + n))).Perm
        (allMarks (n + n')) := by
      refine (List.flatMap_append_perm _ M fun i => (M' i).map (Mark.map (· + n))).symm.trans ?_
      rw [← List.map_flatMap]
      refine (h.append (h'.map _)).trans (List.Perm.of_eq ?_)
      simp only [allMarks]
      rw [List.range_add, List.flatMap_append, List.map_flatMap,
        List.flatMap_map]
      simp [Mark.over, Mark.under, Nat.add_comm n]
      rfl
    rw [(ofMarks_val (flatMap_map_flipMark_perm hp' _)).1]
    funext i
    simp only [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun z hz => ?_)
      (List.map_congr_left fun z hz => ?_)
    · obtain ⟨hw, hlt⟩ := hM i z hz
      rcases z with (a | a) | ⟨⟩
      all_goals first | exact absurd rfl hw | skip
      all_goals
        have ha : a ∈ T ∪ T'.image (· + n) ↔ a ∈ T := by
          simp only [Finset.mem_union, Finset.mem_image]
          refine ⟨fun hc => hc.resolve_right fun ⟨d, _, hd⟩ => ?_, Or.inl⟩
          simp only [markEnd, Sum.elim_inl, Sum.elim_inr, id_eq] at hlt
          omega
        first
          | (change markEnd (flipMark T (Mark.over a)) =
              markEnd (flipMark (T ∪ T'.image (· + n)) (Mark.over a))
             simp only [flipMark, ha])
          | (change markEnd (flipMark T (Mark.under a)) =
              markEnd (flipMark (T ∪ T'.image (· + n)) (Mark.under a))
             simp only [flipMark, ha])
    · obtain ⟨hw, -⟩ := hM' i z hz
      rcases z with (a | a) | ⟨⟩
      all_goals first | exact absurd rfl hw | skip
      all_goals
        have ha : a + n ∈ T ∪ T'.image (· + n) ↔ a ∈ T' := by
          simp only [Finset.mem_union, Finset.mem_image]
          refine ⟨fun hc => hc.elim (fun hT => ?_) fun ⟨d, hd, e⟩ => ?_,
            fun hc => Or.inr ⟨a, hc, rfl⟩⟩
          · have := Finset.mem_range.1 (h1 hT)
            omega
          · rwa [show a = d by omega]
        first
          | (change Sum.map (· + n) (· + n) (markEnd (flipMark T' (Mark.over a))) =
              markEnd (flipMark (T ∪ T'.image (· + n)) (Mark.over (a + n)))
             simp only [flipMark, ha])
          | (change Sum.map (· + n) (· + n) (markEnd (flipMark T' (Mark.under a))) =
              markEnd (flipMark (T ∪ T'.image (· + n)) (Mark.under (a + n)))
             simp only [flipMark, ha])
        split_ifs <;> rfl

end ArrowAlgebra

end WFoamB
