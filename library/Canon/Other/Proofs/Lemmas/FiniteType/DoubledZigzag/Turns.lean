import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Paths
import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Values
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice

/-!
# The turns of a doubled zigzag

On the circle of a doubled zigzag a series on the top ends of the first pair of strands may be
moved to the bottom ends of the free pair, and without chords between the nested turns the circle
is that of four strands.

## Main results

* `Canon.FiniteType.DoubledZigzag.glueUnframed_topPair_mul`: moving to the free strands.
* `Canon.FiniteType.DoubledZigzag.glueUnframed_turns`: joining the first pair to the last.
-/

noncomputable section

namespace Canon.FiniteType.DoubledZigzag

open Gluing FramedChordSpace ChordWord

variable {R : Type*} [CommRing R] {i j k : ℕ}

/-- The first pair of strands. -/
def topPair : Fin 2 ↪ Fin 8 := ⟨![0, 1], by decide⟩

/-- The strands at the nested caps. -/
def capStrands : Fin 4 ↪ Fin 8 := ⟨![2, 3, 4, 5], by decide⟩

/-- The strands at the nested cups. -/
def cupStrands : Fin 4 ↪ Fin 8 := ⟨![0, 1, 2, 3], by decide⟩

/-- The strands of the nested cups among the four of the nested turns. -/
def turnCupStrands : Fin 4 ↪ Fin 4 := ⟨![3, 2, 0, 1], by decide⟩

/-- The crossing pair among the four of the nested turns. -/
def turnPair : Fin 2 ↪ Fin 4 := ⟨![3, 2], by decide⟩

/-- The words of a diagram moved along an embedding, given by a table. -/
theorem extendStrands_word {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ} (ι : Fin m ↪ Fin n)
    (w : ChordWord (Skeleton.strands m) α) (g : Fin n → List α)
    (hg : ∀ s, g (ι s) = w.word (.inr s)) (hg' : ∀ c, (∀ s, ι s ≠ c) → g c = []) (c : Fin n) :
    (w.extendStrands ι).word (.inr c) = g c := by
  show Function.extend ι (fun s => w.word (.inr s)) (fun _ => []) c = g c
  by_cases h : ∃ s, ι s = c
  · obtain ⟨s, rfl⟩ := h
    rw [ι.injective.extend_apply, hg]
  · rw [Function.extend_apply' _ _ _ h, hg' c fun s hs => h ⟨s, hs⟩]

/-- A block at the top of the first pair may be put at the bottom of the free pair. -/
theorem glue_stack_topPair (w : FramedChordSpace R (Skeleton.strands 2) i)
    (x : FramedChordSpace R (Skeleton.strands 8) j) :
    degreeCast (add_comm i j) (glue isGluing_doublePath (stack (extendStrands topPair w) x)) =
      glue isGluing_doublePath (stack x (extendStrands freeStrands w)) := by
  induction w using induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | diagram Dw =>
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | diagram Dx =>
  obtain ⟨W, rfl⟩ := ChordDiagram.mk_surjective Dw
  obtain ⟨X, rfl⟩ := ChordDiagram.mk_surjective Dx
  rw [extendStrands_ofDiagram, extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
    ChordDiagram.extendStrands_mk, ← classOf_word_fin, ← classOf_word_fin, ← classOf_word_fin,
    stack_classOf' (Fintype.card_fin _) (Fintype.card_fin _) (W.extendStrands _).count_eq_two
      X.count_eq_two,
    stack_classOf' (Fintype.card_fin _) (Fintype.card_fin _) X.count_eq_two
      (W.extendStrands _).count_eq_two]
  erw [glue_classOf (n := i + j) isGluing_doublePath
      (((W.extendStrands topPair).stack X).word) (by simp)
      ((W.extendStrands topPair).stack X).count_eq_two,
    glue_classOf (n := j + i) isGluing_doublePath
      ((X.stack (W.extendStrands freeStrands)).word) (by simp)
      (X.stack (W.extendStrands freeStrands)).count_eq_two]
  rw [glueClass_circle, glueClass_circle, map_zsmul, degreeCast_classOf]
  have hw : ∀ (ι : Fin 2 ↪ Fin 8) (c : Fin 8), (W.extendStrands ι).word (.inr c) =
      if c = ι 0 then W.word (.inr 0) else if c = ι 1 then W.word (.inr 1) else [] := fun ι c => by
    split_ifs with h₀ h₁
    · subst h₀; exact extendWord_apply ι W.word 0
    · subst h₁; exact extendWord_apply ι W.word 1
    · exact extendWord_eq_nil ι W.word c h₀ h₁
  refine congrArg₂ (· • ·) ?_ (classOf_congr (Equiv.sumComm _ _) fun c => ?_)
  · simp +decide [glueSign_circle, doublePath, ChordWord.stack, hw, topPair, freeStrands]
  · rcases c with c | c
    · refine .of_eq ?_
      simp +decide [doublePath, piece, ChordWord.stack, hw, topPair, freeStrands,
        Function.comp_def]
    · exact c.elim0

/-- Between the nested turns the strands `a` and `c'`, and `a'` and `c`, join up. -/
theorem glue_turns (u : FramedChordSpace R (Skeleton.strands 4) i)
    (w : FramedChordSpace R (Skeleton.strands 2) j)
    (v : FramedChordSpace R (Skeleton.strands 4) k) :
    glue isGluing_doublePath
        (stack (stack (extendStrands capStrands u) (extendStrands topPair w))
          (extendStrands cupStrands v)) =
      glue isGluing_nestedTurnsPath
        (stack (stack u (extendStrands turnPair w)) (extendStrands turnCupStrands v)) := by
  induction u using induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | diagram Du =>
  induction w using induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | diagram Dw =>
  induction v using induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | diagram Dv =>
  obtain ⟨U, rfl⟩ := ChordDiagram.mk_surjective Du
  obtain ⟨W, rfl⟩ := ChordDiagram.mk_surjective Dw
  obtain ⟨V, rfl⟩ := ChordDiagram.mk_surjective Dv
  simp only [extendStrands_ofDiagram, ChordDiagram.extendStrands_mk]
  rw [← classOf_word_fin, ← classOf_word_fin, ← classOf_word_fin, ← classOf_word_fin,
    ← classOf_word_fin, ← classOf_word_fin]
  rw [stack_classOf' (Fintype.card_fin _) (Fintype.card_fin _) (U.extendStrands _).count_eq_two
      (W.extendStrands _).count_eq_two,
    stack_classOf' (Fintype.card_fin _) (Fintype.card_fin _) U.count_eq_two
      (W.extendStrands _).count_eq_two]
  erw [stack_classOf' (i := i + j) (by simp) (Fintype.card_fin _)
      ((U.extendStrands capStrands).stack (W.extendStrands topPair)).count_eq_two
      (V.extendStrands cupStrands).count_eq_two,
    stack_classOf' (i := i + j) (by simp) (Fintype.card_fin _)
      (U.stack (W.extendStrands turnPair)).count_eq_two
      (V.extendStrands turnCupStrands).count_eq_two,
    glue_classOf (n := i + j + k) isGluing_doublePath
      (((U.extendStrands capStrands).stack (W.extendStrands topPair)).stack
        (V.extendStrands cupStrands)).word (by simp)
      (((U.extendStrands capStrands).stack (W.extendStrands topPair)).stack
        (V.extendStrands cupStrands)).count_eq_two,
    glue_classOf (n := i + j + k) isGluing_nestedTurnsPath
      ((U.stack (W.extendStrands turnPair)).stack (V.extendStrands turnCupStrands)).word (by simp)
      ((U.stack (W.extendStrands turnPair)).stack (V.extendStrands turnCupStrands)).count_eq_two]
  rw [glueClass_circle, glueClass_circle]
  have hU := extendStrands_word capStrands U
    ![[], [], U.word (.inr 0), U.word (.inr 1), U.word (.inr 2), U.word (.inr 3), [], []]
    (by intro s; fin_cases s <;> rfl)
    (by intro c hc; fin_cases c <;> simp_all +decide)
  have hW := extendStrands_word topPair W
    ![W.word (.inr 0), W.word (.inr 1), [], [], [], [], [], []]
    (by intro s; fin_cases s <;> rfl)
    (by intro c hc; fin_cases c <;> simp_all +decide [Fin.forall_fin_succ])
  have hV := extendStrands_word cupStrands V
    ![V.word (.inr 0), V.word (.inr 1), V.word (.inr 2), V.word (.inr 3), [], [], [], []]
    (by intro s; fin_cases s <;> rfl)
    (by intro c hc; fin_cases c <;> simp_all +decide [Fin.forall_fin_succ])
  have hW' := extendStrands_word turnPair W ![[], [], W.word (.inr 1), W.word (.inr 0)]
    (by intro s; fin_cases s <;> rfl)
    (by intro c hc; fin_cases c <;> simp_all +decide [Fin.forall_fin_succ])
  have hV' := extendStrands_word turnCupStrands V
    ![V.word (.inr 2), V.word (.inr 3), V.word (.inr 1), V.word (.inr 0)]
    (by intro s; fin_cases s <;> rfl)
    (by intro c hc; fin_cases c <;> simp_all +decide [Fin.forall_fin_succ])
  refine congrArg₂ (· • ·) ?_ (classOf_congr_order fun c => ?_)
  · simp [glueSign_circle, doublePath, nestedTurnsPath, ChordWord.stack, hU, hW, hV, hW', hV',
      pow_add]
    ring
  · rcases c with c | c
    · show List.IsRotated _ _
      simp only [doublePath, nestedTurnsPath, piece, ChordWord.stack, hU, hW, hV, hW', hV',
        List.flatMap_cons, List.flatMap_nil, List.map_append, List.reverse_append, List.map_nil,
        List.reverse_nil, List.append_nil, List.nil_append, List.append_assoc, if_true, if_false,
        Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        List.map_map, Function.comp_def]
      have key : ∀ (a b d e f g h o q r : List ((Fin i ⊕ Fin j) ⊕ Fin k)),
          a ++ (b ++ (d ++ (e ++ (f ++ (g ++ (h ++ (o ++ (q ++ r)))))))) ~r
            e ++ (f ++ (g ++ (h ++ (o ++ (q ++ (r ++ (a ++ (b ++ d)))))))) :=
        fun a b d e f g h o q r => by
          simpa only [List.append_assoc] using List.isRotated_append (l := a ++ b ++ d)
            (l' := e ++ f ++ g ++ h ++ o ++ q ++ r)
      exact key ..
    · exact c.elim0

/-- Renaming the degree does not change the unframed class. -/
theorem toCircle_degreeCast {d d' : ℕ} (h : d = d') (a : FramedChordSpace R Skeleton.circle d) :
    StrandLoop.toCircle d' (degreeCast h a) = StrandLoop.toCircle d a := by
  subst h
  rfl

open ChordSeries in
/-- A series at the top of the first pair may be put at the bottom of the free pair. -/
theorem glueUnframed_topPair_mul (w : ChordSeries R 2) (x : ChordSeries R 8) :
    glueUnframed isGluing_doublePath (ChordSeries.extendStrands topPair w * x) =
      glueUnframed isGluing_doublePath (x * ChordSeries.extendStrands freeStrands w) := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_glueUnframed, gradedComponent_glueUnframed, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [← lof_component, component_extendStrands, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  simp only [← DirectSum.lof_eq_of R, ChordSum.glueUnframed_lof]
  show StrandLoop.toCircle _ (glue _ (stack _ _)) = StrandLoop.toCircle _ (glue _ (stack _ _))
  rw [← glue_stack_topPair]
  exact (toCircle_degreeCast _ _).symm

open ChordSeries in
/-- Series at the nested turns and at the top of the first pair glue along four strands. -/
theorem glueUnframed_turns (u : ChordSeries R 4) (w : ChordSeries R 2) (v : ChordSeries R 4) :
    glueUnframed isGluing_doublePath (ChordSeries.extendStrands capStrands u *
        ChordSeries.extendStrands topPair w * ChordSeries.extendStrands cupStrands v) =
      glueUnframed isGluing_nestedTurnsPath (u * ChordSeries.extendStrands turnPair w *
        ChordSeries.extendStrands turnCupStrands v) := by
  refine GradedCompletion.ext fun n => ?_
  simp only [gradedComponent_glueUnframed, GradedCompletion.component_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [← lof_component, component_extendStrands, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  simp only [← DirectSum.lof_eq_of R, ChordSum.glueUnframed_lof]
  exact congrArg _ (glue_turns _ _ _)

end Canon.FiniteType.DoubledZigzag
