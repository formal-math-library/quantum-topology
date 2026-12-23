import Canon.Lemmas.WFoam.SKTG.AssociatorValue
import Canon.Lemmas.WFoam.Structure.Components
import Canon.Lemmas.Jacobi.Wheeling.KVTransport

/-!
# The image under `α` of horizontal chords on the right associator

Horizontal chords on the three middle edges of the right associator are sent by `α` to the same
words in the sums of the two arrows between two of the three strands, inserted in the frame of
the associator. So by the value of an expansion on the right associator, compatibility there is
an equation between series on three strands.

## Main results

* `WFoamB.SKTG.mk_alphaLin_wordDiagram`: the image of a series of horizontal chords.
* `WFoamB.SKTG.forall_mk_alphaLin_eq_value_iff`: the equation of the associator.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace
open IsFoamOf (toFoam)
open IsHorizontalSeries (wordDiagram strandWord)
open GradedCompletion (component)

namespace SKTG

/-- A mark as a letter of a diagram on strands. -/
def markLetter : Mark → ℕ ⊕ ℕ
  | Mark.over c => Sum.inl c
  | Mark.under c => Sum.inr c
  | Mark.wen => Sum.inl 0

/-- The words on three strands of the horizontal chords of `w`, each chord directed from its
mark `Mark.over` unless its number is in `T`. -/
def directedWord (T : Finset ℕ) (w : List (Fin 3)) (k : Fin 3) : List (ℕ ⊕ ℕ) :=
  (strandWord k w).map (markLetter ∘ flipMark T)

theorem strandWord_concat (k : Fin 3) (w : List (Fin 3)) (a : Fin 3) :
    strandWord k (w ++ [a]) = strandWord k w ++
      if (![0, 0, 1] : Fin 3 → Fin 3) a = k then [Mark.over w.length]
      else if (![1, 2, 2] : Fin 3 → Fin 3) a = k then [Mark.under w.length] else [] := by
  unfold strandWord
  rw [List.zipIdx_append, List.filterMap_append, Nat.zero_add]
  congr 1
  simp only [List.zipIdx_singleton, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

theorem strandWord_mem {k : Fin 3} {w : List (Fin 3)} {x : Mark} (h : x ∈ strandWord k w) :
    ∃ c < w.length, x = Mark.over c ∨ x = Mark.under c := by
  induction w using List.reverseRecOn with
  | nil => simp [strandWord] at h
  | append_singleton w a ih =>
    rw [strandWord_concat, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨c, hc, e⟩ := ih h
      exact ⟨c, by simp; omega, e⟩
    · refine ⟨w.length, by simp, ?_⟩
      split_ifs at h <;> simp at h <;> simp [h]

/-- The words with the number `m` added to the set of turned chords change only at it. -/
theorem directedWord_insert (T : Finset ℕ) (w : List (Fin 3)) (k : Fin 3) :
    directedWord (Insert.insert w.length T) w k = directedWord T w k := by
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨c, hc, rfl | rfl⟩ := strandWord_mem hx <;>
    simp [flipMark, Finset.mem_insert, Nat.ne_of_lt hc]

/-- One more chord. -/
theorem directedWord_concat {T : Finset ℕ} {w : List (Fin 3)} (hT : w.length ∉ T) (a : Fin 3)
    (k : Fin 3) :
    directedWord T (w ++ [a]) k = directedWord T w k ++
        ((StrandDiagram.arrow ((![0, 0, 1] : Fin 3 → Fin 3) a)
          ((![1, 2, 2] : Fin 3 → Fin 3) a)).1 k).map
            (Sum.map (· + w.length) (· + w.length)) ∧
      directedWord (Insert.insert w.length T) (w ++ [a]) k = directedWord T w k ++
        ((StrandDiagram.arrow ((![1, 2, 2] : Fin 3 → Fin 3) a)
          ((![0, 0, 1] : Fin 3 → Fin 3) a)).1 k).map
            (Sum.map (· + w.length) (· + w.length)) := by
  have h1 : ∀ S, directedWord S (w ++ [a]) k = directedWord S w k ++
      (if (![0, 0, 1] : Fin 3 → Fin 3) a = k then [Mark.over w.length]
      else if (![1, 2, 2] : Fin 3 → Fin 3) a = k then [Mark.under w.length] else []).map
        (markLetter ∘ flipMark S) := fun S => by
    rw [directedWord, strandWord_concat, List.map_append]
    rfl
  have hv : ∀ i j : Fin 3, i ≠ j → (StrandDiagram.arrow i j).1 = fun l =>
      if l = i then [Sum.inl 0] else if l = j then [Sum.inr 0] else [] := by decide
  have hne : (![0, 0, 1] : Fin 3 → Fin 3) a ≠ (![1, 2, 2] : Fin 3 → Fin 3) a := by
    clear h1; revert a; decide
  rw [h1, h1, directedWord_insert, hv _ _ hne, hv _ _ hne.symm]
  fin_cases a <;> fin_cases k <;> simp [flipMark, markLetter, hT]

variable {K : Type*} [Field K]

/-- The directed words are diagrams, and their sum is the product of the letters. -/
theorem prod_chord_eq_sum (x : Fin 3 → ArrowAlgebra K 3)
    (hx : ∀ i, x i = ArrowAlgebra.of K (StrandDiagram.arrow ((![0, 0, 1] : Fin 3 → Fin 3) i)
        ((![1, 2, 2] : Fin 3 → Fin 3) i)) +
      ArrowAlgebra.of K (StrandDiagram.arrow ((![1, 2, 2] : Fin 3 → Fin 3) i)
        ((![0, 0, 1] : Fin 3 → Fin 3) i)))
    (w : List (Fin 3)) :
    (∀ T ∈ (Finset.range w.length).powerset, ArrowWord.IsValid (directedWord T w) ∧
        ArrowWord.degree (directedWord T w) = w.length) ∧
      (w.map x).prod = ∑ T ∈ (Finset.range w.length).powerset,
        ArrowAlgebra.of K (StrandDiagram.ofWord (directedWord T w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun T _ => ⟨?_, ?_⟩, ?_⟩
    · simp [ArrowWord.IsValid, ArrowWord.ends, ArrowWord.degree, directedWord, strandWord]
    · simp [ArrowWord.ends, ArrowWord.degree, directedWord, strandWord]
    · simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero,
        Finset.powerset_empty, Finset.sum_singleton]
      rw [ArrowAlgebra.of, show StrandDiagram.ofWord (directedWord ∅ []) = (1 : StrandDiagram 3)
        by decide, ← MonoidAlgebra.one_def, map_one]
  | append_singleton w a ih =>
    obtain ⟨hv, hs⟩ := ih
    have hdeg : ∀ i j : Fin 3, i ≠ j → (StrandDiagram.arrow i j).degree = 1 := by decide
    have hne : (![0, 0, 1] : Fin 3 → Fin 3) a ≠ (![1, 2, 2] : Fin 3 → Fin 3) a := by
      revert a; decide
    -- the two diagrams over one directed word
    have key : ∀ T ∈ (Finset.range w.length).powerset, ∀ (T' : Finset ℕ) (i j : Fin 3), i ≠ j →
        (∀ k, directedWord T' (w ++ [a]) k = directedWord T w k ++
          ((StrandDiagram.arrow i j).1 k).map (Sum.map (· + w.length) (· + w.length))) →
        (ArrowWord.IsValid (directedWord T' (w ++ [a])) ∧
          ArrowWord.degree (directedWord T' (w ++ [a])) = w.length + 1) ∧
        ArrowAlgebra.of K (StrandDiagram.ofWord (directedWord T' (w ++ [a]))) =
          ArrowAlgebra.of K (StrandDiagram.ofWord (directedWord T w)) *
            ArrowAlgebra.of K (StrandDiagram.arrow i j) := by
      intro T hT T' i j hij e
      obtain ⟨hval, hd⟩ := hv T hT
      have e' : (StrandDiagram.stack (StrandDiagram.ofWord (directedWord T w))
          (StrandDiagram.arrow i j)).1 = directedWord T' (w ++ [a]) := by
        rw [StrandDiagram.stack_val]
        funext k
        rw [e k, StrandDiagram.degree, StrandDiagram.ofWord_val hval, hd]
      refine ⟨⟨e' ▸ (StrandDiagram.stack _ _).2, ?_⟩, ?_⟩
      · rw [← e']
        refine (StrandDiagram.degree_stack _ _).trans ?_
        rw [hdeg i j hij, StrandDiagram.degree, StrandDiagram.ofWord_val hval, hd]
      · rw [← ArrowAlgebra.of_mul]
        refine congrArg _ (Subtype.ext ?_)
        rw [StrandDiagram.ofWord_val (e' ▸ (StrandDiagram.stack _ _).2)]
        exact e'.symm
    have hnot : ∀ T ∈ (Finset.range w.length).powerset, w.length ∉ T := fun T hT h => by
      simpa using Finset.mem_powerset.1 hT h
    have key₁ := fun T hT => key T hT T _ _ hne fun k => (directedWord_concat (hnot T hT) a k).1
    have key₂ := fun T hT =>
      key T hT (Insert.insert w.length T) _ _ hne.symm fun k => (directedWord_concat (hnot T hT) a k).2
    have hl : (w ++ [a]).length = w.length + 1 := by simp
    refine ⟨fun T hT => ?_, ?_⟩
    · rw [hl, Finset.range_add_one, Finset.powerset_insert, Finset.mem_union,
        Finset.mem_image] at hT
      rw [hl]
      rcases hT with hT | ⟨S, hS, rfl⟩
      exacts [(key₁ T hT).1, (key₂ S hS).1]
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hs, hl,
        Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hx, mul_add, (key₁ T hT).2, (key₂ T hT).2]

/-- The directed chords on the middle edges of the right associator. -/
theorem fillIn_directedWord {w : List (Fin 3)} {T : Finset ℕ}
    (h : ArrowWord.IsValid (directedWord T w))
    (hd : ArrowWord.degree (directedWord T w) = w.length) :
    (StrandDiagram.ofWord (directedWord T w)).fillIn associatorFrame =
      (toFoam (wordDiagram w)).mapMarks (flipMark T) := by
  have he : ∀ k, (directedWord T w k).map endMark = (strandWord k w).map (flipMark T) := fun k => by
    rw [directedWord, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨c, -, rfl | rfl⟩ := strandWord_mem hx <;>
      · simp only [Function.comp_apply, flipMark]
        split_ifs <;> rfl
  rw [StrandDiagram.fillIn, StrandDiagram.degree, StrandDiagram.ofWord_val h, hd]
  simp only [he]
  simp only [Diagram.reword, associatorFrame, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- The chords of a word on the middle edges of the right associator form a chord diagram. -/
theorem isChordDiagram_wordDiagram {w : List (Fin 3)}
    (h : ArrowWord.IsValid (directedWord ∅ w))
    (hd : ArrowWord.degree (directedWord ∅ w) = w.length) :
    ChordRel.IsChordDiagram (wordDiagram w) := by
  have hwen : ∀ k, Mark.wen ∉ strandWord k w := fun k hk => by
    obtain ⟨c, -, e | e⟩ := strandWord_mem hk <;> exact absurd e (by simp [Mark.wen, Mark.over,
      Mark.under])
  have hm : (wordDiagram w).marks = strandWord 2 w ++ (strandWord 0 w ++ strandWord 1 w) := by
    simp [Diagram.marks, Diagram.words, wordDiagram, Diagram.mk, Diagram.strands, Diagram.loops]
  refine ⟨⟨(show (wordDiagram []).HasSkeleton by unfold HasSkeleton; decide :), ?_⟩, rfl, ?_,
    Or.inr rfl⟩
  · rw [List.filter_eq_self.2 fun x hx => decide_eq_true (p := x ≠ Mark.wen) fun e => ?_, hm,
      show (wordDiagram w).chords.length = w.length from List.length_replicate]
    · have he : ∀ k, (directedWord ∅ w k).map endMark = strandWord k w := fun k => by
        rw [directedWord, List.map_map]
        refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
        obtain ⟨c, -, rfl | rfl⟩ := strandWord_mem hx <;> simp [flipMark, markLetter, endMark]
      have hp := h.map endMark
      rw [hd, ArrowWord.ends, List.map_flatMap, List.map_flatMap] at hp
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, he] at hp
      refine List.Perm.trans ?_ hp
      exact List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _))
    · subst e
      rw [hm, List.mem_append, List.mem_append] at hx
      rcases hx with hx | hx | hx <;> exact hwen _ hx
  · rw [hm, List.mem_append, List.mem_append]
    rintro (hx | hx | hx) <;> exact hwen _ hx

/-- **The image of a series of horizontal chords on the right associator** is the series in the
sums of the two arrows, inserted in the frame of the associator. -/
theorem mk_alphaLin_wordDiagram (o : Bool) {y : Fin 3 → ArrowAlgebra.degreePart K 3 1}
    (hy : ∀ i, (y i : ArrowAlgebra K 3) =
      ArrowAlgebra.of K (StrandDiagram.arrow ((![0, 0, 1] : Fin 3 → Fin 3) i)
          ((![1, 2, 2] : Fin 3 → Fin 3) i)) +
        ArrowAlgebra.of K (StrandDiagram.arrow ((![1, 2, 2] : Fin 3 → Fin 3) i)
          ((![0, 0, 1] : Fin 3 → Fin 3) i)))
    (Φ : KV.Ass K (Fin 3)) (m : ℕ) :
    ArrowSpace.mk K o (IsCompatible.alphaLin K (∑ w : Fin m → Fin 3,
        KV.Ass.coeff (List.ofFn w) Φ •
          ChordRel.chordSum K [(1, wordDiagram (List.ofFn w))])) =
      fillSeries K o associatorFrame (KV.Ass.evalGen y Φ) m := by
  change _ = fill K o associatorFrame (component (ArrowAlgebra.degreePart K 3) m _)
  rw [KV.Ass.component_evalGen, map_sum, map_sum]
  refine Eq.trans ?_ (congrArg (fill K o associatorFrame) (StrandWords.map_eq_sum_repr
    (FreeAlgebra.lift K fun i => (y i : ArrowAlgebra K 3)).toLinearMap
    (KV.Ass.component_mem m Φ))).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, AlgHom.toLinearMap_apply, FreeAlgebra.basisFreeMonoid_apply,
    FreeMonoid.lift_apply, FreeMonoid.toList_ofList, map_list_prod, List.map_map,
    KV.Ass.coeff_eq_repr_component, List.length_ofFn]
  obtain ⟨hv, hs⟩ := prod_chord_eq_sum (fun i => (y i : ArrowAlgebra K 3)) hy (List.ofFn v)
  rw [show ((FreeAlgebra.lift K fun i => (y i : ArrowAlgebra K 3)) ∘ FreeAlgebra.ι K) =
    fun i => (y i : ArrowAlgebra K 3) from funext fun i => FreeAlgebra.lift_ι_apply _ i, hs,
    map_smul, map_smul, map_sum, IsCompatible.alphaLin]
  congr 1
  have h0 : (∅ : Finset ℕ) ∈ (Finset.range (List.ofFn v).length).powerset :=
    Finset.empty_mem_powerset _
  have hc := isChordDiagram_wordDiagram (hv ∅ h0).1 (hv ∅ h0).2
  rw [show ChordRel.chordSum K [(1, wordDiagram (List.ofFn v))] =
      Finsupp.single (⟨_, hc⟩ : ChordRel.Diag) 1 from ChordRel.chordSum_singleton ⟨_, hc⟩,
    Finsupp.linearCombination_single, one_smul, map_sum]
  rw [show (wordDiagram (List.ofFn v)).chords.length = (List.ofFn v).length from
    List.length_replicate]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [fill_of K o isFrame_associatorFrame, fillIn_directedWord (hv T hT).1 (hv T hT).2]
  rfl

/-- **The equation of the associator**: for the boxes of a vertex series `V` the value on the
right associator is the image of the chords of `Φ` exactly when
`V₁₂ V₍₁₂₎₃ Φ = V₂₃ V₁₍₂₃₎` as series on three strands. -/
theorem forall_mk_alphaLin_eq_value_iff [CharZero K] (o : Bool)
    {y : Fin 3 → ArrowAlgebra.degreePart K 3 1}
    (hy : ∀ i, (y i : ArrowAlgebra K 3) =
      ArrowAlgebra.of K (StrandDiagram.arrow ((![0, 0, 1] : Fin 3 → Fin 3) i)
          ((![1, 2, 2] : Fin 3 → Fin 3) i)) +
        ArrowAlgebra.of K (StrandDiagram.arrow ((![1, 2, 2] : Fin 3 → Fin 3) i)
          ((![0, 0, 1] : Fin 3 → Fin 3) i)))
    {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1) (Φ : KV.Ass K (Fin 3)) :
    (∀ m, ArrowSpace.mk K o (IsCompatible.alphaLin K (∑ w : Fin m → Fin 3,
        KV.Ass.coeff (List.ofFn w) Φ •
          ChordRel.chordSum K [(1, wordDiagram (List.ofFn w))])) =
          value K o (BoxValues.standard (fun _ => V) C)
            (toFoam (associatorDiagram : Diagram Bool)) m) ↔
      placeSeries K ![0, 1] (by decide) V * cableSeries K ![0, 0, 1] V * KV.Ass.evalGen y Φ =
        placeSeries K ![1, 2] (by decide) V * cableSeries K ![0, 1, 1] V := by
  set W := vertexSeries K V false true true with hW
  have h1 : V * W = 1 := by
    rw [hW, vertexSeries, if_neg Bool.false_ne_true,
      show (![true, true] : Fin 2 → Bool) = fun _ => true by decide]
    exact hV.unitary
  have h2 : W * V = 1 := by
    obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one _ hV.component_zero
    rw [← hu] at h1 ⊢
    rw [Units.eq_inv_of_mul_eq_one_left h1, Units.inv_mul]
  simp only [mk_alphaLin_wordDiagram o hy, value_toFoam_associatorDiagram, ← hW]
  rw [← funext_iff, (fillSeries_associatorFrame_injective o).eq_iff]
  constructor <;> intro h
  · rw [h]
    simp only [← mul_assoc]
    rw [mul_assoc (placeSeries K ![(0 : Fin 3), 1] (by decide) V), ← map_mul, h1, map_one,
      mul_one, ← map_mul, h1, map_one, one_mul]
  · rw [mul_assoc, ← h]
    simp only [← mul_assoc]
    rw [mul_assoc (cableSeries K ![(0 : Fin 2), 0, 1] W), ← map_mul, h2, map_one, mul_one,
      ← map_mul, h2, map_one, one_mul]

end SKTG

end WFoamB
