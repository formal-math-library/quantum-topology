import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide

/-!
# Chords slide off caps

Turning a gluing upside down, by reversing the words on the strands and running through every
strand the other way, does not change the glued class, so what holds for cups holds for caps.
-/

noncomputable section

namespace Canon.FiniteType

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {R : Type*}
  [CommRing R] {n m m' k i j : ℕ}

namespace Gluing

variable {p : Fin k → List (Fin m × Bool)}

/-- The gluing that runs through every strand the other way. -/
def flip (p : Fin k → List (Fin m × Bool)) (c : Fin k) : List (Fin m × Bool) :=
  (p c).map fun x => (x.1, !x.2)

theorem IsGluing.flip (hp : IsGluing p) : IsGluing (Gluing.flip p) := fun s => by
  simpa [Gluing.flip, List.map_map, Function.comp_def] using hp s

/-- Some circle runs up the strand `s` and then down the strand `s'`. -/
def IsCap (p : Fin k → List (Fin m × Bool)) (s s' : Fin m) : Prop :=
  ∃ c Q, p c ~r (s, true) :: (s', false) :: Q

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem IsCap.flip {s s' : Fin m} (h : IsCap p s s') : IsCup (Gluing.flip p) s s' := by
  obtain ⟨c, Q, hc⟩ := h
  exact ⟨c, Q.map fun x => (x.1, !x.2), by simpa [Gluing.flip] using hc.map fun x => (x.1, !x.2)⟩

omit [Fintype β] [DecidableEq β] in
/-- Upside down the glued class is the same. -/
theorem glueClass_flip (hp : IsGluing p) {v : (Skeleton.strands m).Component → List α}
    (hv : ∀ a, ∑ c, (v c).count a = 2) :
    glueClass R n (Gluing.flip p) (fun c => (v c).reverse) = glueClass R n p v := by
  have hpar : ∀ (b : Bool) (l : ℕ), (if (!b) then (1 : ℤ) else (-1) ^ l) =
      (if b then 1 else (-1) ^ l) * (-1) ^ l := fun b l => by
    cases b
    · rw [Bool.not_false, if_pos rfl, if_neg Bool.false_ne_true, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · simp
  have hlen : ∑ s, (v (.inr s)).length = ∑ a : α, 2 := by
    calc ∑ s, (v (.inr s)).length = ∑ s, ∑ a, (v (.inr s)).count a :=
          Finset.sum_congr rfl fun s _ => by
            rw [← List.sum_toFinset_count_eq_length]
            exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
              List.count_eq_zero.2 fun h => ha (List.mem_toFinset.2 h)
      _ = ∑ a : α, 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by simpa [Fintype.sum_sum_type] using hv a
  have hsign : glueSign (Gluing.flip p) (fun c => (v c).reverse) = glueSign p v := by
    have e1 : glueSign (Gluing.flip p) (fun c => (v c).reverse) =
        glueSign p v * ∏ c, ((p c).map fun x => (-1 : ℤ) ^ (v (.inr x.1)).length).prod := by
      rw [glueSign, glueSign, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Gluing.flip, List.map_map, ← List.prod_map_mul]
      exact congrArg List.prod (List.map_congr_left fun x _ => by simpa using hpar x.2 _)
    have e2 : ∀ l : List (Fin m × Bool), (l.map fun x => (-1 : ℤ) ^ (v (.inr x.1)).length).prod =
        (-1) ^ (l.map fun x => (v (.inr x.1)).length).sum := fun l => by
      induction l with
      | nil => simp
      | cons x l ih => simp [pow_add, ih]
    rw [e1]
    simp only [e2, Finset.prod_pow_eq_pow_sum]
    rw [hp.sum_pieces fun s => (v (.inr s)).length, hlen, Finset.sum_const, smul_eq_mul, mul_comm,
      pow_mul, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  rw [glueClass, glueClass, hsign]
  refine congrArg _ (ChordWord.classOf_congr_order fun c => .of_eq ?_)
  rcases c with c | c
  · simp only [glueWord, Sum.elim_inl, Gluing.flip, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    simp only [piece]
    cases x.2 <;> simp
  · exact c.elim0

end Gluing

namespace FramedChordSpace

open Gluing ChordWord

variable {p : Fin k → List (Fin m × Bool)}

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- Reversing the ends lifted reverses the lifts. -/
theorem liftEnds_reverse {γ : Type*} (f : Fin m → Fin m') (L : List (Fin m' × γ)) :
    liftEnds f L.reverse = (liftEnds f L).map fun e s => (e s).reverse := by
  induction L with
  | nil => simp [liftEnds]
  | cons x L ih =>
    obtain ⟨t, a⟩ := x
    rw [List.reverse_cons, liftEnds_append, ih]
    simp only [liftEnds, Multiset.singleton_bind, Multiset.bind_map, Multiset.map_map,
      Multiset.map_bind]
    rw [Multiset.bind_map_comm]
    refine Multiset.bind_congr fun e _ => Multiset.map_congr rfl fun s _ => funext fun u => ?_
    by_cases hu : u = s
    · subst hu; simp
    · simp [hu]

/-- A pulled-back diagram above another one glues to the sum over its lifts. -/
theorem glue_stack_pullSum_top (hp : IsGluing p) (f : Fin m → Fin m')
    (w : ChordWord (Skeleton.strands m') (Fin i)) (u : ChordWord (Skeleton.strands m) (Fin j)) :
    glue hp (stack (pullStrands f (ofDiagram R (.mk w))) (ofDiagram R (.mk u))) =
      ((lifts f w.word).map fun v => glueClass R (i + j) p fun c =>
        (u.word c).map (.inr : Fin j → Fin i ⊕ Fin j) ++ (v c).map .inl).sum := by
  rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk,
    ← LinearMap.flip_apply (stack (i := i) (j := j)), map_multiset_sum, map_multiset_sum,
    Multiset.map_map, Multiset.map_map, ← classOf_word_fin u]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv => ?_)
  rw [Function.comp_apply, Function.comp_apply, LinearMap.flip_apply,
    stack_classOf (fun b => (count_lifts hv b).trans (w.count_eq_two b)) u.count_eq_two]
  refine glue_classOf hp _ (by simp) fun b => ?_
  rcases b with b | b
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans
      ((count_lifts hv b).trans (w.count_eq_two b))
    exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (u.count_eq_two b)
    exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1

/-- A diagram pulled back along `f` and placed under caps glues to zero if one of its ends lies on
a strand that `f` replaces by strands paired off by caps. -/
theorem glue_pullStrands_stack_eq_zero (hp : IsGluing p) (f : Fin m → Fin m')
    (w : ChordWord (Skeleton.strands m') (Fin i)) (s₀ : Fin m') (hw : w.word (.inr s₀) ≠ [])
    (x : FramedChordSpace R (Skeleton.strands m) j) (τ : Fin m → Fin m)
    (hτ : ∀ s, f s = s₀ → f (τ s) = s₀ ∧ τ (τ s) = s ∧ τ s ≠ s ∧
      (IsCap p s (τ s) ∨ IsCap p (τ s) s)) :
    glue hp (stack (pullStrands f (ofDiagram R (.mk w))) x) = 0 := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
    obtain ⟨a, l, hl⟩ : ∃ a l, (w.word (.inr s₀)).reverse = a :: l :=
      List.exists_cons_of_ne_nil (by simpa using hw)
    rw [List.reverse_eq_iff, List.reverse_cons] at hl
    obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem (List.mem_finRange s₀)
    have hnd := List.nodup_finRange m'
    rw [hS, List.nodup_append] at hnd
    obtain ⟨-, hnd₂, hdis⟩ := hnd
    let tag : Fin m' → List (Fin m' × Fin i) := fun s => (w.word (.inr s)).map fun b => (s, b)
    let A : List (Fin m' × Fin i) := S₁.flatMap tag ++ l.reverse.map fun b => (s₀, b)
    let B : List (Fin m' × Fin i) := S₂.flatMap tag
    have hends : ends w.word = (A ++ [(s₀, a)]) ++ B := by
      simp [ends, hS, hl, A, B, tag]
    have hlift : liftEnds f (ends w.word) =
        (liftEnds f ((s₀, a) :: (B ++ A).reverse)).map fun e s => (e s).reverse := by
      rw [← liftEnds_reverse, hends]
      refine (liftEnds_append_comm fun s hs hs' => ?_).trans (by simp [List.append_assoc])
      simp only [A, B, tag, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map,
        Function.comp_apply, List.map_cons, List.mem_cons, List.map_append, List.mem_append,
        List.map_nil, List.not_mem_nil, or_false] at hs hs'
      obtain ⟨t', ht', b', -, h'⟩ := hs'
      rcases hs with ((⟨t, ht, b, -, h⟩ | ⟨b, -, h⟩) | h)
      · exact hdis t ht t' (List.mem_cons_of_mem _ ht') (h.trans h'.symm)
      · exact (List.nodup_cons.1 hnd₂).1 ((h.trans h'.symm) ▸ ht')
      · exact (List.nodup_cons.1 hnd₂).1 ((h.symm.trans h'.symm) ▸ ht')
    rw [glue_stack_pullSum_top hp f w u, lifts, hlift, Multiset.map_map, Multiset.map_map]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_))
      (sum_liftEnds_cups_eq_zero (R := R) (n := i + j) (α := Fin j) (β := Fin i)
        hp.flip f s₀ a (B ++ A).reverse τ (fun s => (u.word (.inr s)).reverse)
        fun s hs => ?_)
    · simp only [Function.comp_apply]
      rw [← glueClass_map (Equiv.sumComm (Fin i) (Fin j))]
      refine Eq.trans (glueClass_flip hp fun b => ?_).symm
        (congrArg (glueClass R (i + j) (Gluing.flip p)) (funext fun c => ?_))
      · have hv : (Sum.elim (fun c => c.elim0) fun s => (e s).reverse :
            (Skeleton.strands m).Component → List (Fin i)) ∈ lifts f w.word :=
          Multiset.mem_map_of_mem _ (hlift ▸ Multiset.mem_map_of_mem _ he)
        have e₁ : (Sum.swap ∘ Sum.inr : Fin j → Fin j ⊕ Fin i) = Sum.inl := rfl
        have e₂ : (Sum.swap ∘ Sum.inl : Fin i → Fin j ⊕ Fin i) = Sum.inr := rfl
        rcases b with b | b
        · refine (Finset.sum_congr rfl fun c _ => ?_).trans (u.count_eq_two b)
          rcases c with c | c
          · exact c.elim0
          · simp [List.count_append, List.map_reverse, e₁, e₂, count_map Sum.inl_injective,
              List.count_eq_zero]
        · refine (Finset.sum_congr rfl fun c _ => ?_).trans
            ((count_lifts hv b).trans (w.count_eq_two b))
          rcases c with c | c
          · exact c.elim0
          · simp [List.count_append, List.map_reverse, e₁, e₂, count_map Sum.inr_injective,
              List.count_eq_zero]
      · rcases c with c | c
        · exact c.elim0
        · simp [List.map_reverse, List.map_map, Function.comp_def]
    · obtain ⟨h1, h2, h3, h4⟩ := hτ s hs
      exact ⟨h1, h2, h3, h4.imp IsCap.flip IsCap.flip⟩
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul r x hx => simp only [map_smul, hx, smul_zero]

end FramedChordSpace

end Canon.FiniteType
