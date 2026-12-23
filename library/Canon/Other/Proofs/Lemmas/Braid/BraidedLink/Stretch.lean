import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Schedule

/-!
# Composing schedules stretch by stretch

A stretch of a schedule takes the strands from one state to another between two given times, with
given letters, all positions satisfying a given condition. Stretches compose; a list of steps
spread evenly over an interval is a stretch when each step is valid and keeps to the condition.

## Main definitions

* `Canon.BraidSchedule.IsStretch`: a stretch;
* `Canon.BraidSchedule.IsSteps`: steps that keep to a condition during an interval;
* `Canon.BraidSchedule.spread`: steps given times in an interval.

## Main results

* `Canon.BraidSchedule.IsSteps.isStretch_spread`: spread steps form a stretch.
-/

noncomputable section

open Set

namespace Canon.BraidSchedule

variable {m : ℕ} {Q : ℝ → Fin m → ℝ × ℝ → Prop} {a b c : ℝ} {x y z : Fin m → ℝ × ℝ}

/-- A stretch of a schedule from the state `x` at time `a` to the state `y` at time `b`. -/
structure IsStretch (Q : ℝ → Fin m → ℝ × ℝ → Prop) (a b : ℝ) (x y : Fin m → ℝ × ℝ)
    (ms : List (BraidMove m)) (w : List (ℕ × Bool)) : Prop where
  le : a ≤ b
  final_eq : final x ms = y
  valid : ∀ {rest}, Valid b y rest → Valid a x (ms ++ rest)
  levels_eq : ∀ rest, levels x (ms ++ rest) = w ++ levels y rest
  path_mem : ∀ {rest}, Valid b y rest → ∀ t ∈ Icc a b, ∀ i, Q t i (path x (ms ++ rest) t i)
  path_of_ge : ∀ {rest}, Valid b y rest → ∀ t, b ≤ t → path x (ms ++ rest) t = path y rest t

/-- Stretches compose. -/
lemma IsStretch.trans {ms ms' : List (BraidMove m)} {w w' : List (ℕ × Bool)}
    (h : IsStretch Q a b x y ms w) (h' : IsStretch Q b c y z ms' w') :
    IsStretch Q a c x z (ms ++ ms') (w ++ w') where
  le := h.le.trans h'.le
  final_eq := by
    rw [final, List.foldl_append]
    exact (congrArg (final · ms') h.final_eq).trans h'.final_eq
  valid hr := by rw [List.append_assoc]; exact h.valid (h'.valid hr)
  levels_eq rest := by rw [List.append_assoc, h.levels_eq, h'.levels_eq, List.append_assoc]
  path_mem {rest} hr t ht i := by
    rw [List.append_assoc]
    rcases le_or_gt t b with htb | htb
    · exact h.path_mem (h'.valid hr) t ⟨ht.1, htb⟩ i
    · rw [h.path_of_ge (h'.valid hr) t htb.le]
      exact h'.path_mem hr t ⟨htb.le, ht.2⟩ i
  path_of_ge {rest} hr t ht := by
    rw [List.append_assoc, h.path_of_ge (h'.valid hr) t (h'.le.trans ht), h'.path_of_ge hr t ht]

/-- A schedule closed up over the whole turn is valid. -/
lemma IsStretch.valid_schedule {ms : List (BraidMove m)} {w : List (ℕ × Bool)}
    (h : IsStretch Q 0 c x x ms w) (hc : c < 1) (hinj : Function.Injective fun i => (x i).1)
    (hpos : ∀ i, 0 < (x i).1) : Valid 0 x ms := by
  simpa using h.valid (rest := []) ⟨hc, hinj, hpos⟩

/-- The letters of a stretch are those of its schedule. -/
lemma IsStretch.levels_schedule {ms : List (BraidMove m)} {w : List (ℕ × Bool)}
    (h : IsStretch Q a b x y ms w) : levels x ms = w := by
  simpa [levels] using h.levels_eq []

/-- Steps, each a change of one strand to a new position, that are valid and keep to a condition
throughout an interval of time. -/
inductive IsSteps (Q : ℝ → Fin m → ℝ × ℝ → Prop) (a b : ℝ) :
    (Fin m → ℝ × ℝ) → (Fin m → ℝ × ℝ) → List (Fin m × (ℝ × ℝ)) → List (ℕ × Bool) → Prop
  | nil {x : Fin m → ℝ × ℝ} : (Function.Injective fun i => (x i).1) → (∀ i, 0 < (x i).1) →
      (∀ t ∈ Icc a b, ∀ i, Q t i (x i)) → IsSteps Q a b x x [] []
  | cons {x y : Fin m → ℝ × ℝ} {i : Fin m} {p : ℝ × ℝ} {l : List (Fin m × (ℝ × ℝ))}
      {w : List (ℕ × Bool)} : (Function.Injective fun i => (x i).1) → (∀ i, 0 < (x i).1) →
      (∀ t ∈ Icc a b, ∀ i, Q t i (x i)) →
      (p.1 = (x i).1 ∨ p.2 = (x i).2 ∧ (IsOver x ⟨i, 0, 1, p⟩ ∨
        ∀ j ∈ passed x ⟨i, 0, 1, p⟩, (x i).2 < (x j).2)) →
      (∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, Q t i (x i + s • (p - x i))) →
      IsSteps Q a b (Function.update x i p) y l w →
      IsSteps Q a b x y ((i, p) :: l) (moveLevels x ⟨i, 0, 1, p⟩ ++ w)

/-- Steps compose. -/
lemma IsSteps.append {l l' : List (Fin m × (ℝ × ℝ))} {w w' : List (ℕ × Bool)}
    (h : IsSteps Q a b x y l w) (h' : IsSteps Q a b y z l' w') :
    IsSteps Q a b x z (l ++ l') (w ++ w') := by
  induction h with
  | nil => exact h'
  | cons h1 h2 h3 h4 h5 _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons h1 h2 h3 h4 h5 (ih h')

/-- Runs of steps compose. -/
lemma IsSteps.flatMap_range {f : ℕ → Fin m → ℝ × ℝ} {l : ℕ → List (Fin m × (ℝ × ℝ))}
    {w : ℕ → List (ℕ × Bool)} (h0 : IsSteps Q a b (f 0) (f 0) [] []) :
    ∀ n, (∀ i < n, IsSteps Q a b (f i) (f (i + 1)) (l i) (w i)) →
      IsSteps Q a b (f 0) (f n) ((List.range n).flatMap l) ((List.range n).flatMap w)
  | 0, _ => h0
  | n + 1, h => by
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (IsSteps.flatMap_range h0 n fun i hi => h i (by omega)).append (h n (by omega))

/-- The steps of a list spread evenly over an interval. -/
def spread : ℝ → ℝ → List (Fin m × (ℝ × ℝ)) → List (BraidMove m)
  | _, _, [] => []
  | a, b, (i, p) :: l =>
    let d := (b - a) / (2 * l.length + 2)
    ⟨i, a + d / 2, a + d, p⟩ :: spread (a + d) b l

lemma valid_mono : ∀ {lo lo' : ℝ} {x : Fin m → ℝ × ℝ} {ms}, lo' ≤ lo → Valid lo x ms →
    Valid lo' x ms
  | _, _, _, [], h, hv => ⟨h.trans_lt hv.1, hv.2⟩
  | _, _, _, _ :: _, h, hv => ⟨h.trans_lt hv.1, hv.2⟩

/-- Steps are valid in any smaller interval. -/
lemma IsSteps.mono {a' b' : ℝ} {l : List (Fin m × (ℝ × ℝ))} {w : List (ℕ × Bool)}
    (h : IsSteps Q a b x y l w) (ha : a ≤ a') (hb : b' ≤ b) : IsSteps Q a' b' x y l w := by
  induction h with
  | nil h1 h2 h3 => exact .nil h1 h2 fun t ht => h3 t (Icc_subset_Icc ha hb ht)
  | cons h1 h2 h3 h4 h5 _ ih =>
    exact .cons h1 h2 (fun t ht => h3 t (Icc_subset_Icc ha hb ht)) h4
      (fun t ht => h5 t (Icc_subset_Icc ha hb ht)) ih

/-- Steps spread over their interval form a stretch. -/
theorem IsSteps.isStretch_spread : ∀ {l : List (Fin m × (ℝ × ℝ))} {a : ℝ} {x : Fin m → ℝ × ℝ}
    {w : List (ℕ × Bool)}, IsSteps Q a b x y l w → a < b →
      IsStretch Q a b x y (spread a b l) w
  | [], a, x, w, h, hab => by
    cases h with
    | nil h1 h2 h3 =>
      exact ⟨hab.le, rfl, fun hr => valid_mono hab.le hr, fun _ => rfl,
        fun hr t ht i => by
          show Q t i (path y _ t i)
          rw [spread, List.nil_append, path_of_le hr ht.2]
          exact h3 t ht i,
        fun _ _ _ => rfl⟩
  | (i, p) :: l, a, x, w, h, hab => by
    cases h with
    | cons h1 h2 h3 h4 h5 hrest =>
      rename_i w'
      set d := (b - a) / (2 * l.length + 2) with hd
      have hpos : (0 : ℝ) < 2 * l.length + 2 := by positivity
      have hd0 : 0 < d := div_pos (by linarith) hpos
      have hdb : a + d < b := by
        have : d * (2 * l.length + 2) = b - a := div_mul_cancel₀ _ hpos.ne'
        nlinarith
      let mv : BraidMove m := ⟨i, a + d / 2, a + d, p⟩
      have ih := (hrest.mono (le_add_of_nonneg_right hd0.le) le_rfl).isStretch_spread hdb
      have hv : ∀ {rest}, Valid b y rest → Valid a x (mv :: (spread (a + d) b l ++ rest)) :=
        fun hr => ⟨by show a < a + d / 2; linarith, by show a + d / 2 < a + d; linarith, h1, h2,
          h4, ih.valid hr⟩
      have hsp : spread a b ((i, p) :: l) = mv :: spread (a + d) b l := rfl
      refine ⟨hab.le, ?_, fun hr => ?_, fun rest => ?_, fun {rest} hr t ht j => ?_,
        fun {rest} hr t ht => ?_⟩
      · rw [hsp, final_cons]; exact ih.final_eq
      · rw [hsp, List.cons_append]; exact hv hr
      · rw [hsp, List.cons_append, levels, List.append_assoc]
        exact congrArg (_ ++ ·) (ih.levels_eq rest)
      · rw [hsp, List.cons_append]
        rcases le_or_gt t (a + d) with htd | htd
        · rw [path_cons_of_le (hv hr) htd, during_apply]
          by_cases hj : j = mv.strand
          · subst hj; rw [if_pos rfl]
            exact h5 t ht _ (blend_mem mv t)
          · rw [if_neg hj, zero_smul, add_zero]; exact h3 t ht j
        · rw [path_cons_of_ge (hv hr) htd.le]
          exact ih.path_mem hr t ⟨htd.le, ht.2⟩ j
      · rw [hsp, List.cons_append, path_cons_of_ge (hv hr) (hdb.le.trans ht)]
        exact ih.path_of_ge hr t ht

end Canon.BraidSchedule
