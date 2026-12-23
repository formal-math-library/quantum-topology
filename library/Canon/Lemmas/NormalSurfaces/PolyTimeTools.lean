import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Complexity.PolyTime.TakeWhile

/-!
# Sums, maxima and bounded iterations in the typed polynomial-time layer

## Main results

* `NormalSurfaces.polyTime_listSum`, `NormalSurfaces.polyTime_natMax`.
* `NormalSurfaces.polyTime_filterMap`, `NormalSurfaces.polyTime_optionElim`: options and partial
  maps; `NormalSurfaces.polyTime_eraseIdx`, `polyTime_dedup`, `polyTime_idxOf`: list operations.
* `NormalSurfaces.polyTime_iterate_of_invariant`: an iteration whose states keep an invariant that
  bounds their sizes.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode

variable {α β γ : Type} [PCode α] [PCode β] [PCode γ]

/-- A binary numeral is at most one digit longer after an addition than the longer summand. -/
theorem size_add_le (a b : ℕ) : size (a + b) ≤ size a + size b + 1 := by
  simp only [size_nat]
  rw [Nat.size_le, pow_succ, pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have e₁ : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have e₂ : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith

/-- The sum of a list of numbers is no longer than the code of the list. -/
theorem size_sum_le (l : List ℕ) : size l.sum ≤ size l := by
  induction l with
  | nil => simp [size_nat]
  | cons a l ih =>
    rw [List.sum_cons, size_cons]
    exact (size_add_le a l.sum).trans (by omega)

/-- The sum of a list of numbers is computed in polynomial time. -/
theorem polyTime_listSum {f : α → List ℕ} (hf : PolyTime f) : PolyTime fun a => (f a).sum := by
  obtain ⟨q, hq⟩ := hf.size_le
  have h := PolyTime.foldl (f := fun (_ : α) (s x : ℕ) => s + x) (init := fun _ => 0) (l := f)
    (by fun_prop) (polyTime_const _) hf q fun c i _ => by
      rw [← List.sum_eq_foldl]
      exact (size_sum_le _).trans ((size_take_le _ i).trans (hq c))
  exact h.congr fun a => (List.sum_eq_foldl).symm

/-- The larger of two numbers is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_natMax {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => max (f a) (g a) :=
  (PolyTime.bif (hf.natLE hg) hg hf).congr fun a => by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_le h)]

/-- An iteration is computed in polynomial time when an invariant of its states holds at the start,
is kept by a round and bounds the size of a state by a polynomial in the size of the argument. -/
theorem polyTime_iterate_of_invariant {f : α → β → β} {init : α → β} {n : α → ℕ}
    (hf : PolyTime fun p : α × β => f p.1 p.2) (hinit : PolyTime init)
    (hn : PolyTime fun a => List.replicate (n a) ()) (I : α → ℕ → β → Prop) (q : Polynomial ℕ)
    (h₀ : ∀ a, I a 0 (init a)) (hstep : ∀ a i b, i < n a → I a i b → I a (i + 1) (f a b))
    (hq : ∀ a i b, i ≤ n a → I a i b → size b ≤ q.eval (size a)) :
    PolyTime fun a => (f a)^[n a] (init a) := by
  refine PolyTime.iterate hf hinit hn q fun a i hi => hq a i _ hi ?_
  induction i with
  | zero => exact h₀ a
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hstep a i _ hi (ih (by omega))

/-- A fold is computed in polynomial time when an invariant of its values holds at the start, is
kept by each member of the list and bounds the size of a value by a polynomial in the size of the
argument. -/
theorem polyTime_foldl_of_invariant {f : α → β → γ → β} {init : α → β} {l : α → List γ}
    (hf : PolyTime fun p : α × β × γ => f p.1 p.2.1 p.2.2) (hinit : PolyTime init) (hl : PolyTime l)
    (I : α → ℕ → β → Prop) (q : Polynomial ℕ) (h₀ : ∀ a, I a 0 (init a))
    (hstep : ∀ a i b, ∀ hi : i < (l a).length, I a i b → I a (i + 1) (f a b (l a)[i]))
    (hq : ∀ a i b, i ≤ (l a).length → I a i b → size b ≤ q.eval (size a)) :
    PolyTime fun a => (l a).foldl (f a) (init a) := by
  refine PolyTime.foldl hf hinit hl q fun a i hi => hq a i _ hi ?_
  induction i with
  | zero => exact h₀ a
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append]
    exact hstep a i _ (by omega) (ih (by omega))

section Options

/-- An option is written like the list of its values, so turning it into that list costs nothing. -/
theorem polyTime_toList : PolyTime (Option.toList : Option α → List α) :=
  PolyTime.of_polyFun (g := fun w => w) (polyFun_map _ |>.congr fun w => List.map_id w) fun o => by
    cases o <;> simp [PCode.enc, PCode.encList]

/-- The list of the value of an option computed in polynomial time. -/
@[fun_prop]
theorem polyTime_optionToList {f : α → Option β} (hf : PolyTime f) :
    PolyTime fun a => (f a).toList :=
  polyTime_toList.comp hf

/-- A function applied to the value of an option, if there is one. -/
@[fun_prop]
theorem polyTime_optionMap {g : α → β → γ} {f : α → Option β}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hf : PolyTime f) :
    PolyTime fun a => (f a).map (g a) :=
  ((PolyTime.map hg (polyTime_optionToList hf)).head?).congr fun a => by cases f a <;> rfl

/-- The case distinction on an option. -/
@[fun_prop]
theorem polyTime_optionElim {g : α → β → γ} {f : α → Option β} {z : α → γ}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hf : PolyTime f) (hz : PolyTime z) :
    PolyTime fun a => (f a).elim (z a) (g a) :=
  ((polyTime_optionMap hg hf).getD hz).congr fun a => by cases f a <;> rfl

/-- A partial map along a list. -/
@[fun_prop]
theorem polyTime_filterMap {g : α → β → Option γ} {l : α → List β}
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hl : PolyTime l) :
    PolyTime fun a => (l a).filterMap (g a) :=
  (PolyTime.flatMap (g := fun a b => (g a b).toList) (polyTime_optionToList hg) hl).congr
    fun a => (List.filterMap_eq_flatMap_toList (g a) (l a)).symm

end Options

section Lists

/-- A list without one of its members, the place computed in binary. -/
@[fun_prop]
theorem polyTime_eraseIdx {l : α → List β} {k : α → ℕ} (hl : PolyTime l) (hk : PolyTime k) :
    PolyTime fun a => (l a).eraseIdx (k a) := by
  have hu : PolyTime fun a => List.replicate (min (k a) (l a).length) () :=
    hk.unaryMin hl.length
  have hu' : PolyTime fun a => List.replicate (min (k a) (l a).length + 1) () :=
    ((polyTime_const ()).cons hu).congr fun a => List.replicate_succ.symm
  have h : PolyTime fun a =>
      (l a).take (min (k a) (l a).length) ++ (l a).drop (min (k a) (l a).length + 1) :=
    (PolyTime.take hu hl).append (PolyTime.drop hu' hl)
  refine h.congr fun a => ?_
  rw [List.eraseIdx_eq_take_drop_succ]
  rcases le_total (k a) (l a).length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le h, List.take_of_length_le le_rfl,
      List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- A list without repetitions of the same members. -/
@[fun_prop]
theorem polyTime_dedup {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun a => (l a).dedup := by
  have hdel : ∀ (m acc : List ℕ) (x : ℕ), (if m.all fun y => !decide (x = y) then x :: acc else acc)
      = if x ∈ m then acc else x :: acc := fun m acc x => by
    by_cases h : x ∈ m
    · rw [if_pos h, if_neg]
      simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_not]
      exact ⟨x, h, rfl⟩
    · rw [if_neg h, if_pos]
      simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun y hy e => h (e ▸ hy)
  have hf : PolyTime fun p : α × List ℕ × ℕ =>
      if p.2.1.all fun y => !decide (p.2.2 = y) then p.2.2 :: p.2.1 else p.2.1 :=
    (PolyTime.bif (c := fun p : α × List ℕ × ℕ => p.2.1.all fun y => !decide (p.2.2 = y))
      (PolyTime.all (PolyTime.natEq (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.fst'))
        PolyTime.snd').bnot (by fun_prop)) (by fun_prop) (by fun_prop)).congr
      fun p => Bool.cond_eq_ite _ _ _
  obtain ⟨q, hq⟩ := hl.size_le
  have hdedup : ∀ m : List ℕ,
      m.reverse.foldl (fun acc x => if acc.all fun y => !decide (x = y) then x :: acc else acc) [] =
        m.dedup := fun m => by
    simp only [hdel]
    induction m with
    | nil => rfl
    | cons x m ih =>
      rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      by_cases h : x ∈ m
      · simp [List.dedup_cons_of_mem h, h]
      · simp [List.dedup_cons_of_notMem h, h]
  have hsize : ∀ m : List ℕ, size m.dedup ≤ size m := fun m => by
    induction m with
    | nil => simp
    | cons x m ih =>
      by_cases h : x ∈ m
      · rw [List.dedup_cons_of_mem h, size_cons]
        omega
      · rw [List.dedup_cons_of_notMem h, size_cons, size_cons]
        omega
  refine (PolyTime.foldl (f := fun (_ : α) (acc : List ℕ) x =>
      if acc.all fun y => !decide (x = y) then x :: acc else acc) (init := fun _ => [])
      (l := fun a => (l a).reverse) hf (polyTime_const _) (PolyTime.reverse hl) q fun a i _ =>
          ?_).congr
    fun a => hdedup (l a)
  rw [List.take_reverse, hdedup]
  refine (hsize _).trans ((size_drop_le _ _).trans (hq a))

end Lists

section Place

omit [PCode β] in
/-- The place of a member is the length of the run of other members before it. -/
theorem idxOf_eq_length_takeWhile [DecidableEq β] (a : β) (l : List β) :
    l.idxOf a = (l.takeWhile fun x => !decide (x = a)).length := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : x = a <;> simp [h, ih]

/-- The place of a value in a list is found in polynomial time, when equality is. -/
theorem polyTime_idxOf [DecidableEq β] (heq : PolyTime fun p : β × β => decide (p.1 = p.2))
    {l : α → List β} {a : α → β} (hl : PolyTime l) (ha : PolyTime a) :
    PolyTime fun c => (l c).idxOf (a c) := by
  refine (PolyTime.takeWhile (p := fun c x => !decide (x = a c))
    (heq.comp (PolyTime.snd'.prodMk (ha.comp PolyTime.fst'))).bnot hl).natLength.congr fun c => ?_
  rw [idxOf_eq_length_takeWhile]

end Place

end NormalSurfaces
