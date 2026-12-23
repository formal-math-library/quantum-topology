import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.SaddleJoins
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Runs through two saddles

From an end the curve of a resolution comes into saddles four times at most, as no half edge comes
back, and it goes out at a last one to an end.

## Main results

* `Canon.GordonLuecke.SaddleJoins.follow_five`
* `Canon.GordonLuecke.SaddleJoins.exists_getLast`
-/

namespace Canon.GordonLuecke.SaddleJoins

variable {next : HalfEdge → Option HalfEdge} {res : Bool → Bool}

/-- A resolution joins half edges in pairs. -/
theorem resolve_resolve (res : Bool → Bool) (h : HalfEdge) : resolve res (resolve res h) = h := by
  obtain ⟨c, i⟩ := h
  cases hc : res c <;> fin_cases i <;> simp [resolve, hc]

/-- A resolution joins no half edge to itself. -/
theorem resolve_ne (res : Bool → Bool) (h : HalfEdge) : resolve res h ≠ h := by
  obtain ⟨c, i⟩ := h
  cases hc : res c <;> fin_cases i <;> simp [resolve, hc]

/-- One more step reaches the half edge after any of those followed. -/
theorem mem_follow_succ {n : ℕ} {s h b : HalfEdge} (hh : h ∈ follow next res n s)
    (hb : next (resolve res h) = some b) : b ∈ follow next res (n + 1) s := by
  induction n generalizing s with
  | zero => simp [follow] at hh
  | succ n ih =>
    rw [follow] at hh ⊢
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_cons.1 hh with rfl | hh
    · simp [hb, follow]
    · cases hs : next (resolve res s) with
      | none => simp [hs] at hh
      | some b =>
        simp only [hs, Option.map_some, Option.getD_some] at hh ⊢
        exact ih hh

/-- From an end a resolution comes into saddles four times at most. -/
theorem follow_five (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) {s : HalfEdge} (hs : next s = none) :
    follow next res 5 s = follow next res 4 s := by
  by_contra hne
  -- then there is a run of five
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℕ → HalfEdge, a 0 = s ∧
      ∀ i < 4, next (resolve res (a i)) = some (a (i + 1)) := by
    cases h1 : next (resolve res s) with
    | none => simp [follow, h1] at hne
    | some b =>
      cases h2 : next (resolve res b) with
      | none => simp [follow, h1, h2] at hne
      | some c =>
        cases h3 : next (resolve res c) with
        | none => simp [follow, h1, h2, h3] at hne
        | some d =>
          cases h4 : next (resolve res d) with
          | none => simp [follow, h1, h2, h3, h4] at hne
          | some e =>
            refine ⟨fun i => [s, b, c, d].getD i e, rfl, fun i hi => ?_⟩
            match i, hi with
            | 0, _ => simpa using h1
            | 1, _ => simpa using h2
            | 2, _ => simpa using h3
            | 3, _ => simpa using h4
  have hback : ∀ i < 4, next (a (i + 1)) = some (resolve res (a i)) := fun i hi =>
    hsymm _ _ (ha i hi)
  have hne' : ∀ i d, i + d + 1 ≤ 4 → a (i + d + 1) ≠ a i := by
    intro i
    induction i with
    | zero =>
      intro d hd e
      have := hback (0 + d) (by omega)
      rw [e, ha0, hs] at this
      simp at this
    | succ i ih =>
      intro d hd e
      have h1 := hback (i + 1 + d) (by omega)
      rw [e, hback i (by omega), Option.some.injEq] at h1
      have h2 := congrArg (resolve res) h1
      rw [resolve_resolve, resolve_resolve, show i + 1 + d = i + d + 1 by omega] at h2
      exact ih d (by omega) h2.symm
  have hres : ∀ d i, i + d ≤ 4 → a (i + d) ≠ resolve res (a i) := by
    intro d
    induction d using Nat.strongRec with
    | _ d ih =>
      intro i hd e
      match d, ih, hd, e with
      | 0, _, _, e => exact resolve_ne res _ e.symm
      | 1, _, hd, e =>
        have := ha i (by omega)
        rw [e] at this
        exact hirr _ this
      | d + 2, ih, hd, e =>
        have h1 := hback (i + d + 1) (by omega)
        rw [show i + d + 1 + 1 = i + (d + 2) by omega, e, ha i (by omega),
          Option.some.injEq] at h1
        refine ih d (by omega) (i + 1) (by omega) ?_
        rw [h1, resolve_resolve, show i + 1 + d = i + d + 1 by omega]
  -- five half edges, four pairs
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin 5, i < j ∧
      (a j = a i ∨ a j = resolve res (a i)) := by
    have key : ∀ x y : HalfEdge, (x.1, min x.2 (resolve res x).2) =
        (y.1, min y.2 (resolve res y).2) → y = x ∨ y = resolve res x := by
      intro x y
      obtain ⟨c, i⟩ := x
      obtain ⟨c', j⟩ := y
      rintro h
      obtain rfl : c = c' := (Prod.ext_iff.1 h).1
      cases hc : res c <;> fin_cases i <;> fin_cases j <;> simp [resolve, hc] at h ⊢
    have hmem : ∀ x : HalfEdge, (min x.2 (resolve res x).2) ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      intro x
      obtain ⟨c, i⟩ := x
      cases hc : res c <;> fin_cases i <;> simp [resolve, hc]
    let k : Fin 5 → Bool × Fin 2 := fun i =>
      ((a i).1, if min (a i).2 (resolve res (a i)).2 = 0 then 0 else 1)
    obtain ⟨i, j, hne, hk⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
    have hxy : ∀ i j, k i = k j → a j = a i ∨ a j = resolve res (a i) := fun i j hk => by
      refine key _ _ ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
      refine Prod.ext h1 ?_
      simp only [k] at h1 h2
      have hi := hmem (a i)
      have hj := hmem (a j)
      generalize hx : a i = x at hi h1 h2 ⊢
      generalize hy : a j = y at hj h1 h2 ⊢
      obtain ⟨c, u⟩ := x
      obtain ⟨c', v⟩ := y
      obtain rfl : c = c' := h1
      cases hc : res c <;> fin_cases u <;> fin_cases v <;> simp [resolve, hc] at h2 ⊢
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨i, j, h, hxy i j hk⟩, ⟨j, i, h, hxy j i hk.symm⟩]
  have hlt : (i : ℕ) < j := hij
  rcases he with he | he
  · refine hne' i ((j : ℕ) - i - 1) (by omega) ?_
    rwa [show (i : ℕ) + (j - i - 1) + 1 = j by omega]
  · refine hres ((j : ℕ) - i) i (by omega) ?_
    rwa [show (i : ℕ) + (j - i) = j by omega]

/-- What follows one of the half edges followed from an end is among them. -/
theorem mem_follow (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) {s h b : HalfEdge} (hs : next s = none)
    (hh : h ∈ follow next res 4 s) (hb : next (resolve res h) = some b) :
    b ∈ follow next res 4 s :=
  follow_five hsymm hirr hs ▸ mem_follow_succ hh hb

/-- A half edge followed from an end is that end or follows another one. -/
theorem eq_or_exists_of_mem_follow {n : ℕ} {s h : HalfEdge} (hh : h ∈ follow next res n s) :
    h = s ∨ ∃ h₀ ∈ follow next res n s, next (resolve res h₀) = some h := by
  induction n generalizing s with
  | zero => simp [follow] at hh
  | succ n ih =>
    rw [follow] at hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact .inl rfl
    cases hs : next (resolve res s) with
    | none => simp [hs] at hh
    | some b =>
      simp only [hs, Option.map_some, Option.getD_some] at hh
      rcases ih hh with rfl | ⟨h₀, h₀m, e⟩
      · exact .inr ⟨s, by simp [follow], hs⟩
      · exact .inr ⟨h₀, by simp [follow, hs, h₀m], e⟩

/-- A run that stops has one last half edge going out. -/
private theorem exists_getLast_of_eq {n : ℕ} {s : HalfEdge}
    (h5 : follow next res (n + 1) s = follow next res n s) :
    ∃ o, (follow next res n s).getLast?.map (resolve res) = some o ∧ next o = none ∧
      ∀ h ∈ follow next res n s, next (resolve res h) = none → resolve res h = o := by
  induction n generalizing s with
  | zero => simp [follow] at h5
  | succ n ih =>
    cases hb : next (resolve res s) with
    | none =>
      refine ⟨resolve res s, by simp [follow, hb], hb, fun h hh _ => ?_⟩
      simp [follow, hb] at hh
      rw [hh]
    | some b =>
      have hcons : ∀ m, follow next res (m + 1) s = s :: follow next res m b := fun m => by
        rw [follow]; simp [hb]
      rw [hcons, hcons, List.cons.injEq] at h5
      obtain ⟨o, ho, ho', hall⟩ := ih h5.2
      refine ⟨o, ?_, ho', fun h hh hh' => ?_⟩
      · rw [hcons]
        cases hf : follow next res n b with
        | nil => rw [hf] at ho; simp at ho
        | cons x l => rw [hf] at ho; rwa [List.getLast?_cons_cons]
      · rw [hcons, List.mem_cons] at hh
        rcases hh with rfl | hh
        · rw [hb] at hh'; cases hh'
        · exact hall h hh hh'

/-- The run from an end stops, at the last half edge going out to an end. -/
theorem exists_getLast (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) {s : HalfEdge} (hs : next s = none) :
    ∃ o, (follow next res 4 s).getLast?.map (resolve res) = some o ∧ next o = none ∧
      ∀ h ∈ follow next res 4 s, next (resolve res h) = none → resolve res h = o :=
  exists_getLast_of_eq (follow_five hsymm hirr hs)

end Canon.GordonLuecke.SaddleJoins
