/-
The word of a meridian has room for one mixed wave.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.GapShape

/-!
# Two waves that change their level

In a part of multiplicity two a wave that keeps no level spells letters of sign `+` followed by
letters of sign `-`, in either direction. The signs of a word in the orbit of `x ^ A * y ^ B` or
of the commutator of `x ^ n` and `y` fall from `+` to `-` once at most, cyclically, so two
disjoint waves cannot both do this.

## Main results

* `Manifold3.SeifertIsotopy.countP_falls_le_one`
* `Manifold3.SeifertIsotopy.false_of_two_falling_runs`
-/

open List

namespace Manifold3.SeifertIsotopy

/-- The falls of a list of signs, cyclically, do not depend on where it starts. -/
theorem countP_falls_of_isRotated {l l' : List Bool} (h : l.IsRotated l') :
    l.cyclicPairs.countP (fun q => q.1 && !q.2) = l'.cyclicPairs.countP (fun q => q.1 && !q.2) :=
  (cyclicPairs_perm_of_isRotated h).countP_eq _ |>.symm

/-- A run from `+` to `-` falls. -/
theorem one_le_countP_falls_of_run : ∀ {u : List Bool} (r : Bool), u.head? = some true →
    u.getLast? = some false → 1 ≤ (u.succPairs r).countP fun q => q.1 && !q.2
  | [], _, h, _ => by simp at h
  | [b], _, h, h' => by simp_all
  | b :: c :: l, r, h, h' => by
    simp only [head?_cons, Option.some.injEq] at h
    subst h
    rw [succPairs, countP_cons]
    cases c
    · simp
    · simp only [getLast?_cons_cons] at h'
      have := one_le_countP_falls_of_run r (u := true :: l) rfl h'
      simpa using this

/-- Two blocks fall once at most. -/
theorem countP_falls_blocks_le_one (a b : ℕ) :
    (replicate a true ++ replicate b false).cyclicPairs.countP (fun q => q.1 && !q.2) ≤ 1 := by
  have ht : ∀ n r, ((replicate n true).succPairs r).countP (fun q => q.1 && !q.2) ≤ 1 ∧
      (r = true → ((replicate n true).succPairs r).countP (fun q => q.1 && !q.2) = 0) := by
    intro n r
    induction n with
    | zero => simp [succPairs]
    | succ n ih =>
      cases n with
      | zero => cases r <;> simp [succPairs]
      | succ n =>
        simp only [replicate_succ] at ih ⊢
        rw [succPairs, countP_cons]
        simpa using ih
  have hf : ∀ n r, ((replicate n false).succPairs r).countP (fun q => q.1 && !q.2) = 0 := by
    intro n r
    induction n with
    | zero => simp [succPairs]
    | succ n ih =>
      cases n with
      | zero => simp [succPairs]
      | succ n =>
        simp only [replicate_succ] at ih ⊢
        rw [succPairs, countP_cons]
        simpa using ih
  rcases a with - | a
  · rcases b with - | b
    · simp [cyclicPairs]
    · rw [replicate_zero, nil_append, replicate_succ, cyclicPairs, ← replicate_succ, hf]
      exact zero_le_one
  rcases b with - | b
  · rw [replicate_zero, append_nil, replicate_succ, cyclicPairs, ← replicate_succ,
      (ht _ _).2 rfl]
    exact zero_le_one
  rw [replicate_succ, cons_append, cyclicPairs, ← cons_append, ← replicate_succ,
    replicate_succ (n := b), succPairs_append, countP_append, ← replicate_succ, hf, add_zero]
  exact (ht _ _).1

open FreeGroup (of syllableProd IsTight) in
/-- **The signs of the word of a meridian fall once at most**, cyclically, in both orbits. -/
theorem countP_falls_le_one (φ : MulAut (FreeGroup (Fin 2))) {s : List (Bool × ℤ)}
    (hs : IsTight s) (h : (∃ A B : ℤ, IsConj (syllableProd s) (φ (of 0 ^ A * of 1 ^ B))) ∨
      ∃ n : ℤ, n ≠ 0 ∧
        IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) :
    (s.map Prod.fst).cyclicPairs.countP (fun q => q.1 && !q.2) ≤ 1 := by
  obtain ⟨a, b, hr⟩ : ∃ a b,
      (s.map Prod.fst).IsRotated (replicate a true ++ replicate b false) := by
    rcases h with ⟨A, B, h⟩ | ⟨n, hn, h⟩
    · exact FreeGroup.exists_isRotated_signs_of_isConj φ A B hs h
    rcases FreeGroup.exists_isRotated_of_isConj_commutator φ hn hs h with
      ⟨p, q, _, τ, -, -, hr⟩ | ⟨a, hr⟩
    · exact ⟨p.length + 1, q.length + 1, by
        simpa [Function.comp_def, List.map_const', replicate_succ'] using hr.map Prod.fst⟩
    · exact ⟨1, 1, by simpa using hr.map Prod.fst⟩
  rw [countP_falls_of_isRotated hr]
  exact countP_falls_blocks_le_one a b

open FreeGroup (of syllableProd IsTight) in
/-- **Two disjoint runs cannot both go from `+` to `-`.** -/
theorem false_of_two_falling_runs (φ : MulAut (FreeGroup (Fin 2))) {s : List (Bool × ℤ)}
    (hs : IsTight s) (h : (∃ A B : ℤ, IsConj (syllableProd s) (φ (of 0 ^ A * of 1 ^ B))) ∨
      ∃ n : ℤ, n ≠ 0 ∧
        IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {u v u' v' : List Bool} (hr : (s.map Prod.fst).IsRotated (u ++ v ++ u' ++ v'))
    (hu : u.head? = some true) (hul : u.getLast? = some false)
    (hu' : u'.head? = some true) (hul' : u'.getLast? = some false) : False := by
  have hle := countP_falls_le_one φ hs h
  rw [countP_falls_of_isRotated hr] at hle
  obtain ⟨t, rfl⟩ := head?_eq_some_iff.1 hu
  obtain ⟨t', rfl⟩ := head?_eq_some_iff.1 hu'
  have h2 : ∀ (x y : List Bool) (r : Bool), x.head? = some true → x.getLast? = some false →
      1 ≤ ((x ++ y).succPairs r).countP fun q => q.1 && !q.2 := by
    intro x y r hx hx'
    rcases y with - | ⟨c, y⟩
    · simpa using one_le_countP_falls_of_run r hx hx'
    · rw [succPairs_append, countP_append]
      exact le_add_right (one_le_countP_falls_of_run c hx hx')
  have e : (true :: t) ++ v ++ (true :: t') ++ v' = ((true :: t) ++ v) ++ true :: (t' ++ v') := by
    simp
  rw [e, cons_append, cons_append, cyclicPairs, ← cons_append, ← cons_append, succPairs_append,
    countP_append, ← cons_append (a := true) (as := t') (bs := v')] at hle
  linarith [h2 (true :: t) v true rfl hul, h2 (true :: t') v' true rfl hul']

end Manifold3.SeifertIsotopy
