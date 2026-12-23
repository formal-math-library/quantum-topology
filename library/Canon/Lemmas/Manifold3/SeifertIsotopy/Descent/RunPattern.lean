/-
The signs and gaps along a straight run in a word of the orbit of a commutator.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.RisingRun

/-!
# A straight run in the orbit of a commutator

Let tight syllables in the orbit of the commutator of `x ^ n` and `y` start with a run of both
signs, a plus first or a minus last, with gaps of two values `p`, `p'` three or more apart, `p`
on both sides of each letter of the sign `ε`. A change from plus to minus then has the gap `p`, a
change back would have it too, so there is one change, `p` is `± 1` and the gaps on the other
side are of one value. Unless all are `p`, one of the two sides is a single letter or the two
values are three apart.

## Main results

* `Manifold3.SeifertIsotopy.unit_of_run`
* `Manifold3.SeifertIsotopy.exists_run_pattern`
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableProd IsTight)

/-- The neighbours in a run are neighbours of the word. -/
theorem mem_cyclicPairs_of_run {f : ℕ → Bool × ℤ} {m : ℕ} {u : Bool × ℤ} {rest : List (Bool × ℤ)}
    {i : ℕ} (hi : i + 1 ≤ m) :
    (f i, if i + 1 < m then f (i + 1) else u) ∈
      ((range m).map f ++ u :: rest).cyclicPairs := by
  obtain ⟨d, rfl⟩ : ∃ d, m = i + 1 + d := ⟨m - (i + 1), by omega⟩
  obtain ⟨v, t, ht, hv⟩ : ∃ v t, (range d).map (fun x => f (i + 1 + x)) ++ u :: rest = v :: t ∧
      v = if i + 1 < i + 1 + d then f (i + 1) else u := by
    rcases d with - | d
    · exact ⟨u, rest, by simp, by simp⟩
    · exact ⟨f (i + 1), _, by rw [range_succ_eq_map]; rfl, by simp⟩
  obtain ⟨x, l, hx⟩ : ∃ x l, (range i).map f ++ f i :: v :: t = x :: l := by
    cases i <;> simp [range_succ_eq_map]
  rw [← hv, show (range (i + 1 + d)).map f ++ u :: rest = (range i).map f ++ f i :: v :: t by
    rw [range_add, range_succ, map_append, map_append, map_map, ← ht]
    simp [Function.comp_def], hx, cyclicPairs, ← hx, succPairs_append, mem_append]
  exact .inr (by simp [succPairs])

/-- **A run with a change of sign is not two syllables**, if a gap after it is a multiple. -/
theorem three_le_length_of_run (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0) {m : ℕ}
    {σ : ℕ → Bool} {ρ : ℕ → ℤ} {g : ℤ} {rest : List (Bool × ℤ)} {p : ℤ}
    (hs : IsTight ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
    (h : IsConj (syllableProd ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hp : p ≠ 0) {i : ℕ} (hi : i < m) (hne : σ i ≠ σ (i + 1)) (hgap : ρ i = p)
    (hshort : rest = [] → m = 1 → ∃ N : ℕ, 1 ≤ N ∧ g = N * p) :
    3 ≤ ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest).length := by
  by_contra hlt
  simp only [length_append, length_map, length_range, length_cons] at hlt
  obtain rfl : rest = [] := length_eq_zero_iff.1 (by omega)
  obtain rfl : m = 1 := by omega
  obtain rfl : i = 0 := by omega
  obtain ⟨N, hN, rfl⟩ := hshort rfl rfl
  rw [show range 1 = [0] from rfl, map_cons, map_nil, hgap] at hs h
  have hbool : σ 1 = !σ 0 := by cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> simp_all
  rw [hbool] at hs h
  have hpos : ((N : ℤ) + 1) * p ≠ 0 := mul_ne_zero (by omega) hp
  rcases FreeGroup.exists_isRotated_of_isConj_commutator φ hn hs h with
    ⟨P, Q, _, τ, hτ, -, hr⟩ | ⟨x, hr⟩
  · have hl := hr.perm.length_eq
    simp at hl
    obtain ⟨rfl, rfl⟩ : P = [] ∧ Q = [] :=
      ⟨length_eq_zero_iff.1 (by omega), length_eq_zero_iff.1 (by omega)⟩
    have h₁ := hr.perm.mem_iff (a := (σ 0, p))
    have h₂ := hr.perm.mem_iff (a := (!σ 0, (N : ℤ) * p))
    cases hb : σ 0 <;> simp [hb] at h₁ h₂ <;> subst h₁ <;> exact hpos (by linarith)
  · have h₁ := hr.perm.mem_iff (a := (σ 0, p))
    have h₂ := hr.perm.mem_iff (a := (!σ 0, (N : ℤ) * p))
    cases hb : σ 0 <;> simp [hb] at h₁ h₂ <;> subst h₁ <;> exact hpos (by linarith)

/-- **A gap where the sign changes is a unit**, if all such gaps are one. -/
theorem unit_of_run (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0) {m : ℕ}
    {σ : ℕ → Bool} {ρ : ℕ → ℤ} {g : ℤ} {rest : List (Bool × ℤ)} {p : ℤ}
    (hs : IsTight ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
    (h : IsConj (syllableProd ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hp : p ≠ 0) {i : ℕ} (hi : i < m) (hne : σ i ≠ σ (i + 1)) (hgap : ρ i = p)
    (hshort : rest = [] → m = 1 → ∃ N : ℕ, 1 ≤ N ∧ g = N * p) : p = 1 ∨ p = -1 := by
  obtain ⟨K, τ, hτ, hgaps⟩ := FreeGroup.exists_signedGap_of_isConj_commutator φ hn hs h
    (three_le_length_of_run φ hn hs h hp hi hne hgap hshort)
  have hm := mem_cyclicPairs_of_run (f := fun i => (σ i, ρ i)) (u := (σ m, g)) (rest := rest)
    (show i + 1 ≤ m from hi)
  have hu : (if i + 1 < m then (σ (i + 1), ρ (i + 1)) else (σ m, g)).1 = σ (i + 1) := by
    split_ifs with hlt
    · rfl
    · rw [show i + 1 = m by omega]
  have := (hgaps _ hm).2 (by rw [hu]; exact hne)
  cases hb : σ i <;> simp [hb, hgap] at this <;> omega

/-- **The pattern of a straight run.** -/
theorem exists_run_pattern (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0) {m : ℕ}
    {σ : ℕ → Bool} {ρ : ℕ → ℤ} {g : ℤ} {rest : List (Bool × ℤ)} {p p' : ℤ}
    (hs : IsTight ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
    (h : IsConj (syllableProd ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hp : p ≠ 0) (hpp : 3 ≤ |p - p'|) (hρ : ∀ i < m, ρ i = p ∨ ρ i = p') (ε : Bool)
    (hflank : ∀ i < m, σ i = ε ∨ σ (i + 1) = ε → ρ i = p)
    (hend : σ 0 = true ∨ σ m = false) (htrue : ∃ i ≤ m, σ i = true)
    (hfalse : ∃ i ≤ m, σ i = false)
    (hshort : rest = [] → m = 1 → ∃ N : ℕ, 1 ≤ N ∧ g = N * p) :
    ∃ A < m, (∀ i ≤ m, σ i = decide (i ≤ A)) ∧ (p = 1 ∨ p = -1) ∧
      ((∀ i < m, ρ i = p) ∨
        (∀ i < m, ρ i = bif ε then (if i ≤ A then p else p') else (if i < A then p' else p)) ∧
          ((bif ε then A = 0 else A + 1 = m) ∨ |p - p'| = 3)) := by
  set s := (range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest with hsdef
  -- a fall and a rise have the gap `p`
  have hchange : ∀ i < m, σ i ≠ σ (i + 1) → ρ i = p := fun i hi hne => hflank i hi (by
    cases ε <;> cases h₁ : σ i <;> cases h₂ : σ (i + 1) <;> simp_all)
  have hpair : ∀ i < m, ∃ u : Bool × ℤ, u.1 = σ (i + 1) ∧ ((σ i, ρ i), u) ∈ s.cyclicPairs :=
    fun i hi => ⟨_, by
      split_ifs with h
      · rfl
      · rw [show i + 1 = m by omega],
      mem_cyclicPairs_of_run (f := fun i => (σ i, ρ i)) (u := (σ m, g)) (rest := rest) hi⟩
  -- there is a fall
  obtain ⟨A, hA, hA1, hA2⟩ : ∃ A < m, σ A = true ∧ σ (A + 1) = false := by
    by_contra hno
    push Not at hno
    have hkeep : ∀ i ≤ m, ∀ j ≤ m, i ≤ j → σ i = true → σ j = true := by
      intro i _ j
      induction j with
      | zero => intro _ h h1; rwa [show 0 = i by omega]
      | succ j ih =>
        intro hj hij h1
        rcases hij.eq_or_lt with rfl | hlt
        · exact h1
        · simpa using hno j (by omega) (ih (by omega) (by omega) h1)
    obtain ⟨i, hi, hi1⟩ := htrue
    obtain ⟨j, hj, hj1⟩ := hfalse
    rcases hend with e | e
    · simp [hkeep 0 (Nat.zero_le _) j hj (Nat.zero_le _) e] at hj1
    · simp [hkeep i hi m le_rfl hi hi1] at e
  have hAp : ρ A = p := hchange A hA (by simp [hA1, hA2])
  have hlen : 3 ≤ s.length :=
    three_le_length_of_run φ hn hs h hp hA (by simp [hA1, hA2]) hAp hshort
  obtain ⟨K, τ, hτ, hgap⟩ := FreeGroup.exists_signedGap_of_isConj_commutator φ hn hs h hlen
  have hfall : ∀ i < m, σ i = true → σ (i + 1) = false → p = τ := fun i hi e e' => by
    obtain ⟨u, hu, hm⟩ := hpair i hi
    have := (hgap _ hm).2 (by rw [hu, e, e']; simp)
    simpa [e, hchange i hi (by simp [e, e'])] using this
  have hpτ := hfall A hA hA1 hA2
  have hnorise : ∀ i < m, σ i = false → σ (i + 1) = false := fun i hi e => by
    by_contra e'
    obtain ⟨u, hu, hm⟩ := hpair i hi
    have := (hgap _ hm).2 (by rw [hu, e, eq_true_of_ne_false e']; simp)
    simp [e, hchange i hi (by simp [e, eq_true_of_ne_false e'])] at this
    omega
  have hsign : ∀ i ≤ m, σ i = decide (i ≤ A) := by
    intro i hi
    rcases le_or_gt i A with hle | hlt
    · simp only [hle, decide_true]
      by_contra he
      have hkeep : ∀ d, i + d ≤ m → σ (i + d) = false := fun d => by
        induction d with
        | zero => exact fun _ => by simpa using he
        | succ d ih => exact fun hd => hnorise (i + d) (by omega) (ih (by omega))
      have := hkeep (A - i) (by omega)
      rw [show i + (A - i) = A by omega, hA1] at this
      simp at this
    · simp only [hlt.not_ge, decide_false]
      obtain ⟨d, rfl⟩ : ∃ d, i = A + 1 + d := ⟨i - (A + 1), by omega⟩
      clear hlt
      induction d with
      | zero => exact hA2
      | succ d ih => exact hnorise (A + 1 + d) (by omega) (ih (by omega))
  refine ⟨A, hA, hsign, by omega, ?_⟩
  by_cases hall : ∀ i < m, ρ i = p
  · exact .inl hall
  push Not at hall
  obtain ⟨i₀, hi₀, hne₀⟩ := hall
  -- the gaps inside a side are of one value
  have hinner : ∀ i < m, ∀ j < m, σ i = σ (i + 1) → σ j = σ (j + 1) → σ i = σ j → ρ i = ρ j := by
    intro i hi j hj ei ej eij
    obtain ⟨u, hu, hm⟩ := hpair i hi
    obtain ⟨v, hv, hm'⟩ := hpair j hj
    have a1 := (hgap _ hm).1 (by rw [hu]; exact ei)
    have a2 := (hgap _ hm').1 (by rw [hv]; exact ej)
    dsimp only at a1 a2
    rw [← eij] at a2
    have hd : ∀ x y : ℤ, (x = p ∨ x = p') → (y = p ∨ y = p') → |x - y| ≤ 1 → x = y := by
      intro x y hx hy hxy
      rw [abs_le] at hxy
      rcases abs_cases (p - p') with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    refine hd _ _ (hρ i hi) (hρ j hj) (abs_le.2 ?_)
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> cases hσ : σ i <;>
      simp only [hσ, cond_true, cond_false] at a1 a2 <;> omega
  have hplain : ∀ i < m, (decide (i ≤ A) = ε ∨ decide (i + 1 ≤ A) = ε) → ρ i = p := fun i hi e =>
    hflank i hi (by rwa [hsign i hi.le, hsign (i + 1) hi])
  obtain ⟨hm1, hm2⟩ : ¬decide (i₀ ≤ A) = ε ∧ ¬decide (i₀ + 1 ≤ A) = ε :=
    ⟨fun e => hne₀ (hplain i₀ hi₀ (.inl e)), fun e => hne₀ (hplain i₀ hi₀ (.inr e))⟩
  have hi₀A : i₀ ≠ A := by
    rintro rfl
    exact hne₀ hAp
  have hval : ∀ i < m, ρ i = bif ε then (if i ≤ A then p else p')
      else (if i < A then p' else p) := by
    intro i hi
    cases ε <;> simp at hm1 hm2 ⊢ <;> split_ifs with hc
    · rw [← (hρ i₀ hi₀).resolve_left hne₀]
      exact hinner i hi i₀ hi₀ (by simp [hsign i hi.le, hsign (i + 1) hi, hc.le, Nat.succ_le_of_lt hc])
        (by simp [hsign i₀ hi₀.le, hsign (i₀ + 1) hi₀, hm1, hm2])
        (by simp [hsign i hi.le, hsign i₀ hi₀.le, hc.le, hm1])
    · exact hplain i hi (.inr (by simp; omega))
    · exact hplain i hi (.inl (by simp [hc]))
    · rw [← (hρ i₀ hi₀).resolve_left hne₀]
      exact hinner i hi i₀ hi₀
        (by simp [hsign i hi.le, hsign (i + 1) hi, hc, show ¬i + 1 ≤ A by omega])
        (by simp [hsign i₀ hi₀.le, hsign (i₀ + 1) hi₀, show ¬i₀ ≤ A by omega,
          show ¬i₀ + 1 ≤ A by omega])
        (by simp [hsign i hi.le, hsign i₀ hi₀.le, hc, show ¬i₀ ≤ A by omega])
  refine .inr ⟨hval, ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = A + 1 + b := ⟨m - (A + 1), by omega⟩
  have hlist : (range (A + 1 + b)).map (fun i => (σ i, ρ i)) =
      replicate A (true, bif ε then p else p') ++
        (true, p) :: replicate b (false, bif ε then p' else p) := by
    rw [range_add, range_succ, map_append, map_append, map_map, map_singleton, append_assoc]
    congr 1
    · rw [eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      rw [mem_range] at hi
      rw [hsign i (by omega), hval i (by omega)]
      cases ε <;> simp [hi, hi.le]
    · rw [hA1, hAp, singleton_append]
      congr 1
      rw [eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      rw [mem_range] at hi
      rw [Function.comp_apply, hsign _ (by omega), hval _ (by omega)]
      cases ε <;> simp [show ¬A + 1 + i ≤ A by omega, show ¬A + 1 + i < A by omega]
  rw [hsdef, hlist, hsign _ le_rfl] at hs h
  simp only [show ¬A + 1 + b ≤ A by omega, decide_false] at hs h
  cases ε
  · obtain ⟨hk, hcase⟩ := FreeGroup.le_of_run_before_change_of_isConj_commutator φ hn hs h
      (a := A) (b := b) (by simp at hm1; omega) (k := p) (R := p - p') hpp (e := true) (g := g)
      (rest := rest) (by simp [append_assoc, IsRotated.refl])
    rcases hcase with h0 | h0 | ⟨hR, -⟩
    · exact .inl (by simp [h0])
    · simp at hm1
      omega
    · refine .inr ?_
      rw [hR]
      rcases hk with rfl | rfl <;> simp
  · obtain ⟨hk, hcase⟩ := FreeGroup.le_of_run_of_isConj_commutator φ hn hs h
      (a := A) (b := b) (by simp at hm1; omega) (k := p) (R := p - p') hpp (e := true) (g := g)
      (rest := rest) (by
        simp only [sub_sub_cancel, Bool.not_true, cond_true]
        rw [replicate_succ']
        simp [append_assoc, IsRotated.refl])
    rcases hcase with h0 | h0 | ⟨hR, -⟩
    · exact .inl (by simp [h0])
    · simp at hm1
      omega
    · refine .inr ?_
      rw [hR]
      rcases hk with rfl | rfl <;> simp

end Manifold3.SeifertIsotopy
