/-
The steps of a periodic line across the strips, and the level they give in a part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Frame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MeridianWord

/-!
# The steps of a line

A line of the plane that crosses the sides `re = m / 2` of the strips is recorded by the sides and
the heights of its crossings and by the strips between them, which lie in the two parts in turn.
In pairs the steps spell the word of a closed curve, so if this word lies in the orbit of
`x ^ A * y ^ B` beside a residue that is no unit, all steps across the strips of the other part go
one way with one shift and wind once.

## Main results

* `Manifold3.SeifertIsotopy.exists_shift_of_sides`

This file contains lemmas and auxiliary definitions only.
-/

open List
open FreeGroup (of)

namespace Manifold3.SeifertIsotopy

/-- The neighbours in a cyclic list of periodic values. -/
theorem exists_eq_of_mem_succPairs {γ : Type*} (F : ℕ → γ) : ∀ (N a : ℕ) {q : γ × γ},
    q ∈ ((List.range' a N).map F).succPairs (F (a + N)) → ∃ r, q = (F r, F (r + 1))
  | 0, a, q, h => by simp [succPairs] at h
  | 1, a, q, h => by
    simp [succPairs] at h
    exact ⟨a, h⟩
  | N + 2, a, q, h => by
    rw [show List.range' a (N + 2) = a :: (a + 1) :: List.range' (a + 1 + 1) N by
      simp [List.range'_succ], map_cons, map_cons, succPairs, mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, rfl⟩
    · refine exists_eq_of_mem_succPairs F (N + 1) (a + 1) ?_
      rw [show List.range' (a + 1) (N + 1) = (a + 1) :: List.range' (a + 1 + 1) N by
        simp [List.range'_succ], map_cons, show a + 1 + (N + 1) = a + (N + 2) by omega]
      exact h

/-- A sum of differences two by two. -/
theorem sum_range_map_sub_two (F : ℕ → ℤ) (a : ℕ) : ∀ N : ℕ,
    ((List.range N).map fun r => F (a + 2 * r + 2) - F (a + 2 * r)).sum = F (a + 2 * N) - F a
  | 0 => by simp
  | N + 1 => by
    rw [range_succ, map_append, sum_append, map_singleton, sum_singleton, sum_range_map_sub_two]
    ring_nf

/-- A product in pairs. -/
theorem prod_range_pairs {G : Type*} [Monoid G] (F : ℕ → G) : ∀ N : ℕ,
    ((List.range (2 * N)).map F).prod =
      ((List.range N).map fun r => F (2 * r) * F (2 * r + 1)).prod
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, range_succ, range_succ, range_succ]
    simp [prod_range_pairs F N]

/-- The product over a period is conjugate to that from the second factor on. -/
theorem isConj_prod_range_succ {G : Type*} [Group G] (F : ℕ → G) {n : ℕ} (h : F n = F 0) :
    IsConj ((List.range n).map fun q => F (q + 1)).prod ((List.range n).map F).prod := by
  refine isConj_iff.2 ⟨F 0, ?_⟩
  have key : ∀ n, F 0 * ((List.range n).map fun q => F (q + 1)).prod =
      ((List.range n).map F).prod * F n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_succ, map_append, map_append, prod_append, prod_append, map_singleton,
        map_singleton, prod_singleton, prod_singleton, ← mul_assoc, ih]
  rw [key, h, mul_inv_cancel_right]

/-- The winding letter of the strip `k` with the exponent of a step of direction `x` and shift
`y`, the part `i` having the first letter. -/
def stepLetter (α β : Fin 3 → ℤ) (i : Fin 3) (k x y : ℤ) : FreeGroup (Fin 2) :=
  of (if stripPart k = i then 0 else 1) ^ stepWinding (α (stripPart k)) (β (stripPart k)) (x, y)

/-- **The level of a line.** A periodic line with steps that are not null, whose word lies in the
orbit of `x ^ A * y ^ B`, crosses each strip of part `i` in one direction with one shift, winding
once, if the residue of the other part is no unit. -/
theorem exists_shift_of_sides (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) {α β : Fin 3 → ℤ}
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (hβi : 2 ≤ β i)
    (hai : IsCoprime (α i) (β i)) (hβj : 2 ≤ β j) (haj : IsCoprime (α j) (β j))
    (hres : ¬β j ∣ α j - 1) (hres' : ¬β j ∣ α j + 1) {P Q : ℤ} (hP : 2 ≤ P) {n : ℕ}
    {κ m f : ℕ → ℤ} (hper : ∀ q, κ (q + n) = κ q + 2 * P ∧ m (q + n) = m q + 2 * P ∧
      f (q + n) = f q + Q)
    (hmem : ∀ q, (m q = κ q ∨ m q = κ q + 1) ∧ (m (q + 1) = κ q ∨ m (q + 1) = κ q + 1))
    (hnext : ∀ q, κ (q + 1) ≠ κ q) (hnull : ∀ q, m (q + 1) = m q → f (q + 1) ≠ f q)
    (h : IsConj ((List.range n).map fun q =>
        stepLetter α β i (κ q) (m (q + 1) - m q) (f (q + 1) - f q)).prod
      (φ (of 0 ^ A * of 1 ^ B))) :
    ∃ d, |α i + β i * d| = 1 ∧ ∀ q, stripPart (κ q) = i →
      m q = κ q ∧ m (q + 1) = κ q + 1 ∧ f (q + 1) = f q + d := by
  obtain ⟨c, hc, hpi, hpj⟩ : ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ (∀ k, stripPart k = i ↔ k % 2 = c) ∧
      ∀ k, stripPart k ≠ i → stripPart k = j := by
    have hs : ∀ k, stripPart k = if k % 2 = 0 then 1 else 2 := fun k => by
      simp only [stripPart, Int.even_iff]
    fin_cases i <;> fin_cases j <;> simp at hi hj hij
    · exact ⟨0, .inl rfl, fun k => by rw [hs]; split_ifs with e <;> simp [e], fun k => by
        rw [hs]; split_ifs <;> simp⟩
    · exact ⟨1, .inr rfl, fun k => by
        rw [hs]; split_ifs with e
        · simp; omega
        · simp; omega, fun k => by rw [hs]; split_ifs <;> simp⟩
  have hflip : ∀ q, (κ (q + 1) - κ q) % 2 = 1 := fun q => by
    have := (hmem q).2
    have := (hmem (q + 1)).1
    have := hnext q
    omega
  have hparity : ∀ q : ℕ, (κ q - κ 0 - q) % 2 = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => have := hflip q; push_cast; omega
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := by
    have h1 := hparity n
    have h2 := (hper 0).1
    rw [zero_add] at h2
    exact ⟨n / 2, by omega⟩
  set a : ℕ := if κ 0 % 2 = c then 0 else 1 with ha
  have hpar : ∀ r : ℕ, stripPart (κ (a + 2 * r)) = i ∧ stripPart (κ (a + 2 * r + 1)) = j := by
    intro r
    have h1 := hparity (a + 2 * r)
    have h2 := hparity (a + 2 * r + 1)
    push_cast at h1 h2
    refine ⟨(hpi _).2 ?_, hpj _ fun e => ?_⟩
    · rw [ha] at h1 ⊢; split_ifs at h1 ⊢ <;> simp at h1 ⊢ <;> omega
    · have := (hpi _).1 e
      rw [ha] at h2 this; split_ifs at h2 this <;> simp at h2 this <;> omega
  set st : ℕ → ℤ × ℤ := fun q => (m (q + 1) - m q, f (q + 1) - f q) with hst
  have hstper : ∀ q, st (q + 2 * N) = st q := fun q => by
    simp only [hst, show q + 2 * N + 1 = q + 1 + 2 * N by ring, (hper _).2.1, (hper _).2.2]
    ext <;> ring
  set F : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun r => (st (a + 2 * r), st (a + 2 * r + 1)) with hF
  set w := (List.range N).map F with hwdef
  have hdirs : ∀ q, |(st q).1| ≤ 1 := fun q => by
    obtain ⟨h1, h2⟩ := hmem q
    simp only [hst, abs_le]
    omega
  have hzero : ∀ q, (st q).1 = 0 → (st q).2 ≠ 0 := fun q e e' =>
    hnull q (by simp only [hst] at e; omega) (by simp only [hst] at e'; omega)
  have hadj : ∀ q, (st q).1 = 0 ∨ (st (q + 1)).1 = 0 ∨ (st q).1 = (st (q + 1)).1 := fun q => by
    have := hmem q
    have := hmem (q + 1)
    have := hnext q
    simp only [hst]
    omega
  have hlink' : ∀ p ∈ w.cyclicPairs, p.1.2.1 = 0 ∨ p.2.1.1 = 0 ∨ p.1.2.1 = p.2.1.1 := by
    intro p hp
    rcases N with - | N
    · simp [hwdef, cyclicPairs] at hp
    have hFN : F (N + 1) = F 0 := by
      simp only [hF, show a + 2 * (N + 1) = a + 2 * 0 + 2 * (N + 1) by ring, hstper,
        show a + 2 * 0 + 2 * (N + 1) + 1 = a + 2 * 0 + 1 + 2 * (N + 1) by ring]
    have : p ∈ ((List.range' 0 (N + 1)).map F).succPairs (F (0 + (N + 1))) := by
      rw [zero_add, hFN, ← List.range_eq_range']
      rw [hwdef, List.range_succ_eq_map, map_cons] at hp
      rw [List.range_succ_eq_map, map_cons]
      exact hp
    obtain ⟨r, rfl⟩ := exists_eq_of_mem_succPairs F _ _ this
    exact hadj (a + 2 * r + 1)
  -- the directions add up to the period in each part
  set g : ℕ → ℤ := fun q => (m q + 1 - c) / 2 with hg
  have hstep : ∀ r, (st (a + 2 * r)).1 = g (a + 2 * r + 2) - g (a + 2 * r) := fun r => by
    have h1 := (hpi _).1 (hpar r).1
    have h2 : ¬κ (a + 2 * r + 1) % 2 = c := fun e =>
      hij ((hpi _).2 e ▸ (hpar r).2)
    have := hmem (a + 2 * r)
    have h3 := hmem (a + 2 * r + 1)
    rw [show a + 2 * r + 1 + 1 = a + 2 * r + 2 by ring] at h3
    simp only [hst, hg]
    omega
  have hPa := (hper a).2.1
  have hdir : (w.map fun p => p.1.1).sum = P := by
    rw [hwdef, map_map, show ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) ∘ F) =
      fun r => g (a + 2 * r + 2) - g (a + 2 * r) from funext hstep, sum_range_map_sub_two]
    simp only [hg]
    omega
  have hdir' : (w.map fun p => p.2.1).sum = P := by
    have e : ∀ l : List ℕ, (l.map fun r => (st (a + 2 * r)).1).sum +
        (l.map fun r => (st (a + 2 * r + 1)).1).sum =
          (l.map fun r => m (a + 2 * r + 2) - m (a + 2 * r)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih => simp only [map_cons, sum_cons, hst] at ih ⊢; linarith
    have h3 := e (List.range N)
    rw [sum_range_map_sub_two] at h3
    rw [hwdef, map_map] at hdir ⊢
    simp only [Function.comp_def, hF] at hdir ⊢
    linarith
  -- the word
  let G : ℕ → FreeGroup (Fin 2) := fun q => stepLetter α β i (κ q) (st q).1 (st q).2
  have hG : ∀ q, G (q + 2 * N) = G q := fun q => by
    have : stripPart (κ (q + 2 * N)) = stripPart (κ q) := by
      simp [stripPart, (hper q).1, Int.even_add]
    simp only [G, stepLetter, hstper, this]
  have hconj : IsConj ((List.range (2 * N)).map fun q => G (a + q)).prod
      ((List.range (2 * N)).map G).prod := by
    rw [ha]
    split_ifs
    · simp only [zero_add]
      rfl
    · simpa [add_comm] using isConj_prod_range_succ G (by simpa using hG 0)
  have hword : stepWord (α i) (β i) (α j) (β j) w =
      ((List.range (2 * N)).map fun q => G (a + q)).prod := by
    rw [prod_range_pairs, stepWord, hwdef, map_map]
    refine congrArg List.prod (map_congr_left fun r _ => ?_)
    simp only [Function.comp_apply, hF, G, stepLetter, ← add_assoc, (hpar r).1, (hpar r).2, if_true,
      if_neg hij.symm]
  obtain ⟨d, hd, hall⟩ := exists_shift_of_isConj φ A B hβi hai hβj haj hres hres'
    (w := w) (P := P)
    (fun p hp => by
      obtain ⟨r, -, rfl⟩ := mem_map.1 hp
      exact ⟨hdirs _, hdirs _, hzero _, hzero _⟩)
    (fun p hp => by
      obtain ⟨r, -, rfl⟩ := mem_map.1 hp
      exact hadj (a + 2 * r))
    hlink' hP hdir hdir' (hword ▸ hconj.trans h)
  refine ⟨d, hd, fun q hq => ?_⟩
  have h1 := (hpi _).1 hq
  have h2 := hparity q
  -- the step is one of a pair, up to periods
  obtain ⟨t, r, hr, ht⟩ : ∃ t r : ℕ, r < N ∧ q + 2 * N = a + 2 * r + 2 * N * t := by
    have hN : 0 < N := by
      by_contra hN
      obtain rfl : N = 0 := by omega
      have := (hper 0).1
      simp at this
      omega
    obtain ⟨s, hs⟩ : ∃ s, q + 2 * N = a + 2 * s := by
      refine ⟨(q + 2 * N - a) / 2, ?_⟩
      rw [ha] at *
      split_ifs at * <;> omega
    exact ⟨s / N, s % N, Nat.mod_lt _ hN, by rw [hs, mul_assoc]; conv_lhs => rw [← Nat.mod_add_div s N]
                                             ring⟩
  have hmany : ∀ (p t : ℕ), st (p + 2 * N * t) = st p := fun p t => by
    induction t with
    | zero => simp
    | succ t ih => rw [mul_add, mul_one, ← add_assoc, hstper, ih]
  have hsq : st q = (1, d) := by
    rw [← hstper q, ht, hmany]
    exact hall (F r) (mem_map.2 ⟨r, mem_range.2 hr, rfl⟩)
  simp only [hst, Prod.mk.injEq] at hsq
  have := hmem q
  omega

end Manifold3.SeifertIsotopy
