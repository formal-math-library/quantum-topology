/-
Three floors and their twins among the floors of a straight wave.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThreeFloors

/-!
# Three floors and twins of three floors

The twin of periodic numbers exchanges the two levels of the part of multiplicity two and changes
a level of the other part by the levels beside it, as the twist does with the heights of a line.
Steps of a wave that leave the unit level in one strip of a period give three floors, and those
whose exchanged steps do so give twins of three floors. A run in the orbit of a commutator whose
two gaps differ by three has one letter or two on one side of its change of sign.

## Main definitions

* `Manifold3.SeifertIsotopy.twinFloors`: the numbers with the pairs exchanged.
* `Manifold3.SeifertIsotopy.IsThreePattern`: three floors or a twin of three floors.

## Main results

* `Manifold3.SeifertIsotopy.exists_threePattern_of_steps`
* `Manifold3.SeifertIsotopy.short_side_of_run`

This file contains lemmas and auxiliary definitions only.
-/

open Function List
open FreeGroup (of syllableProd IsTight)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The numbers with the two beside each strip of the part `i` exchanged, the left one raised by
`d` and the right one lowered by `d - 1`: the integral parts of the heights of the twin. -/
def twinFloors (i : Fin 3) (d : ℤ) (n : ℤ → ℤ) (m : ℤ) : ℤ :=
  if stripPart m = i then n (m + 1) - (d - 1) else n (m - 1) + d

/-- The numbers are three floors, or become so when the levels of the part `q` are exchanged. -/
def IsThreePattern (α : Fin 3 → ℤ) (P : ℤ) (q r : Fin 3) (e : ℤ) (n : ℤ → ℤ) : Prop :=
  IsThreeFloors α P q r n ∨ IsThreeFloors α P q r (twinFloors q (e + 1) n)

/-- Of two neighbouring strips one is of the part. -/
theorem stripPart_next {i : Fin 3} (hi : i ≠ 0) (m : ℤ) :
    (stripPart (m + 1) = i ↔ stripPart m ≠ i) := by
  simp only [stripPart, Int.even_add_one]
  split_ifs <;> fin_cases i <;> simp at hi ⊢

/-- **The steps of the twin.** -/
theorem twinFloors_step {i : Fin 3} (hi : i ≠ 0) (d : ℤ) (n : ℤ → ℤ) (m : ℤ) :
    twinFloors i d n (m + 1) - twinFloors i d n m =
      if stripPart m = i then (2 * d - 1) - (n (m + 1) - n m)
      else (n (m + 2) - n (m - 1)) - (2 * d - 1) := by
  have hnext := stripPart_next hi m
  by_cases h : stripPart m = i
  · simp [twinFloors, h, show stripPart (m + 1) ≠ i from fun e => hnext.1 e h]; ring
  · simp [twinFloors, h, hnext.2 h, show m + 1 + 1 = m + 2 by ring]; ring

/-- The place in a period. -/
theorem exists_place (k m : ℤ) {N : ℕ} (hN : 0 < N) :
    ∃ i < 2 * N, ((m - k) % (2 * (N : ℤ))).toNat = i ∧ stripPart m = stripPart (k + i) ∧
      ∃ z : ℤ, m = k + i + 2 * N * z := by
  have h0 := Int.emod_nonneg (m - k) (show (2 * (N : ℤ)) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (m - k) (show (0 : ℤ) < 2 * N by omega)
  have h2 := Int.emod_add_mul_ediv (m - k) (2 * N)
  refine ⟨_, by omega, rfl, ?_, (m - k) / (2 * N), by omega⟩
  conv_lhs => rw [show m = k + ((m - k) % (2 * (N : ℤ))).toNat + 2 * (N * ((m - k) / (2 * N))) by
    rw [← mul_assoc]; omega]
  simp [stripPart, Int.even_add]

/-- **The differences of the floors of a wave are its steps.** -/
theorem IsWaveFloors.step {c : ℝ → ℂ} {a b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ} {below : Bool}
    {n : ℤ → ℤ} (h : IsWaveFloors c b k P α₀ s below n) (hrise : (c b).im = (c a).im + α₀) {N : ℕ}
    (hN : (N : ℤ) = P) (hpos : 0 < N) (m : ℤ) :
    n (m + 1) - n m =
      waveStep (waveHeights c a b P s) N below ((m - k) % (2 * (N : ℤ))).toNat := by
  obtain ⟨i, hi, he, -, z, rfl⟩ := exists_place k m hpos
  rw [he]
  have hshift : ∀ (x z : ℤ), n (x + 2 * N * z) = n x + α₀ * z := fun x z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ z ih =>
      rw [show x + 2 * (N : ℤ) * ((z : ℤ) + 1) = x + 2 * N * z + 2 * P by rw [← hN]; ring,
        h.period, ih]
      ring
    | pred z ih =>
      have := h.period (x + 2 * N * (-(z : ℤ) - 1))
      rw [show x + 2 * (N : ℤ) * (-(z : ℤ) - 1) + 2 * P = x + 2 * N * -(z : ℤ) by
        rw [← hN]; ring, ih] at this
      linarith
  set y := waveHeights c a b P s with hy
  have hval : ∀ l : ℕ, l ≤ 2 * N →
      n (k + l) = ⌊y l⌋ - if l = 0 ∨ l = 2 * N then cond below 1 0 else 0 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · have e := h.period k
      rw [h.last, hrise, Int.floor_add_intCast] at e
      simp [hy, waveHeights] at e ⊢
      linarith
    rcases hl.eq_or_lt with rfl | hlt
    · rw [show (((2 * N : ℕ)) : ℤ) = 2 * P by push_cast; rw [hN], h.last]
      simp [hy, waveHeights, hpos.ne', hN]
    · rw [h.inside l (by omega) (by omega), hy, waveHeights_of_mem h0 (by omega)]
      simp [h0.ne', hlt.ne]
  rw [show k + (i : ℤ) + 2 * N * z + 1 = k + (i + 1 : ℕ) + 2 * N * z by push_cast; ring, hshift,
    hshift, hval i hi.le, hval (i + 1) hi]
  simp only [waveStep, hi.ne, or_false, Nat.succ_ne_zero, false_or]
  ring

/-- Moved down at the spots, the first step is one more and the last one less. -/
theorem waveStep_true (y : ℕ → ℝ) (N i : ℕ) :
    waveStep y N true i = waveStep y N false i + (if i = 0 then 1 else 0) -
      (if i + 1 = 2 * N then 1 else 0) := by
  simp only [waveStep, cond_true, cond_false]
  split_ifs <;> omega

/-- In a period a remainder is a number exactly where their difference is a multiple. -/
theorem mod_eq_iff_dvd_sub {N a b : ℕ} (hb : b < 2 * N) :
    a % (2 * N) = b ↔ (2 * (N : ℤ)) ∣ (b : ℤ) - a := by
  have h := Nat.modEq_iff_dvd (a := a) (b := b) (n := 2 * N)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hb] at h
  exact_mod_cast h

/-- **Three floors from the steps.** -/
theorem isThreeFloors_of_steps {α : Fin 3 → ℤ} {q r : Fin 3} {k : ℤ} {N : ℕ} (hN : 0 < N)
    {n : ℤ → ℤ} {d : ℕ → ℤ}
    (hstep : ∀ m, n (m + 1) - n m = d ((m - k) % (2 * (N : ℤ))).toNat) {σ l : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hl : α r + 3 * l = σ) {i₀ : ℕ} (hi₀ : i₀ < 2 * N)
    (hr₀ : stripPart (k + i₀) = r) (hd₀ : d i₀ = l - σ)
    (hdr : ∀ i < 2 * N, i ≠ i₀ → stripPart (k + i) = r → d i = l)
    (hdq : ∀ i < 2 * N, stripPart (k + i) = q →
      α q + 2 * d i =
        if (i + 1) % (2 * N) = i₀ ∨ (i₀ + 1) % (2 * N) = i then σ else -σ) :
    IsThreeFloors α N q r n := by
  refine ⟨σ, l, k + i₀, hσ, hl, hr₀, ?_, fun m hm hnd => ?_, fun m hm => ?_⟩
  · have := hstep (k + i₀)
    rw [show k + (i₀ : ℤ) - k = i₀ by ring,
      Int.emod_eq_of_lt (Int.natCast_nonneg i₀) (by omega), Int.toNat_natCast, hd₀] at this
    linarith
  · obtain ⟨i, hi, he, hpart, z, hz⟩ := exists_place k m hN
    have := hstep m
    rw [he, hdr i hi (fun e => hnd ⟨z, by rw [hz, e]; ring⟩) (hpart ▸ hm)] at this
    linarith
  · obtain ⟨i, hi, he, hpart, z, hz⟩ := exists_place k m hN
    rw [hstep m, he, hdq i hi (hpart ▸ hm)]
    have h1 : (i + 1) % (2 * N) = i₀ ↔ 2 * (N : ℤ) ∣ m - (k + i₀) + 1 := by
      rw [mod_eq_iff_dvd_sub hi₀, dvd_sub_comm]
      rw [show m - (k + (i₀ : ℤ)) + 1 = (((i + 1 : ℕ) : ℤ) - i₀) + 2 * N * z by
        push_cast; rw [hz]; ring]
      exact (Int.dvd_add_left (dvd_mul_right _ _)).symm
    have h2 : (i₀ + 1) % (2 * N) = i ↔ 2 * (N : ℤ) ∣ m - (k + i₀) - 1 := by
      rw [mod_eq_iff_dvd_sub hi]
      rw [show m - (k + (i₀ : ℤ)) - 1 = ((i : ℤ) - ((i₀ + 1 : ℕ) : ℤ)) + 2 * N * z by
        push_cast; rw [hz]; ring]
      exact (Int.dvd_add_left (dvd_mul_right _ _)).symm
    simp only [h1, h2, or_comm (a := 2 * (N : ℤ) ∣ m - (k + i₀) + 1)]

/-- The exchanged steps of a period. -/
def twinStep (q : Fin 3) (e k : ℤ) (N : ℕ) (d : ℕ → ℤ) (i : ℕ) : ℤ :=
  if stripPart (k + i) = q then 2 * e + 1 - d i
  else d ((i + (2 * N - 1)) % (2 * N)) + d i + d ((i + 1) % (2 * N)) - (2 * e + 1)

/-- The twin of numbers with given steps has the exchanged steps. -/
theorem twinFloors_step_eq {q : Fin 3} (hq : q ≠ 0) {e k : ℤ} {N : ℕ} (hN : 0 < N) {n : ℤ → ℤ}
    {d : ℕ → ℤ} (hstep : ∀ m, n (m + 1) - n m = d ((m - k) % (2 * (N : ℤ))).toNat) (m : ℤ) :
    twinFloors q (e + 1) n (m + 1) - twinFloors q (e + 1) n m =
      twinStep q e k N d ((m - k) % (2 * (N : ℤ))).toNat := by
  obtain ⟨i, hi, he, hpart, z, hz⟩ := exists_place k m hN
  rw [twinFloors_step hq, he, twinStep, hpart, hstep m, he]
  split_ifs with h
  · ring
  have hmove : ∀ (j : ℕ) (t : ℤ), t - k = (j : ℤ) + 2 * N * z →
      n (t + 1) - n t = d (j % (2 * N)) := fun j t ht => by
    rw [hstep t, ht, Int.add_mul_emod_self_left]
    norm_cast
  have g1 := hmove (i + 1) (m + 1) (by push_cast; rw [hz]; ring)
  have g0 : n m - n (m - 1) = d ((i + (2 * N - 1)) % (2 * N)) := by
    have e := hstep (m - 1)
    rw [sub_add_cancel] at e
    rw [e]
    congr 1
    rw [show m - 1 - k = ((i + (2 * N - 1) : ℕ) : ℤ) + 2 * N * (z - 1) by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hz]; ring,
      Int.add_mul_emod_self_left]
    norm_cast
  have g := hstep m
  rw [he] at g
  rw [show m + 1 + 1 = m + 2 by ring] at g1
  linarith

/-- **The steps of a wave that give three floors**, or whose exchanged steps do. -/
theorem exists_threePattern_of_steps {α : Fin 3 → ℤ} {q r : Fin 3} (hq : q ≠ 0) {e : ℤ}
    {c : ℝ → ℂ} {a b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ} (hrise : (c b).im = (c a).im + α₀) {N : ℕ}
    (hN : (N : ℤ) = P) (hpos : 0 < N) (below : Bool) (twin : Bool) {d : ℕ → ℤ}
    (hd : d = waveStep (waveHeights c a b P s) N below) {σ l : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hl : α r + 3 * l = σ) {i₀ : ℕ} (hi₀ : i₀ < 2 * N) (hr₀ : stripPart (k + i₀) = r)
    (hd₀ : cond twin (twinStep q e k N d i₀) (d i₀) = l - σ)
    (hdr : ∀ i < 2 * N, i ≠ i₀ → stripPart (k + i) = r →
      cond twin (twinStep q e k N d i) (d i) = l)
    (hdq : ∀ i < 2 * N, stripPart (k + i) = q →
      α q + 2 * cond twin (twinStep q e k N d i) (d i) =
        if (i + 1) % (2 * N) = i₀ ∨ (i₀ + 1) % (2 * N) = i then σ else -σ) :
    ∃ below n, IsWaveFloors c b k P α₀ s below n ∧ IsThreePattern α P q r e n := by
  obtain ⟨n, hn, -⟩ := exists_isWaveFloors (k := k) (s := s) hrise hN hpos below
  have hstep : ∀ m, n (m + 1) - n m = d ((m - k) % (2 * (N : ℤ))).toNat := fun m =>
    hd ▸ hn.step hrise hN hpos m
  refine ⟨below, n, hn, ?_⟩
  rw [← hN]
  cases twin
  · exact .inl (isThreeFloors_of_steps hpos hstep hσ hl hi₀ hr₀ hd₀ hdr hdq)
  · exact .inr (isThreeFloors_of_steps hpos (twinFloors_step_eq hq hpos hstep) hσ hl hi₀ hr₀ hd₀
      hdr hdq)

/-- **One side of a change of sign is short.** Where the two values of the gaps differ by three or
more and both sides have inner gaps, `p` on one side and `p'` on the other, they differ by `3 * p`
and one side has one inner gap. -/
theorem short_side_of_run (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0) {m : ℕ}
    {σ : ℕ → Bool} {ρ : ℕ → ℤ} {g : ℤ} {rest : List (Bool × ℤ)} {p p' : ℤ}
    (hs : IsTight ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
    (h : IsConj (syllableProd ((range m).map (fun i => (σ i, ρ i)) ++ (σ m, g) :: rest))
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hpp : 3 ≤ |p - p'|) {A : ℕ} (hA : A < m) (hsign : ∀ i ≤ m, σ i = decide (i ≤ A)) (ε : Bool)
    (hval : ∀ i < m, ρ i = bif ε then (if i ≤ A then p else p') else (if i < A then p' else p))
    (hA1 : 1 ≤ A) (hA2 : A + 2 ≤ m) : p - p' = 3 * p ∧ (A = 1 ∨ m = A + 2) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = A + 1 + b := ⟨m - (A + 1), by omega⟩
  have hlist : (range (A + 1 + b)).map (fun i => (σ i, ρ i)) =
      replicate A (true, bif ε then p else p') ++
        (true, p) :: replicate b (false, bif ε then p' else p) := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp only [length_map, length_range] at h₁
    simp only [getElem_map, getElem_range]
    rw [hsign i h₁.le, hval i h₁]
    rcases lt_trichotomy i A with hi | rfl | hi
    · rw [getElem_append_left (by simpa using hi)]
      cases ε <;> simp [hi, hi.le]
    · rw [getElem_append_right (by simp)]
      cases ε <;> simp
    · rw [getElem_append_right (by simp; omega)]
      obtain ⟨t, ht⟩ : ∃ t, i - A = t + 1 := ⟨i - A - 1, by omega⟩
      cases ε <;> simp [ht, hi.not_ge, show ¬i < A by omega]
  rw [hlist, hsign _ le_rfl] at hs h
  simp only [show ¬A + 1 + b ≤ A by omega, decide_false] at hs h
  cases ε
  · obtain ⟨-, hcase⟩ := FreeGroup.le_of_run_before_change_of_isConj_commutator φ hn hs h
      (a := A) (b := b) (by omega) (k := p) (R := p - p') hpp (e := true) (g := g)
      (rest := rest) (by simp [append_assoc, IsRotated.refl])
    rcases hcase with h0 | h0 | ⟨hR, h0⟩ <;> omega
  · obtain ⟨-, hcase⟩ := FreeGroup.le_of_run_of_isConj_commutator φ hn hs h
      (a := A) (b := b) (by omega) (k := p) (R := p - p') hpp (e := true) (g := g)
      (rest := rest) (by
        simp only [sub_sub_cancel, Bool.not_true, cond_true]
        rw [replicate_succ']
        simp [append_assoc, IsRotated.refl])
    rcases hcase with h0 | h0 | ⟨hR, h0⟩ <;> omega

end Manifold3.SeifertIsotopy
