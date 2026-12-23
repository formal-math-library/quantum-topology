/-
Complements of the colours of an admissible colouring along a colouring of level three.
-/
import Canon.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.Complement
import Canon.Lemmas.TuraevViro.StateSum

/-!
# Level three splits off the Turaev–Viro state sum at odd levels

For odd `r`, replacing colours `i` by `r - 2 - i` on the edges where an admissible colouring of
level three is one keeps the weight, so the state sum of level `r` is the number of admissible
colourings of level three, over `2` to the number of vertices, times the `SO(3)` state sum.

## Main results

* `TuraevViro.GluedTetrahedra.turaevViro_eq_card_mul_turaevViroSO3`: the factorisation.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- The face symbol is unchanged by a cyclic shift of its colours. -/
theorem faceSymbol_cycle (A : Kˣ) (i j k : ℕ) : faceSymbol A i j k = faceSymbol A j k i := by
  rw [faceSymbol, faceSymbol, show j + k + i = i + j + k by ring]
  ring

/-- Two colours of a face symbol may be complemented at a primitive `2r`-th root of unity. -/
theorem faceSymbol_sub_sub {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k : ℕ} (h : Admissible r i j k) :
    faceSymbol A (r - 2 - i) (r - 2 - j) k = faceSymbol A i j k := by
  obtain ⟨hi, hj, hk, h4, h5, h6, ⟨s, h7⟩, hs⟩ := h
  obtain ⟨t, rfl⟩ := hr
  have hq := qIntNeZero_of_isPrimitiveRoot_two_mul ⟨t, rfl⟩ hA
  have hv : (A ^ 2) ^ (2 * t + 1) = 1 := by rw [← pow_mul, hA.pow_eq_one]
  have h2 := val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (K := K) (show 3 ≤ 2 * t + 1 by omega)
    hA
  obtain ⟨a, rfl⟩ : ∃ a, i = a + (s - j) := ⟨s - k, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨s - (a + (s - j)), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = b + c := ⟨s - (a + b), by omega⟩
  have hc : s - (a + b) = c := by omega
  rw [hc] at *
  have e1 : (2 * t + 1 - 2 - (a + c) + (2 * t + 1 - 2 - (a + b)) + (b + c)) / 2 =
      2 * t + 1 - 2 - a := by omega
  have e2 : (2 * t + 1 - 2 - (a + c) + (2 * t + 1 - 2 - (a + b)) - (b + c)) / 2 =
      2 * t + 1 - 1 - (a + b + c + 1) := by omega
  have e3 : (2 * t + 1 - 2 - (a + b) + (b + c) - (2 * t + 1 - 2 - (a + c))) / 2 = c := by omega
  have e4 : (b + c + (2 * t + 1 - 2 - (a + c)) - (2 * t + 1 - 2 - (a + b))) / 2 = b := by omega
  have e5 : 2 * t + 1 - 2 - a + 1 = 2 * t + 1 - 1 - a := by omega
  have e6 : (a + c + (a + b) + (b + c)) / 2 = a + b + c := by omega
  have e7 : (a + c + (a + b) - (b + c)) / 2 = a := by omega
  have e8 : (a + b + (b + c) - (a + c)) / 2 = b := by omega
  have e9 : (b + c + (a + c) - (a + b)) / 2 = c := by omega
  have n1 := hq.qFactorial_ne_zero (show 2 * t + 1 - 1 - a < 2 * t + 1 by omega)
  have n2 := hq.qFactorial_ne_zero (show a + b + c + 1 < 2 * t + 1 by omega)
  have E1 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv h2
    (show a < 2 * t + 1 by omega)
  have E2 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv h2
    (show a + b + c + 1 < 2 * t + 1 by omega)
  have hsign : (-1 : K) ^ (2 * t + 1 - 2 - a) = -(-1) ^ a := by
    have h8 : (-1 : K) ^ (2 * t + 1 - 2 - a) * (-1) ^ a = -1 := by
      rw [← pow_add, show 2 * t + 1 - 2 - a + a = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have h9 : ((-1 : K) ^ a) * (-1) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : K) ^ a * h8 - (-1 : K) ^ (2 * t + 1 - 2 - a) * h9
  simp only [faceSymbol, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rw [div_eq_div_iff n1 n2]
  linear_combination (-1 : K) ^ (2 * t + 1 - 2 - a) * qFactorial (A ^ 2) c *
      qFactorial (A ^ 2) b * E2 -
    (-1 : K) ^ (a + b + c) * qFactorial (A ^ 2) b * qFactorial (A ^ 2) c * E1 +
    qFactorial (A ^ 2) c * qFactorial (A ^ 2) b * (-1 : K) ^ (a + b + c + 1) *
      qFactorial (A ^ 2) (2 * t + 1 - 1) * hsign

/-- The first two columns of a `6j`-symbol may be exchanged. -/
theorem sixJ_swap_columns (A : Kˣ) (i j k l m n : ℕ) :
    sixJ A i j k l m n = sixJ A j i k m l n := by
  unfold sixJ
  simp only []
  rw [show j + i + k = i + j + k by ring, show j + i + m + l = i + j + l + m by ring,
    show k + m + l = k + l + m by ring, max_max_max_comm, min_right_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The columns of a `6j`-symbol may be shifted cyclically. -/
theorem sixJ_cycle_columns (A : Kˣ) (i j k l m n : ℕ) :
    sixJ A i j k l m n = sixJ A j k i m n l := by
  unfold sixJ
  simp only []
  rw [show j + k + i = i + j + k by ring, show j + n + l = j + l + n by ring,
    show k + m + l = k + l + m by ring, show j + i + m + l = i + j + l + m by ring,
    show k + i + n + l = i + k + l + n by ring]
  have hmax : max (max ((i + j + k) / 2) ((i + m + n) / 2))
      (max ((j + l + n) / 2) ((k + l + m) / 2)) =
      max (max ((i + j + k) / 2) ((j + l + n) / 2)) (max ((k + l + m) / 2) ((i + m + n) / 2)) := by
    simp only [max_comm, max_left_comm]
  have hmin : min (min ((i + j + l + m) / 2) ((i + k + l + n) / 2)) ((j + k + m + n) / 2) =
      min (min ((j + k + m + n) / 2) ((i + j + l + m) / 2)) ((i + k + l + n) / 2) := by
    simp only [min_comm, min_left_comm]
  rw [hmax, hmin]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The rows of a `6j`-symbol may be exchanged in its first two columns. -/
theorem sixJ_swap_rows (A : Kˣ) (i j k l m n : ℕ) : sixJ A i j k l m n = sixJ A l m k i j n := by
  unfold sixJ
  simp only []
  rw [show l + m + k = k + l + m by ring, show l + j + n = j + l + n by ring,
    show m + i + n = i + m + n by ring, show k + i + j = i + j + k by ring,
    show l + m + i + j = i + j + l + m by ring, show l + k + i + n = i + k + l + n by ring,
    show m + k + j + n = j + k + m + n by ring]
  have hmax : max (max ((i + j + k) / 2) ((i + m + n) / 2))
      (max ((j + l + n) / 2) ((k + l + m) / 2)) =
      max (max ((k + l + m) / 2) ((j + l + n) / 2)) (max ((i + m + n) / 2) ((i + j + k) / 2)) := by
    simp only [max_comm, max_left_comm]
  rw [hmax]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Three colours at a vertex, or four off two opposite edges, may be complemented in a
`6j`-symbol. -/
theorem sixJ_sub_both {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k l m n : ℕ} (h1 : Admissible r i j k) (h2 : Admissible r i m n)
    (h3 : Admissible r j l n) (h4 : Admissible r k l m) :
    sixJ A i j k (r - 2 - l) (r - 2 - m) (r - 2 - n) = sixJ A i j k l m n ∧
      sixJ A (r - 2 - i) (r - 2 - j) k (r - 2 - l) (r - 2 - m) n = sixJ A i j k l m n := by
  have first := sixJ_sub_sub_sub hr hA h1 h2 h3 h4
  refine ⟨first, ?_⟩
  have hn : r - 2 - (r - 2 - n) = n := by
    have := h2.2.2.1
    omega
  have step := sixJ_sub_sub_sub hr hA h4.rotate.sub_sub h3.rotate.sub_sub.swap_right
    h2.rotate.sub_sub.swap_right h1.rotate.rotate
  rw [hn] at step
  rw [sixJ_swap_rows A (r - 2 - i) (r - 2 - j) k (r - 2 - l) (r - 2 - m) n, step,
    ← sixJ_swap_rows A i j k (r - 2 - l) (r - 2 - m) (r - 2 - n), first]

/-- The weight `(-1)^i [i + 1]` of an edge is that of the complementary colour. -/
theorem edgeWeight_sub {A : Kˣ} {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r)) {i : ℕ} (hi : i + 2 ≤ r) :
    (-1 : K) ^ (r - 2 - i) * qInt (A ^ 2) ((r - 2 - i : ℕ) + 1) =
      (-1) ^ i * qInt (A ^ 2) (i + 1) := by
  have hv : (A ^ 2) ^ r = 1 := by rw [← pow_mul, hA.pow_eq_one]
  have h2 := val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (K := K) hr3 hA
  have h := qInt_natCast_sub_of_pow_eq_one hv h2 ((i : ℤ) + 1)
  have e : (((r - 2 - i : ℕ) : ℤ) + 1) = (r : ℤ) - ((i : ℤ) + 1) := by omega
  rw [e, h]
  obtain ⟨t, rfl⟩ := hr
  have hp : (-1 : K) ^ (2 * t + 1 - 2 - i) = -(-1) ^ i := by
    have h3 : (-1 : K) ^ (2 * t + 1 - 2 - i) * (-1) ^ i = -1 := by
      rw [← pow_add, show 2 * t + 1 - 2 - i + i = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]
      simp
    have h1 : ((-1 : K) ^ i) * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    linear_combination (-1 : K) ^ i * h3 - (-1 : K) ^ (2 * t + 1 - 2 - i) * h1
  rw [hp]
  ring

/-- Complementing an admissible triple where an admissible triple of level three is one leaves it
admissible. -/
theorem Admissible.complement {r i j k a b d : ℕ} (h : Admissible r i j k)
    (h3 : Admissible 3 a b d) :
    Admissible r (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
      (if d = 0 then k else r - 2 - k) := by
  obtain ⟨ha, hb, hd, -, -, -, he, -⟩ := h3
  rw [Nat.even_iff] at he
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · exact h
  · exact h.rotate.sub_sub.rotate.rotate
  · exact h.rotate.rotate.sub_sub.rotate
  · exact h.sub_sub

/-- Complementing along a triple of level three keeps the face symbol. -/
theorem faceSymbol_complement {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k a b d : ℕ} (h : Admissible r i j k) (h3 : Admissible 3 a b d) :
    faceSymbol A (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
      (if d = 0 then k else r - 2 - k) = faceSymbol A i j k := by
  obtain ⟨ha, hb, hd, -, -, -, he, -⟩ := h3
  rw [Nat.even_iff] at he
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · rw [faceSymbol_cycle, faceSymbol_sub_sub hr hA h.rotate,
      ← faceSymbol_cycle]
  · rw [faceSymbol_cycle, faceSymbol_cycle,
      faceSymbol_sub_sub hr hA h.rotate.rotate,
      ← faceSymbol_cycle, ← faceSymbol_cycle]
  · exact faceSymbol_sub_sub hr hA h

/-- Complementing along six colours of level three keeps the `6j`-symbol. -/
theorem sixJ_complement {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k l m n a b c d e f : ℕ} (h1 : Admissible r i j k) (h2 : Admissible r i m n)
    (h3 : Admissible r j l n) (h4 : Admissible r k l m) (g1 : Admissible 3 a b c)
    (g2 : Admissible 3 a e f) (g3 : Admissible 3 b d f) (g4 : Admissible 3 c d e) :
    sixJ A (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
        (if c = 0 then k else r - 2 - k) (if d = 0 then l else r - 2 - l)
        (if e = 0 then m else r - 2 - m) (if f = 0 then n else r - 2 - n) =
      sixJ A i j k l m n := by
  obtain ⟨ha, hb, hc, -, -, -, e1, -⟩ := g1
  obtain ⟨-, he, hf, -, -, -, e2, -⟩ := g2
  obtain ⟨-, hd, -, -, -, -, e3, -⟩ := g3
  obtain ⟨-, -, -, -, -, -, e4, -⟩ := g4
  rw [Nat.even_iff] at e1 e2 e3 e4
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · exact (sixJ_sub_both hr hA h1 h2 h3 h4).1
  · rw [sixJ_cycle_columns, sixJ_swap_rows,
      (sixJ_sub_both hr hA h2.rotate h4.rotate.rotate h3.rotate.rotate h1).1,
      sixJ_cycle_columns A i j k, sixJ_swap_rows A j k i]
  · rw [sixJ_cycle_columns,
      (sixJ_sub_both hr hA h1.rotate h3.swap_right h4.swap_right h2).2,
      sixJ_cycle_columns A i j k]
  · rw [sixJ_swap_columns, sixJ_cycle_columns, sixJ_swap_rows,
      (sixJ_sub_both hr hA h3.rotate h4.rotate.swap_right h2.rotate.rotate
        h1.rotate.swap_right).1,
      sixJ_swap_columns A i j k, sixJ_cycle_columns A j i k,
      sixJ_swap_rows A i k j]
  · rw [sixJ_cycle_columns, sixJ_cycle_columns,
      (sixJ_sub_both hr hA h1.rotate.rotate h4 h2.swap_right h3.swap_right).2,
      sixJ_cycle_columns A i j k, sixJ_cycle_columns A j k i]
  · exact (sixJ_sub_both hr hA h1 h2 h3 h4).2
  · rw [sixJ_swap_rows,
      (sixJ_sub_both hr hA h4.rotate h3.rotate.swap_right h2.rotate.swap_right
        h1.rotate.rotate).1,
      sixJ_swap_rows A i j k]

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- The Turaev–Viro state sum of odd level `r` is the number of admissible colourings of level
three, over `2` to the number of vertices, times the `SO(3)` state sum. -/
theorem turaevViro_eq_card_mul_turaevViroSO3 [CharZero K] {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {A : Kˣ} (hA : IsPrimitiveRoot A (2 * r)) (T : GluedTetrahedra M) :
    T.turaevViro r A =
      (T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex * T.turaevViroSO3 r A := by
  classical
  have hq := qIntNeZero_of_isPrimitiveRoot_two_mul hr hA
  have mem : ∀ {s : ℕ} {c : T.Edge → ℕ}, c ∈ T.admissibleColourings s →
      (∀ e, c e + 2 ≤ s) ∧ ∀ (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d)
        (hbd : b ≠ d),
        Admissible s (T.colour c t a b hab) (T.colour c t a d had) (T.colour c t b d hbd) := by
    intro s c hc
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hc
    refine ⟨fun e => by have := hc.1 e; omega, fun t a b d hab had hbd => ?_⟩
    obtain ⟨x, hx⟩ := T.exists_sideMultiset_eq c t a b d hab had hbd
    exact (admissible_congr (hx.trans (T.sideColours_multiset c (t, x)).symm)).2 (hc.2 (t, x))
  have mk : ∀ {s : ℕ} {c : T.Edge → ℕ}, (∀ e, c e + 2 ≤ s) →
      (∀ x, Admissible s (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2) →
      c ∈ T.admissibleColourings s := by
    intro s c h1 h2
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun e => by have := h1 e; omega, h2⟩
  have side : ∀ {s : ℕ} {c : T.Edge → ℕ}, c ∈ T.admissibleColourings s → ∀ x,
      Admissible s (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2 :=
    fun hc => by
      simp only [admissibleColourings, Finset.mem_filter] at hc
      exact hc.2
  -- `κ ε c` complements `c` along `ε`
  let κ : (T.Edge → ℕ) → (T.Edge → ℕ) → T.Edge → ℕ :=
    fun ε c e => if ε e = 0 then c e else r - 2 - c e
  have hκ : ∀ {ε c}, ε ∈ T.admissibleColourings 3 → c ∈ T.admissibleColourings r →
      κ ε c ∈ T.admissibleColourings r := fun {ε c} hε hc =>
    mk (fun e => by have := (mem hc).1 e; simp only [κ]; split_ifs <;> omega)
      fun x => (side hc x).complement (side hε x)
  let W : (T.Edge → ℕ) → K := fun c =>
    (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
      (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t
  have hinv : ∀ ε ∈ T.admissibleColourings 3, ∀ c ∈ T.admissibleColourings r,
      W (κ ε c) = W c := by
    intro ε hε c hc
    simp only [W]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun e _ => ?_
        simp only [κ]
        split_ifs
        · rfl
        · exact_mod_cast edgeWeight_sub hr hr3 hA ((mem hc).1 e)
      · exact Finset.prod_congr rfl fun f _ => faceSymbol_complement hr hA
          (side hc (T.side (f, false))) (side hε (T.side (f, false)))
    · refine Finset.prod_congr rfl fun t _ => ?_
      have h := (mem hc).2 t
      have g := (mem hε).2 t
      exact sixJ_complement hr hA (h 0 1 2 (by decide) (by decide) (by decide))
        (h 0 1 3 (by decide) (by decide) (by decide)).swap_right
        (h 0 2 3 (by decide) (by decide) (by decide)).swap_right
        (h 1 2 3 (by decide) (by decide) (by decide)).swap_right
        (g 0 1 2 (by decide) (by decide) (by decide))
        (g 0 1 3 (by decide) (by decide) (by decide)).swap_right
        (g 0 2 3 (by decide) (by decide) (by decide)).swap_right
        (g 1 2 3 (by decide) (by decide) (by decide)).swap_right
  -- every colouring is the complement of one even colouring along its parities
  have hsum : ∑ c ∈ T.admissibleColourings r, W c =
      (T.admissibleColourings 3).card *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e), W c := by
    have hpar : ∀ c ∈ T.admissibleColourings r,
        (fun e => c e % 2) ∈ T.admissibleColourings 3 := fun c hc => mk (fun e => by omega)
      fun x => by
        obtain ⟨-, -, -, -, -, -, he, -⟩ := side hc x
        rw [Nat.even_iff] at he
        simp only [sideColours, colour] at he ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.even_iff.2 ?_, ?_⟩ <;> omega
    obtain ⟨s, hs⟩ := hr
    calc ∑ c ∈ T.admissibleColourings r, W c
        = ∑ p ∈ T.admissibleColourings 3 ×ˢ
            (T.admissibleColourings r).filter fun c => ∀ e, Even (c e), W p.2 := by
          symm
          refine Finset.sum_nbij' (fun p => κ p.1 p.2)
            (fun c => (fun e => c e % 2, κ (fun e => c e % 2) c)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
            exact hκ hε (Finset.mem_filter.mp hc).1
          · intro c hc
            refine Finset.mem_product.mpr ⟨hpar c hc, Finset.mem_filter.mpr
              ⟨hκ (hpar c hc) hc, fun e => Nat.even_iff.2 ?_⟩⟩
            have := (mem hc).1 e
            simp only [κ]
            split_ifs <;> omega
          · rintro ⟨ε, c⟩ hp
            obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
            obtain ⟨hc, hev⟩ := Finset.mem_filter.mp hc
            dsimp only at hε hc hev
            have key : ∀ e, κ ε c e % 2 = ε e := fun e => by
              have := (mem hε).1 e
              have := (mem hc).1 e
              have := Nat.even_iff.1 (hev e)
              simp only [κ]
              split_ifs <;> omega
            refine Prod.ext (funext key) (funext fun e => ?_)
            have := (mem hc).1 e
            show (if κ ε c e % 2 = 0 then κ ε c e else r - 2 - κ ε c e) = c e
            rw [key e]
            simp only [κ]
            split_ifs <;> omega
          · intro c hc
            funext e
            have := (mem hc).1 e
            simp only [κ]
            split_ifs <;> omega
          · intro p hp
            obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
            exact (hinv _ hε _ (Finset.mem_filter.mp hc).1).symm
      _ = _ := by rw [Finset.sum_product]; simp only [Finset.sum_const, nsmul_eq_mul]
  have hw : ∀ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c = W c := fun c hc =>
    T.kauffmanLinsWeight_eq hq (side hc)
  rw [turaevViro, turaevViroSO3, Finset.sum_congr rfl hw, hsum,
    Finset.sum_congr rfl fun c hc => hw c (Finset.mem_filter.mp hc).1,
    show (-2 * (r : K)) = -(r : K) * 2 by ring, ← div_div, div_pow]
  ring

end GluedTetrahedra

end TuraevViro
