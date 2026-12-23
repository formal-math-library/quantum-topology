import Canon.Other.Proofs.Lemmas.Braid.Traced.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-!
# Relations between generators, paths and bands

A generator slides along a path to the next index, so paths slide along one another, and a band
satisfies the braid relation with the generator after it.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n a b c d i j l : ℕ}

theorem gen_of_lt (h : i + 1 < n) : gen n i = σ ⟨i, by omega⟩ := dif_pos h

theorem gen_eq_one (h : n ≤ i + 1) : gen n i = 1 := dif_neg (by omega)

/-- A braid is a product of generators in range and their inverses. -/
theorem induction_gen {C : BraidGroup n → Prop} (β : BraidGroup n) (one : C 1)
    (gen_mul : ∀ i β, i + 1 < n → C β → C (gen n i * β))
    (inv_gen_mul : ∀ i β, i + 1 < n → C β → C ((gen n i)⁻¹ * β)) : C β :=
  induction_on β one
    (fun i β h => (gen_of_lt (show (i : ℕ) + 1 < n by omega)).symm ▸ gen_mul i β (by omega) h)
    (fun i β h => (gen_of_lt (show (i : ℕ) + 1 < n by omega)).symm ▸ inv_gen_mul i β (by omega) h)

theorem commute_gen (h : i + 2 ≤ j ∨ j + 2 ≤ i) : Commute (gen n i) (gen n j) := by
  unfold gen
  split_ifs with hi hj
  exacts [commute_σ h, Commute.one_right _, Commute.one_left _, Commute.one_left _]

theorem gen_braid (h : i + 2 < n) :
    gen n i * gen n (i + 1) * gen n i = gen n (i + 1) * gen n i * gen n (i + 1) := by
  rw [gen_of_lt (by omega : i + 1 < n), gen_of_lt (by omega : i + 1 + 1 < n)]
  exact σ_braid rfl

@[simp]
theorem widen_gen (h : i + 1 < n) : widen (gen n i) = gen (n + 1) i := by
  rw [widen, gen_of_lt h, gen_of_lt (by omega : i + 1 < n + 1), inclusion_σ]

theorem shift_gen {m k : ℕ} (hm : k + m ≤ n) (h : i + 1 < m) :
    shift k hm (gen m i) = gen n (k + i) := by
  rw [gen_of_lt h, gen_of_lt (by omega : k + i + 1 < n), shift_σ]

@[simp]
theorem widen_letter (h : i + 1 < n) (o : Bool) : widen (letter n i o) = letter (n + 1) i o := by
  cases o <;> simp [letter, h]

theorem commute_gen_letter (h : i + 2 ≤ j ∨ j + 2 ≤ i) (o : Bool) :
    Commute (gen n i) (letter n j o) := by
  cases o
  exacts [Commute.inv_right (commute_gen h), commute_gen h]

theorem commute_gen_widen_widen (h : n ≤ i) (β : BraidGroup n) :
    Commute (gen (n + 1 + 1) i) (widen (widen β)) := by
  induction β using induction_gen with
  | one => simp
  | gen_mul j β hj ih =>
    simpa [hj, show j + 1 < n + 1 by omega] using
      (commute_gen (n := n + 1 + 1) (i := i) (j := j) (Or.inr (by omega))).mul_right ih
  | inv_gen_mul j β hj ih =>
    simpa [hj, show j + 1 < n + 1 by omega] using
      (Commute.inv_right (commute_gen (n := n + 1 + 1) (i := i) (j := j)
        (Or.inr (by omega)))).mul_right ih

@[simp] theorem path_self : path n a a = 1 := path_of_le le_rfl

theorem path_mul_path_of_le (hab : a ≤ b) (hbc : b ≤ c) :
    path n b c * path n a b = path n a c := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hbc ih => rw [path_succ hbc, path_succ (hab.trans hbc), mul_assoc, ih]

theorem path_succ_left (h : a < b) : path n a b = path n (a + 1) b * gen n a := by
  rw [← path_mul_path_of_le (by omega : a ≤ a + 1) (show a + 1 ≤ b from h), path_succ le_rfl,
    path_self, mul_one]

theorem commute_gen_path (h : l + 2 ≤ a ∨ b + 1 ≤ l) : Commute (gen n l) (path n a b) := by
  induction b with
  | zero => exact Commute.one_right _
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hb | hb
    · rw [path_of_le (by omega)]; exact Commute.one_right _
    · rw [path_succ hb]; exact (commute_gen (by omega)).mul_right (ih (by omega))

theorem path_mul_gen (ha : a ≤ l) (hl : l + 1 < b) (hb : b < n) :
    path n a b * gen n (l + 1) = gen n l * path n a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [path_succ (by omega : a ≤ b)]
    rcases Nat.lt_or_ge (l + 1) b with h | h
    · rw [mul_assoc, ih h (by omega), ← mul_assoc, (commute_gen (Or.inr (by omega))).eq, mul_assoc]
    · obtain rfl : b = l + 1 := by omega
      rw [path_succ ha]
      have hc := (commute_gen_path (n := n) (l := l + 1) (a := a) (b := l) (Or.inr le_rfl)).eq
      calc gen n (l + 1) * (gen n l * path n a l) * gen n (l + 1)
          = gen n (l + 1) * gen n l * gen n (l + 1) * path n a l := by
            rw [mul_assoc _ _ (gen n (l + 1)), mul_assoc _ _ (gen n (l + 1)), ← hc]; group
        _ = _ := by rw [← gen_braid (by omega)]; group

theorem path_mul_path (hac : a ≤ c) (hd : d + 1 ≤ b) (hb : b < n) :
    path n a b * path n (c + 1) (d + 1) = path n c d * path n a b := by
  induction d with
  | zero => simp [path_of_le (show 1 ≤ c + 1 by omega), path_of_le (Nat.zero_le c)]
  | succ d ih =>
    rcases Nat.lt_or_ge d c with h | h
    · rw [path_of_le (show d + 1 + 1 ≤ c + 1 by omega), path_of_le (show d + 1 ≤ c by omega)]
      simp
    · rw [path_succ (by omega : c + 1 ≤ d + 1), path_succ h, ← mul_assoc,
        path_mul_gen (by omega) (by omega) hb, mul_assoc, ih (by omega), mul_assoc]

@[simp]
theorem widen_path (h : b < n ∨ b ≤ a) : widen (path n a b) = path (n + 1) a b := by
  induction b with
  | zero => simp [path]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hb | hb
    · simp [path_of_le (show b + 1 ≤ a by omega)]
    · simp [path_succ hb, ih (by omega), show b + 1 < n by omega]

theorem shift_eq_conj {h : 1 + n ≤ n + 1} (β : BraidGroup n) :
    shift 1 h β = (path (n + 1) 0 n)⁻¹ * widen β * path (n + 1) 0 n := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih =>
    have := path_mul_gen (n := n + 1) (a := 0) (b := n) (l := i) (Nat.zero_le _) hi (by omega)
    rw [map_mul, map_mul, shift_gen _ hi, widen_gen hi, ih, add_comm 1 i]
    rw [← mul_inv_eq_of_eq_mul this]
    group
  | inv_gen_mul i β hi ih =>
    have := path_mul_gen (n := n + 1) (a := 0) (b := n) (l := i) (Nat.zero_le _) hi (by omega)
    rw [map_mul, map_mul, map_inv, map_inv, shift_gen _ hi, widen_gen hi, ih, add_comm 1 i]
    rw [← mul_inv_eq_of_eq_mul this]
    group

theorem band_eq (h : a < b) : band n a b = path n a b * (path n (a + 1) b)⁻¹ := by
  rw [band, path_succ_left h]

theorem band_eq_conj (h : a ≤ b) (hb : b + 1 < n) :
    band n a (b + 1) = (path n a b)⁻¹ * gen n b * path n a b := by
  have := path_mul_path (n := n) (a := a) (b := b + 1) (c := a) (d := b) le_rfl le_rfl hb
  rw [band_eq (by omega), mul_inv_eq_iff_eq_mul, eq_comm, mul_assoc, mul_assoc,
      inv_mul_eq_iff_eq_mul,
    ← this, path_succ h, mul_assoc]

theorem band_succ (h : a < b) : band n a (b + 1) = gen n b * band n a b * (gen n b)⁻¹ := by
  rw [band_eq (by omega), band_eq h, path_succ (by omega : a ≤ b),
    path_succ (show a + 1 ≤ b by omega), mul_inv_rev]
  simp only [mul_assoc]

@[simp]
theorem widen_band (hab : a < b) (hb : b < n) : widen (band n a b) = band (n + 1) a b := by
  rw [band, band, map_mul, map_mul, map_inv, widen_path (Or.inl hb), widen_gen (by omega)]

theorem band_gen_band (h : a < b) (hb : b + 1 < n) :
    band n a b * gen n b * band n a b = gen n b * band n a b * gen n b := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [band_eq_conj (by omega) (by omega)]
  have hc : Commute (gen n (b + 1)) (path n a b) := commute_gen_path (Or.inr le_rfl)
  set P := path n a b
  calc P⁻¹ * gen n b * P * gen n (b + 1) * (P⁻¹ * gen n b * P)
      = P⁻¹ * (gen n b * gen n (b + 1) * gen n b) * P := by
        rw [mul_assoc _ P, ← hc.eq]; group
    _ = P⁻¹ * gen n (b + 1) * gen n b * gen n (b + 1) * P := by rw [gen_braid hb]; group
    _ = _ := by
        rw [(Commute.inv_right hc).symm.eq, mul_assoc _ _ P, hc.eq]
        group

theorem gen_mul_band (h : a + 1 < b) (hn : a + 2 < n) :
    gen n a * band n a b = band n (a + 1) b * gen n a := by
  have hc : Commute (gen n a) (path n (a + 2) b) := commute_gen_path (Or.inl le_rfl)
  rw [band, band, path_succ_left h, mul_inv_rev]
  set Q := path n (a + 2) b
  calc gen n a * (Q * gen n (a + 1) * gen n a * ((gen n (a + 1))⁻¹ * Q⁻¹))
      = Q * (gen n a * gen n (a + 1) * gen n a) * (gen n (a + 1))⁻¹ * Q⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc.eq]; group
    _ = Q * gen n (a + 1) * gen n a * Q⁻¹ := by rw [gen_braid (by omega)]; group
    _ = _ := by rw [mul_assoc _ (gen n a) Q⁻¹, (Commute.inv_right hc).eq]; group

theorem band_mul_band (h : a + 1 < b) (hb : b < n) :
    band n a b * band n (a + 1) b = band n (a + 1) b * gen n a := by
  have h₁ := gen_mul_band h (n := n) (by omega)
  have hc : Commute (gen n a) (path n (a + 2) b) := commute_gen_path (Or.inl le_rfl)
  have hbr : band n (a + 1) b * gen n a * band n (a + 1) b =
      gen n a * band n (a + 1) b * gen n a := by
    rw [band]
    set Q := path n (a + 2) b
    calc Q * gen n (a + 1) * Q⁻¹ * gen n a * (Q * gen n (a + 1) * Q⁻¹)
        = Q * (gen n (a + 1) * gen n a * gen n (a + 1)) * Q⁻¹ := by
          rw [mul_assoc _ Q⁻¹, ← (Commute.inv_right hc).eq]; group
      _ = Q * gen n a * gen n (a + 1) * gen n a * Q⁻¹ := by rw [← gen_braid (by omega)]; group
      _ = _ := by rw [← hc.eq, mul_assoc _ (gen n a) Q⁻¹, (Commute.inv_right hc).eq]; group
  refine mul_left_cancel (a := gen n a) ?_
  rw [← mul_assoc, h₁, hbr, mul_assoc]

end Canon.TracedBraid
