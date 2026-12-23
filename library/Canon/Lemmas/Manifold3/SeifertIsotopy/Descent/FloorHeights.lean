/-
Heights of a straight line with given integral parts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine

/-!
# Heights with given integral parts

Let integers, one for each side `re = m / 2`, rise by `Q` over `2 P` sides, by one level across the
strips of one part and by one of two neighbouring levels across those of the other. If `Q` is
`± 1` modulo `P`, the exceptional one of the two levels occurs once in a period, so the integers
are the integral parts of heights that rise by `Q / P` over two sides: those of a band line.

## Main results

* `Manifold3.SeifertIsotopy.exists_heights_of_floors`
-/

open Set

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Integers with steps `0`, `1` that rise by `1` or `P - 1` over `P` steps stay at less than one
from the line of that slope. -/
private theorem abs_rise_lt {f : ℤ → ℤ} {P M : ℤ} (hP : 0 < P) (hM : M = 1 ∨ M = P - 1)
    (hstep : ∀ l, f (l + 1) = f l ∨ f (l + 1) = f l + 1) (hper : ∀ l, f (l + P) = f l + M)
    (l : ℤ) {j : ℤ} (hj : 0 ≤ j) (hjP : j < P) : |P * (f (l + j) - f l) - j * M| < P := by
  have hrise : ∀ (k : ℕ) (x : ℤ), 0 ≤ f (x + k) - f x ∧ f (x + k) - f x ≤ k := fun k x => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (x + k)
      push_cast
      rw [← add_assoc]
      omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, P - k = k' := ⟨(P - k).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨h0, h1⟩ := hrise k l
  obtain ⟨h2, h3⟩ := hrise k' (l + k)
  rw [show l + (k : ℤ) + k' = l + P by omega, hper] at h2 h3
  rw [abs_lt]
  rcases hM with rfl | rfl
  · obtain hδ | hδ : f (l + k) - f l = 0 ∨ f (l + k) - f l = 1 := by omega
    all_goals rw [hδ]; constructor <;> omega
  · obtain hδ | hδ : f (l + k) - f l = k ∨ f (l + k) - f l = k - 1 := by omega
    all_goals rw [hδ]; constructor <;> linarith

/-- **Heights with given integral parts.** One level in the part `j` and two neighbouring ones in
the part `i` leave room for heights of constant slope, as the slope is a unit. -/
theorem exists_heights_of_floors {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    {P Q N : ℤ} (hP : 3 ≤ P) (hQ : Q = N * P + 1 ∨ Q = N * P - 1) {n : ℤ → ℤ}
    (hn : ∀ m, n (m + 2 * P) = n m + Q) {e D : ℤ}
    (hone : ∀ m, stripPart m = j → n (m + 1) = n m + e)
    (htwo : ∀ m, stripPart m = i → n (m + 1) = n m + D ∨ n (m + 1) = n m + (D + 1)) :
    ∃ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + Q / P) ∧ (∀ m, ∀ z : ℤ, h m ≠ z) ∧
      ∀ m, n m = ⌊h m⌋ := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast (by omega : (0 : ℤ) < P)
  have hsucc : ∀ m, stripPart (m + 1) = j ↔ stripPart m = i := fun m => by
    simp only [stripPart, Int.even_add_one]
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢
  have hcase : ∀ m, stripPart m = i ∨ stripPart m = j := fun m => by
    simp only [stripPart]
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢
  set m₀ := BandCoord.parity i with hm₀
  have hpart : ∀ m, stripPart m = i ↔ ∃ l, m = 2 * l + m₀ := BandCoord.stripPart_eq_iff hi
  -- the integers on the left sides of the part `i`, less their common level
  set K := D + e with hK
  set f : ℤ → ℤ := fun l => n (2 * l + m₀) - K * l with hf
  have hstep : ∀ l, f (l + 1) = f l ∨ f (l + 1) = f l + 1 := fun l => by
    have h1 := htwo (2 * l + m₀) ((hpart _).2 ⟨l, rfl⟩)
    have h2 := hone (2 * l + m₀ + 1) ((hsucc _).2 ((hpart _).2 ⟨l, rfl⟩))
    simp only [f]
    rw [show 2 * (l + 1) + m₀ = 2 * l + m₀ + 1 + 1 by ring, h2, mul_add, mul_one]
    omega
  set M := Q - K * P with hMdef
  have hper : ∀ l, f (l + P) = f l + M := fun l => by
    simp only [f, M]
    rw [show 2 * (l + P) + m₀ = 2 * l + m₀ + 2 * P by ring, hn]
    ring
  have hM : M = 1 ∨ M = P - 1 := by
    have hrise : ∀ k : ℕ, 0 ≤ f k - f 0 ∧ f k - f 0 ≤ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hstep k
        push_cast
        omega
    obtain ⟨p, hp⟩ : ∃ p : ℕ, P = p := ⟨P.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨h0, h1⟩ := hrise p
    rw [← hp, show f P = f 0 + M by simpa using hper 0] at h0 h1
    have hmul : ∀ x : ℤ, x * P = 0 ∨ P ≤ x * P ∨ x * P ≤ -P := fun x => by
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact .inr (.inr (by nlinarith))
      · simp
      · exact .inr (.inl (by nlinarith))
    have h2 := hmul (N - K)
    have h3 := hmul (N - K - 1)
    have h4 : (N - K - 1) * P = (N - K) * P - P := by ring
    have h5 : M = (N - K) * P + 1 ∨ M = (N - K) * P - 1 := by
      rcases hQ with h | h <;> [left; right] <;> rw [hMdef, h] <;> ring
    omega
  -- room above all of them for one height
  set Pn := P.toNat
  have hPn : (Pn : ℤ) = P := Int.toNat_of_nonneg (by omega)
  set g : ℕ → ℝ := fun l => f l - (l : ℝ) * M / P
  have hne : (Finset.range Pn).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  obtain ⟨l₀, hm0, hl₀⟩ := Finset.exists_max_image _ g hne
  obtain ⟨l₁, hm1, hl₁⟩ := Finset.exists_min_image _ g hne
  rw [Finset.mem_range] at hm0 hm1
  have hlt : g l₀ < g l₁ + 1 := by
    have key : P * (f l₀ - f l₁) - ((l₀ : ℤ) - l₁) * M < P := by
      rcases le_total l₁ l₀ with h | h
      · have := abs_lt.1 (abs_rise_lt (by omega) hM hstep hper l₁ (j := (l₀ : ℤ) - l₁) (by omega)
          (by omega))
        simpa using this.2
      · have := abs_lt.1 (abs_rise_lt (by omega) hM hstep hper l₀ (j := (l₁ : ℤ) - l₀) (by omega)
          (by omega))
        simp only [add_sub_cancel] at this
        linarith [this.1]
    have : (P : ℝ) * (f l₀ - f l₁) - ((l₀ : ℝ) - l₁) * M < P := by exact_mod_cast key
    simp only [g]
    field_simp
    linarith
  set y := (g l₀ + (g l₁ + 1)) / 2 with hy
  have hin : ∀ l : ℤ, y + l * (Q : ℝ) / P ∈ Ioo (n (2 * l + m₀) : ℝ) (n (2 * l + m₀) + 1) := by
    intro l
    obtain ⟨q, r, hr, rfl⟩ : ∃ q : ℤ, ∃ r : ℕ, r < Pn ∧ l = r + q * P :=
      ⟨l / P, (l % P).toNat, by
        have := Int.emod_lt_of_pos l (show 0 < P by omega)
        have := Int.emod_nonneg l (show P ≠ 0 by omega)
        omega, by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg l (by omega))]
        linarith [Int.emod_add_mul_ediv l P, mul_comm (l / P) P]⟩
    have e1 : ∀ q : ℤ, ∀ x, f (x + q * P) = f x + q * M := fun q x => by
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]; ring
      | pred q ih =>
        have := hper (x + (-(q : ℤ) - 1) * P)
        rw [show x + (-(q : ℤ) - 1) * P + P = x + -(q : ℤ) * P by ring, ih] at this
        linarith
    have e2 : (n (2 * ((r : ℤ) + q * P) + m₀) : ℝ) =
        g r + ((r : ℝ) + q * P) * Q / P := by
      have := e1 q r
      simp only [f] at this
      have h' : (n (2 * ((r : ℤ) + q * P) + m₀) : ℝ) - K * ((r : ℝ) + q * P) = f r + q * M := by
        simp only [f]
        exact_mod_cast this
      simp only [g, M] at h' ⊢
      push_cast at h' ⊢
      field_simp
      linear_combination (P : ℝ) * h'
    have h1 := hl₀ r (Finset.mem_range.2 hr)
    have h2 := hl₁ r (Finset.mem_range.2 hr)
    rw [e2]
    push_cast
    constructor <;> linarith
  -- the other sides a level back from the next
  have key : ∀ m, (if stripPart m = i then y + ((m : ℝ) - m₀) / 2 * Q / P
      else y + ((m : ℝ) + 1 - m₀) / 2 * Q / P - e) ∈ Ioo (n m : ℝ) (n m + 1) := fun m => by
    split_ifs with h
    · obtain ⟨l, rfl⟩ := (hpart m).1 h
      have := hin l
      push_cast
      convert this using 2; ring
    · have hmj := (hcase m).resolve_left h
      have hm1 : stripPart (m + 1) = i := (hcase _).resolve_right fun g => h ((hsucc m).1 g)
      obtain ⟨l, hl⟩ := (hpart _).1 hm1
      have := hin l
      rw [← hl, hone m hmj] at this
      push_cast at this
      rw [show ((m : ℝ) + 1 - m₀) / 2 = l by
        have : (m : ℝ) + 1 = 2 * l + m₀ := by exact_mod_cast hl
        linarith]
      constructor <;> linarith [this.1, this.2]
  refine ⟨fun m => if stripPart m = i then y + ((m : ℝ) - m₀) / 2 * Q / P
    else y + ((m : ℝ) + 1 - m₀) / 2 * Q / P - e, fun m => ?_, fun m z e' => ?_, fun m => ?_⟩
  · simp only [show stripPart (m + 2) = stripPart m by simp [stripPart]]
    split_ifs <;> push_cast <;> ring
  · have := key m
    simp only at e'
    rw [e'] at this
    have h1 : n m < z := by exact_mod_cast this.1
    have h2 : z < n m + 1 := by exact_mod_cast this.2
    omega
  · exact (Int.floor_eq_iff.2 ⟨(key m).1.le, (key m).2⟩).symm

end Manifold3.SeifertIsotopy
