/-
A non-empty reduced alcove diagram has a step whose double braiding is not the identity.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Lemmas.Young.AlcoveResidues
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Only the empty diagram has trivial double braidings with the box

For the label `μ` with `m` cells and a step `μ → ν` whose new cell has content `c`, the double
braiding of `μ` with the box on `ν` is the scalar `x ^ (2 m) s ^ (2 c)`, `s = x ^ (-n)`, for a
primitive `2 n l`-th root of unity `x`. It is `1` exactly when `n l` divides `m - n c`.

* `KazhdanWenzl.Alc.eq_zero_of_forall_dvd`: if `μ` has fewer than `n` rows and `n l` divides
  `m - n c` for every step from `μ` inside the alcove, then `m = 0`.
* `KazhdanWenzl.Alc.eq_zero_of_forall_scalar_eq_one`: if all these scalars are `1`, then
  `m = 0`.
-/

open YoungDiagram

namespace KazhdanWenzl.Alc

variable {n l : ℕ}

/-- A cell in the first `n` rows that can be added to a label with empty `n`-th row, and that is
not in the first row or finds this row shorter than the level, gives a step inside the alcove,
with the content of the cell. -/
theorem exists_edge_of_isAddable (hn : 2 ≤ n) {m : ℕ} (μ : Alc n l m)
    (h0 : μ.1.1.rowLen (n - 1) = 0) {x : ℕ × ℕ} (hx : μ.1.1.IsAddable x) (hxn : x.1 < n)
    (hfirst : x.1 = 0 → μ.1.1.rowLen 0 < l - n) :
    ∃ ν : Alc n l (m + 1), edge n l m μ ν ∧
      VerlindeSL.addedContent n μ ν = (x.2 : ℤ) - x.1 := by
  obtain ⟨ν, hcov, hν⟩ := hx.exists_covBy
  have hal : IsAlcove n (l - n) ν :=
    (isAlcove_iff_of_cells_eq_insert hn μ.isAlcove hx hν).2
      ⟨hxn, fun h => by have := hfirst h; omega⟩
  have hc : ν.card = m + 1 := by rw [(covBy_iff.1 hcov).2, μ.1.2.1]
  refine ⟨ofIsAlcove hal hc, hcov.le, ?_⟩
  rw [VerlindeSL.addedContent, ofIsAlcove_val, hν,
    Finset.sum_insert (fun h => hx.1 ((mem_cells _).1 h))]
  ring

/-- If a label has fewer than `n` rows and `n l` divides `m - n c` for the content `c` of every
step from it inside the alcove, it is the empty label: two steps would have contents congruent
modulo `l`, and a single step occurs for the rectangles of full width, for which `n` would
divide the number of rows. -/
theorem eq_zero_of_forall_dvd (hn : 2 ≤ n) (hnl : n < l) {m : ℕ} (μ : Alc n l m)
    (h0 : μ.1.1.rowLen (n - 1) = 0)
    (h : ∀ ν : Alc n l (m + 1), edge n l m μ ν →
      ((n : ℤ) * l) ∣ (m : ℤ) - n * VerlindeSL.addedContent n μ ν) : m = 0 := by
  by_contra hm
  set ρ := μ.1.1 with hρ
  set r := ρ.colLen 0 with hr
  have hrn : r < n := by
    by_contra hlt
    have h1 : (n - 1, 0) ∈ ρ := mem_iff_lt_colLen.2 (by omega)
    rw [mem_iff_lt_rowLen] at h1
    omega
  have hr0 : 0 < r := by
    by_contra hlt
    have h1 := sum_rowLen (μ := ρ) (n := 0) (by omega)
    rw [Finset.sum_range_zero, μ.1.2.1] at h1
    omega
  have hrlast : ρ.rowLen r = 0 := by
    by_contra hne
    have h1 : (r, 0) ∈ ρ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    rw [mem_iff_lt_colLen] at h1
    omega
  have hxr : ρ.IsAddable (r, 0) := by
    refine ⟨fun h1 => lt_irrefl r (mem_iff_lt_colLen.1 h1), Or.inr ?_, Or.inl rfl⟩
    exact mem_iff_lt_colLen.2 (by simp only; omega)
  have hdvd : ∀ {x : ℕ × ℕ}, ρ.IsAddable x → x.1 < n → (x.1 = 0 → ρ.rowLen 0 < l - n) →
      ((n : ℤ) * l) ∣ (m : ℤ) - n * ((x.2 : ℤ) - x.1) := by
    intro x hx hxn hf
    obtain ⟨ν, he, hc⟩ := exists_edge_of_isAddable hn μ h0 hx hxn hf
    rw [← hc]
    exact h ν he
  have hr' := hdvd hxr hrn (fun h1 => absurd h1 (by omega))
  have key : ∀ {x : ℕ × ℕ}, ρ.IsAddable x → x.1 < r →
      (x.1 = 0 → ρ.rowLen 0 < l - n) → False := by
    intro x hx hxr' hf
    have h1 := dvd_sub (hdvd hx (by omega) hf) hr'
    have h2 : (m : ℤ) - n * ((x.2 : ℤ) - x.1) - ((m : ℤ) - n * (((r, 0) : ℕ × ℕ).2 - (r : ℤ))) =
        n * (-((x.2 : ℤ) + r - x.1)) := by
      push_cast
      ring
    rw [h2] at h1
    have h3 := dvd_neg.1 ((mul_dvd_mul_iff_left (by omega : (n : ℤ) ≠ 0)).1 h1)
    have h4 := hx.snd_eq
    have h5 := ρ.rowLen_anti 0 x.1 (Nat.zero_le _)
    have h6 : ρ.rowLen 0 ≤ l - n := by
      have h8 : ρ.rowLen 0 ≤ ρ.rowLen (n - 1) + (l - n) := μ.2
      have h9 : ρ.rowLen (n - 1) = 0 := h0
      omega
    have h7 := Int.le_of_dvd (by omega) h3
    omega
  rcases lt_or_ge (ρ.rowLen 0) (l - n) with hlt | hge
  · refine key (x := (0, ρ.rowLen 0)) ⟨fun h1 => lt_irrefl _ (mem_iff_lt_rowLen.1 h1),
      Or.inl rfl, ?_⟩ hr0 fun _ => hlt
    rcases Nat.eq_zero_or_pos (ρ.rowLen 0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))
  · have hK : ρ.rowLen 0 = l - n := by
      have h8 : ρ.rowLen 0 ≤ ρ.rowLen (n - 1) + (l - n) := μ.2
      have h9 : ρ.rowLen (n - 1) = 0 := h0
      omega
    by_cases hrect : ∀ i, i < r → ρ.rowLen i = l - n
    · have hsum : m = r * (l - n) := by
        rw [← μ.1.2.1, ← sum_rowLen (le_refl (ρ.colLen 0)),
          Finset.sum_congr rfl fun i hi => hrect i (Finset.mem_range.1 hi), Finset.sum_const,
          Finset.card_range, smul_eq_mul]
      rw [hsum] at hr'
      have h2 : (((r * (l - n) : ℕ) : ℤ) - n * (((r, 0) : ℕ × ℕ).2 - (r : ℤ))) = r * l := by
        push_cast [Nat.cast_sub hnl.le]
        ring
      rw [h2] at hr'
      have h3 := (mul_dvd_mul_iff_right (by omega : (l : ℤ) ≠ 0)).1 hr'
      have h4 := Int.le_of_dvd (by omega) h3
      omega
    · push Not at hrect
      obtain ⟨i, hir, hi⟩ := hrect
      classical
      have hex : ∃ j, ρ.rowLen j < l - n :=
        ⟨i, lt_of_le_of_ne ((ρ.rowLen_anti 0 i (Nat.zero_le _)).trans hK.le) hi⟩
      set j := Nat.find hex
      have hj : ρ.rowLen j < l - n := Nat.find_spec hex
      have hjr : j < r := lt_of_le_of_lt (Nat.find_min' hex
        (lt_of_le_of_ne ((ρ.rowLen_anti 0 i (Nat.zero_le _)).trans hK.le) hi)) hir
      have hj0 : j ≠ 0 := fun h1 => by rw [h1] at hj; omega
      refine key (x := (j, ρ.rowLen j)) ⟨fun h1 => lt_irrefl _ (mem_iff_lt_rowLen.1 h1),
        Or.inr ?_, ?_⟩ hjr fun h1 => absurd h1 hj0
      · have h1 : ¬ ρ.rowLen (j - 1) < l - n := Nat.find_min hex (by omega)
        exact mem_iff_lt_rowLen.2 (by simp only; omega)
      · rcases Nat.eq_zero_or_pos (ρ.rowLen j) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))

/-- Let `x` be a primitive `2 n l`-th root of unity and `s = x ^ (-n)`. If a label has fewer
than `n` rows and `x ^ (2 m) s ^ (2 c) = 1` for the content `c` of every step from it inside
the alcove, it is the empty label. -/
theorem eq_zero_of_forall_scalar_eq_one {F : Type*} [Field F] {x s : F}
    (hx : IsPrimitiveRoot x (2 * n * l)) (hs : s = (x ^ n)⁻¹) (hn : 2 ≤ n) (hnl : n < l)
    {m : ℕ} (μ : Alc n l m) (h0 : μ.1.1.rowLen (n - 1) = 0)
    (h : ∀ ν : Alc n l (m + 1), edge n l m μ ν →
      x ^ (2 * m) * s ^ (2 * VerlindeSL.addedContent n μ ν) = 1) : m = 0 := by
  refine eq_zero_of_forall_dvd hn hnl μ h0 fun ν hν => ?_
  have hx0 : x ≠ 0 := hx.ne_zero
    (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega))
  have h1 := h ν hν
  rw [hs, ← zpow_natCast x n, ← zpow_neg, ← zpow_mul, ← zpow_natCast x (2 * m),
    ← zpow_add₀ hx0, hx.zpow_eq_one_iff_dvd] at h1
  have h2 : ((2 * m : ℕ) : ℤ) + -(n : ℤ) * (2 * VerlindeSL.addedContent n μ ν) =
      2 * ((m : ℤ) - n * VerlindeSL.addedContent n μ ν) := by
    push_cast
    ring
  rw [h2] at h1
  push_cast at h1
  rw [mul_assoc] at h1
  exact (mul_dvd_mul_iff_left two_ne_zero).1 h1

end KazhdanWenzl.Alc
