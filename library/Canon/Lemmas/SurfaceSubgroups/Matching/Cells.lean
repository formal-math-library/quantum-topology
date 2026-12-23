import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cells of a grid on the torus

A weighted finite family on the torus `(ℝ/ℤ)²` that is equidistributed on the cells of a grid `N`
times as fine is equidistributed on every translate of the coarse grid, up to an error `8 / N`.

## Main definitions

* `SurfaceSubgroups.Matching.cell`: the cell of a point in the `n × m` grid.

## Main results

* `SurfaceSubgroups.Matching.translated_cell_bounds`: from a fine grid to translated coarse cells.
-/

open Finset

noncomputable section

namespace SurfaceSubgroups.Matching

/-- The cell of a point of the torus in the `n × m` grid. -/
def cell (n m : ℕ) [NeZero n] [NeZero m] (q : ℝ × ℝ) : Fin n × Fin m :=
  (⟨⌊Int.fract q.1 * n⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))).2
      (mul_lt_of_lt_one_left (Nat.cast_pos.2 (NeZero.pos n)) (Int.fract_lt_one _))⟩,
    ⟨⌊Int.fract q.2 * m⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))).2
      (mul_lt_of_lt_one_left (Nat.cast_pos.2 (NeZero.pos m)) (Int.fract_lt_one _))⟩)

/-- The bounds that put a fractional part in a cell. -/
theorem floor_fract_eq_iff {n : ℕ} [NeZero n] (u : ℝ) (i : ℕ) :
    ⌊Int.fract u * n⌋₊ = i ↔ (i : ℝ) / n ≤ Int.fract u ∧ Int.fract u < ((i : ℝ) + 1) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [Nat.floor_eq_iff (mul_nonneg (Int.fract_nonneg _) hn.le), div_le_iff₀ hn, lt_div_iff₀ hn]

/-- The index of a cell is the integral part of the multiple, reduced modulo the size. -/
theorem floor_fract_eq_emod (n : ℕ) [NeZero n] (u : ℝ) :
    (⌊Int.fract u * n⌋₊ : ℤ) = ⌊u * n⌋ % n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h0 : 0 ≤ Int.fract u * n := mul_nonneg (Int.fract_nonneg _) hn.le
  have h1 : ⌊Int.fract u * n⌋ = ⌊u * n⌋ - ⌊u⌋ * n := by
    rw [show Int.fract u * n = u * n - ((⌊u⌋ * n : ℤ) : ℝ) by
      rw [Int.fract]; push_cast; ring, Int.floor_sub_intCast]
  have h2 : 0 ≤ ⌊Int.fract u * n⌋ := Int.floor_nonneg.2 h0
  have h3 : ⌊Int.fract u * n⌋ < n := Int.floor_lt.2
    (by exact_mod_cast mul_lt_of_lt_one_left hn (Int.fract_lt_one _))
  have e : ⌊u * n⌋ % (n : ℤ) = ⌊Int.fract u * n⌋ := by
    rw [show ⌊u * n⌋ = ⌊Int.fract u * n⌋ + ⌊u⌋ * n by omega, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt h2 h3]
  rw [e, Int.natCast_floor_eq_floor h0]

/-- Along one axis a translated coarse cell contains all but one of the `N` fine cells it needs
and lies in at most one more. -/
theorem exists_cell_sandwich (n N : ℕ) [NeZero n] [NeZero N] (p : ℝ) (i : Fin n) :
    ∃ S T : Finset (Fin (n * N)), (N : ℝ) - 1 ≤ S.card ∧ (T.card : ℝ) ≤ N + 1 ∧
      ∀ u : ℝ, ((∃ j ∈ S, ⌊Int.fract u * (n * N : ℕ)⌋₊ = j) → ⌊Int.fract (u + p) * n⌋₊ = i) ∧
        (⌊Int.fract (u + p) * n⌋₊ = i → ∃ j ∈ T, ⌊Int.fract u * (n * N : ℕ)⌋₊ = j) := by
  classical
  have hN : (0 : ℤ) < N := Int.natCast_pos.2 (NeZero.pos N)
  have hM : (0 : ℤ) < (n * N : ℕ) := Int.natCast_pos.2 (NeZero.pos _)
  set P : ℤ := ⌊p * (n * N : ℕ)⌋
  let g : ℤ → Fin (n * N) := fun r => ⟨((i * N + r - P) % (n * N : ℕ)).toNat, by
    have h₁ := Int.emod_lt_of_pos ((i : ℤ) * N + r - P) hM
    have h₂ := Int.emod_nonneg ((i : ℤ) * N + r - P) hM.ne'
    omega⟩
  have hg : ∀ r, ((g r : ℕ) : ℤ) = (i * N + r - P) % (n * N : ℕ) := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  refine ⟨(Finset.Ico (0 : ℤ) (N - 1)).image g, (Finset.Icc (-1 : ℤ) (N - 1)).image g, ?_, ?_,
    fun u => ?_⟩
  · rw [card_image_of_injOn, Int.card_Ico]
    · have : (((N : ℤ) - 1 - 0).toNat : ℤ) = (N : ℤ) - 1 := by
        have := Int.natCast_pos.1 hN
        omega
      exact_mod_cast this.ge
    · intro r hr r' hr' h
      simp only [coe_Ico, Set.mem_Ico] at hr hr'
      have hrr : ((g r : ℕ) : ℤ) = (g r' : ℕ) := by rw [h]
      rw [hg, hg, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hrr
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hrr
      have hle : (N : ℤ) ≤ (n * N : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left N (NeZero.pos n)
      rcases lt_trichotomy k 0 with hk' | rfl | hk'
      · have h₁ : ((n * N : ℕ) : ℤ) * k ≤ ((n * N : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) hM.le
        omega
      · omega
      · have h₁ : ((n * N : ℕ) : ℤ) * 1 ≤ ((n * N : ℕ) : ℤ) * k :=
          mul_le_mul_of_nonneg_left (by omega) hM.le
        omega
  · refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
    rw [Int.card_Icc]
    have : ((((N : ℤ) - 1 + 1 - -1).toNat : ℕ) : ℤ) = (N : ℤ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    exact_mod_cast this.le
  have hfloor : ⌊(u + p) * n⌋ = ⌊(u + p) * (n * N : ℕ)⌋ / (N : ℤ) := by
    rw [← Int.floor_div_natCast]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    congr 1
    push_cast
    field_simp
  obtain ⟨δ, hδ₀, hδ₁, hδ⟩ : ∃ δ : ℤ, 0 ≤ δ ∧ δ ≤ 1 ∧
      ⌊(u + p) * (n * N : ℕ)⌋ = ⌊u * (n * N : ℕ)⌋ + P + δ := by
    refine ⟨⌊(u + p) * (n * N : ℕ)⌋ - ⌊u * (n * N : ℕ)⌋ - P, ?_, ?_, by omega⟩
    · have := Int.le_floor_add (u * (n * N : ℕ)) (p * (n * N : ℕ))
      rw [← add_mul] at this
      omega
    · have := Int.le_floor_add_floor (u * (n * N : ℕ)) (p * (n * N : ℕ))
      rw [← add_mul] at this
      omega
  have hM' : ((n * N : ℕ) : ℤ) = n * N := by push_cast; rfl
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨j, hj, huj⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Ico] at hr
    have h1 := floor_fract_eq_emod (n * N) u
    rw [huj, hg, Int.emod_eq_emod_iff_emod_sub_eq_zero] at h1
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h1
    have h2 := floor_fract_eq_emod n (u + p)
    rw [hfloor, hδ, show ⌊u * (n * N : ℕ)⌋ + P + δ = (r + δ) + (i - n * k) * N by
      rw [hM'] at hk; linear_combination -hk, Int.add_mul_ediv_right _ _ hN.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, Int.sub_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)] at h2
    exact_mod_cast h2
  · have h2 := floor_fract_eq_emod n (u + p)
    rw [h, hfloor, hδ] at h2
    set x := ⌊u * (n * N : ℕ)⌋ + P + δ
    refine ⟨g (x % N - δ), Finset.mem_image.2 ⟨_, ?_, rfl⟩, ?_⟩
    · have h₁ := Int.emod_lt_of_pos x hN
      have h₂ := Int.emod_nonneg x hN.ne'
      rw [Finset.mem_Icc]
      omega
    · have h1 := floor_fract_eq_emod (n * N) u
      apply Int.natCast_inj.1
      rw [hg, h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      refine Int.emod_eq_zero_of_dvd ⟨x / N / n, ?_⟩
      have e₁ := Int.mul_ediv_add_emod x (N : ℤ)
      have e₂ := Int.mul_ediv_add_emod (x / N) (n : ℤ)
      rw [hM']
      simp only [x] at e₁ e₂ h2 ⊢
      linear_combination -e₁ - (N : ℤ) * e₂ - (N : ℤ) * h2

/-- Equidistribution on a grid `N` times as fine gives equidistribution on every translate of
the coarse grid, up to `8 / N`. -/
theorem translated_cell_bounds {X : Type*} [Fintype X] (q : X → ℝ × ℝ) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N] {κ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hfine : ∀ k : Fin (n * N) × Fin (m * N),
      κ / ((n * N : ℕ) * (m * N : ℕ)) * (1 - η) ≤ ∑ x with cell (n * N) (m * N) (q x) = k, w x ∧
      ∑ x with cell (n * N) (m * N) (q x) = k, w x ≤ κ / ((n * N : ℕ) * (m * N : ℕ)) * (1 + η))
    (p : ℝ × ℝ) (k : Fin n × Fin m) :
    κ / (n * m) * (1 - (η + 8 / N)) ≤ ∑ x with cell n m (q x + p) = k, w x ∧
      ∑ x with cell n m (q x + p) = k, w x ≤ κ / (n * m) * (1 + (η + 8 / N)) := by
  classical
  obtain ⟨S₁, T₁, hS₁, hT₁, hst₁⟩ := exists_cell_sandwich n N p.1 k.1
  obtain ⟨S₂, T₂, hS₂, hT₂, hst₂⟩ := exists_cell_sandwich m N p.2 k.2
  set c := κ / ((n * N : ℕ) * (m * N : ℕ))
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.one_le (n := N))
  have hc : c = κ / (n * m) / (N : ℝ) ^ 2 := by simp only [c]; push_cast; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hD : 0 ≤ κ / (n * m) := by positivity
  have hsub : ∀ {A B : Finset X}, A ⊆ B → ∑ x ∈ A, w x ≤ ∑ x ∈ B, w x := fun h =>
    sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x
  have hfib : ∀ U : Finset (Fin (n * N) × Fin (m * N)),
      ∑ x with cell (n * N) (m * N) (q x) ∈ U, w x =
        ∑ j ∈ U, ∑ x with cell (n * N) (m * N) (q x) = j, w x := fun U => by
    rw [← sum_fiberwise_of_maps_to (t := U) fun x hx => (mem_filter.1 hx).2]
    refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
  have hcell : ∀ x, (cell (n * N) (m * N) (q x) ∈ S₁ ×ˢ S₂ → cell n m (q x + p) = k) ∧
      (cell n m (q x + p) = k → cell (n * N) (m * N) (q x) ∈ T₁ ×ˢ T₂) := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [mem_product] at h
      exact Prod.ext (Fin.ext ((hst₁ _).1 ⟨_, h.1, rfl⟩)) (Fin.ext ((hst₂ _).1 ⟨_, h.2, rfl⟩))
    · obtain ⟨j₁, hj₁, e₁⟩ := (hst₁ (q x).1).2 (congrArg (fun j : Fin n × Fin m => (j.1 : ℕ)) h)
      obtain ⟨j₂, hj₂, e₂⟩ := (hst₂ (q x).2).2 (congrArg (fun j : Fin n × Fin m => (j.2 : ℕ)) h)
      exact mem_product.2 ⟨by rwa [show (cell (n * N) (m * N) (q x)).1 = j₁ from Fin.ext e₁],
        by rwa [show (cell (n * N) (m * N) (q x)).2 = j₂ from Fin.ext e₂]⟩
  constructor
  · refine le_trans ?_ (hsub (A := {x | cell (n * N) (m * N) (q x) ∈ S₁ ×ˢ S₂})
      fun x hx => mem_filter.2 ⟨mem_univ x, (hcell x).1 (mem_filter.1 hx).2⟩)
    rw [hfib]
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ fun j _ => (hfine j).1)
    rw [card_product, nsmul_eq_mul, Nat.cast_mul, hc]
    have h₁ : ((N : ℝ) - 1) ^ 2 ≤ (S₁.card : ℝ) * S₂.card := by
      rw [sq]; exact mul_le_mul hS₁ hS₂ (by linarith) (Nat.cast_nonneg _)
    have h₂ : (1 - (η + 8 / N)) * (N : ℝ) ^ 2 ≤ ((N : ℝ) - 1) ^ 2 * (1 - η) := by
      field_simp
      nlinarith
    calc κ / (n * m) * (1 - (η + 8 / N))
        = κ / (n * m) / (N : ℝ) ^ 2 * ((1 - (η + 8 / N)) * (N : ℝ) ^ 2) := by field_simp
      _ ≤ κ / (n * m) / (N : ℝ) ^ 2 * ((S₁.card : ℝ) * S₂.card * (1 - η)) :=
          mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right h₁ (by linarith)))
            (by positivity)
      _ = _ := by ring
  · refine le_trans (hsub (B := {x | cell (n * N) (m * N) (q x) ∈ T₁ ×ˢ T₂})
      fun x hx => mem_filter.2 ⟨mem_univ x, (hcell x).2 (mem_filter.1 hx).2⟩) ?_
    rw [hfib]
    refine le_trans (sum_le_card_nsmul _ _ _ fun j _ => (hfine j).2) ?_
    rw [card_product, nsmul_eq_mul, Nat.cast_mul, hc]
    have h₁ : (T₁.card : ℝ) * T₂.card ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul hT₁ hT₂ (Nat.cast_nonneg _) (by linarith)
    have h₂ : ((N : ℝ) + 1) ^ 2 * (1 + η) ≤ (1 + (η + 8 / N)) * (N : ℝ) ^ 2 := by
      field_simp
      nlinarith
    calc (T₁.card : ℝ) * T₂.card * (κ / (n * m) / (N : ℝ) ^ 2 * (1 + η))
        = κ / (n * m) / (N : ℝ) ^ 2 * ((T₁.card : ℝ) * T₂.card * (1 + η)) := by ring
      _ ≤ κ / (n * m) / (N : ℝ) ^ 2 * ((1 + (η + 8 / N)) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁ (by linarith)).trans h₂)
            (by positivity)
      _ = _ := by field_simp

end SurfaceSubgroups.Matching
