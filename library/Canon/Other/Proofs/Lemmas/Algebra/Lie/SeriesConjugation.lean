import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NoncommRing

/-!
# Deformations of a Lie homomorphism into an algebra

If every one-cocycle of a Lie algebra with values in an algebra, acted on through a Lie
homomorphism `δ`, is inner, then every deformation of `δ` to formal series is conjugate to `δ` by
a series starting with one.

## Main results

* `Canon.SeriesConjugation.exists_conjugate`
-/

noncomputable section

namespace Canon.SeriesConjugation

open PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g A : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] [Ring A] [Algebra k A]

/-- The defect of conjugacy of `P`: the series `φ x P - P δ x`. -/
def defect (δ : g →ₗ⁅k⁆ A) (φ : g →ₗ[k] PowerSeries A) (P : PowerSeries A) :
    g →ₗ[k] PowerSeries A where
  toFun x := φ x * P - P * C (δ x)
  map_add' x y := by simp only [map_add, add_mul, mul_add]; abel
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, smul_sub, smul_mul_assoc, ← mul_smul_comm]
    congr 2
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n <;> simp [coeff_C]

variable (δ : g →ₗ⁅k⁆ A) (φ : g →ₗ[k] PowerSeries A)

theorem defect_apply (P : PowerSeries A) (x : g) :
    defect δ φ P x = φ x * P - P * C (δ x) :=
  rfl

/-- A one-step improvement: a defect vanishing below degree `n` is removed in degree `n`. -/
theorem exists_step
    (hH : ∀ c : g →ₗ[k] A, (∀ x y, c ⁅x, y⁆ = δ x * c y - c y * δ x - (δ y * c x - c x * δ y)) →
      ∃ m, ∀ x, c x = δ x * m - m * δ x)
    (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (h0 : ∀ x, coeff 0 (φ x) = δ x)
    (n : ℕ) (P : PowerSeries A) (hP : ∀ i < n, ∀ x, coeff i (defect δ φ P x) = 0) :
    ∃ m : A, ∀ x, ∀ i ≤ n, coeff i (defect δ φ (P + monomial n m) x) = 0 := by
  have hmul : ∀ x y, coeff n (φ x * defect δ φ P y) = δ x * coeff n (defect δ φ P y) := fun x y ↦ by
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [h0]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have : b < n := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact absurd (by rw [show b = n by omega]) hne
        · omega
      rw [hP b this y, mul_zero]
    · simp
  have hD : ∀ x y, defect δ φ P ⁅x, y⁆ = φ x * defect δ φ P y + defect δ φ P x * C (δ y) -
      (φ y * defect δ φ P x + defect δ φ P y * C (δ x)) := fun x y ↦ by
    simp only [defect_apply, hlie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      map_sub, map_mul]
    noncomm_ring
  obtain ⟨m, hm⟩ := hH ((coeff n).restrictScalars k ∘ₗ defect δ φ P) fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hD, map_sub, map_add,
      hmul, coeff_mul_C]
    abel
  refine ⟨-m, fun x i hi ↦ ?_⟩
  have e : defect δ φ (P + monomial n (-m)) x = defect δ φ P x +
      (φ x * monomial n (-m) - monomial n (-m) * C (δ x)) := by
    simp only [defect_apply, mul_add, add_mul]
    abel
  rw [e, map_add, map_sub, coeff_mul_C, coeff_monomial]
  rcases hi.lt_or_eq with h | rfl
  · rw [hP i h x, if_neg h.ne, zero_mul, sub_zero, zero_add, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_monomial, if_neg (by omega), mul_zero]
  · rw [if_pos rfl, show coeff i (defect δ φ P x) = δ x * m - m * δ x from hm x, coeff_mul,
      Finset.sum_eq_single (0, i)]
    · simp [h0]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have : b ≠ i := by
        rintro rfl
        exact hne (by rw [show a = 0 by omega])
      rw [coeff_monomial, if_neg this, mul_zero]
    · simp

/-- The defect in degrees up to `n` sees the series up to degree `n` only. -/
theorem coeff_defect_congr {P Q : PowerSeries A} {n : ℕ}
    (h : ∀ i ≤ n, coeff i P = coeff i Q) (x : g) :
    coeff n (defect δ φ P x) = coeff n (defect δ φ Q x) := by
  simp only [defect_apply, map_sub, coeff_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun p hp ↦ ?_ <;>
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  · rw [h p.2 (by omega)]
  · rw [h p.1 (by omega)]

/-- A deformation of `δ` is conjugate to `δ` by a series starting with one, if all one-cocycles
are inner. -/
theorem exists_conjugate
    (hH : ∀ c : g →ₗ[k] A, (∀ x y, c ⁅x, y⁆ = δ x * c y - c y * δ x - (δ y * c x - c x * δ y)) →
      ∃ m, ∀ x, c x = δ x * m - m * δ x)
    (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (h0 : ∀ x, coeff 0 (φ x) = δ x) :
    ∃ F : (PowerSeries A)ˣ, coeff 0 F.val = 1 ∧ ∀ x, F.val * C (δ x) = φ x * F.val := by
  have step : ∀ n (P : PowerSeries A), ∃ Q : PowerSeries A, (∀ i < n + 1, coeff i Q = coeff i P) ∧
      ((∀ i < n + 1, ∀ x, coeff i (defect δ φ P x) = 0) →
        ∀ i < n + 2, ∀ x, coeff i (defect δ φ Q x) = 0) := fun n P ↦ by
    by_cases hP : ∀ i < n + 1, ∀ x, coeff i (defect δ φ P x) = 0
    · obtain ⟨m, hm⟩ := exists_step δ φ hH hlie h0 (n + 1) P hP
      exact ⟨P + monomial (n + 1) m,
        fun i hi ↦ by simp [coeff_monomial, hi.ne],
        fun _ i hi x ↦ hm x i (by omega)⟩
    · exact ⟨P, fun _ _ ↦ rfl, fun h ↦ absurd h hP⟩
  choose Q hQ hQ' using step
  let P : ℕ → PowerSeries A := fun n ↦ Nat.rec 1 (fun i P ↦ Q i P) n
  have hP : ∀ n, ∀ i < n + 1, ∀ x, coeff i (defect δ φ (P n) x) = 0 := by
    intro n
    induction n with
    | zero =>
      intro i hi x
      obtain rfl : i = 0 := by omega
      simp [P, defect_apply, h0, -coeff_zero_eq_constantCoeff]
    | succ n ih => exact hQ' n (P n) ih
  have stable : ∀ n i, i ≤ n → coeff i (P n) = coeff i (P i) := by
    intro n
    induction n with
    | zero => intro i hi; obtain rfl : i = 0 := (by omega); rfl
    | succ n ih =>
      intro i hi
      rcases hi.lt_or_eq with h | rfl
      · exact (hQ n (P n) i h).trans (ih i (by omega))
      · rfl
  let S : PowerSeries A := mk fun n ↦ coeff n (P n)
  have hS0 : coeff 0 S = 1 := by simp [S, P]
  have hu : IsUnit S := isUnit_iff_constantCoeff.2
    (by rw [← coeff_zero_eq_constantCoeff_apply, hS0]; exact isUnit_one)
  refine ⟨hu.unit, hS0, fun x ↦ ?_⟩
  rw [IsUnit.unit_spec]
  refine (sub_eq_zero.1 (PowerSeries.ext fun n ↦ ?_)).symm
  rw [← defect_apply δ φ, map_zero,
    coeff_defect_congr δ φ (Q := P n) (fun i hi ↦ by rw [coeff_mk, stable n i hi]) x]
  exact hP n n (Nat.lt_succ_self n) x

end Canon.SeriesConjugation

end
