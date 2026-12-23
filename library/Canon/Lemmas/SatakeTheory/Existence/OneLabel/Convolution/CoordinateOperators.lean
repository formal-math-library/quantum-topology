/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Operators

/-!
# Values of differential operators determine their coefficients

Over an algebra with coordinates, a finite sum of monomials in the derivations with coefficients in
a module is zero as soon as all its values at functions are: apply it to the multiples of a function
by a coordinate and use induction on the order.

## Main results

* `DerivedGeometry.CoordinateSystem.eq_zero_of_sum_derivMonomial_smul`
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k A ι P : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [AddCommGroup P]
  [Module A P] (c : CoordinateSystem k A ι)

omit [CharZero k] in
/-- The monomials in the derivations on multiples by a coordinate. -/
theorem derivMonomial_coord_mul (i : ι) (m : ι →₀ ℕ) (a : A) :
    c.derivMonomial m (c.coord i * a) = c.coord i * c.derivMonomial m a +
      m i • c.derivMonomial (m - Finsupp.single i 1) a := by
  refine (c.derivEval_apply_coord_mul i (monomial m 1) a).trans
    (congrArg (c.coord i * c.derivEval (monomial m 1) a + ·) ?_)
  rw [pderiv_monomial, one_mul, ← mul_one ((m i : k)), ← smul_eq_mul, ← smul_monomial, map_smul,
    LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  rfl

/-- **Values of differential operators determine their coefficients**, in any module. -/
theorem eq_zero_of_sum_derivMonomial_smul (S : Finset (ι →₀ ℕ)) (q : (ι →₀ ℕ) → P)
    (h : ∀ a : A, ∑ m ∈ S, c.derivMonomial m a • q m = 0) : ∀ m ∈ S, q m = 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, ∀ m ∈ S, m.degree < d :=
    ⟨S.sup Finsupp.degree + 1, fun m hm => Nat.lt_succ_of_le (Finset.le_sup hm)⟩
  induction d generalizing S q with
  | zero => exact fun m hm => absurd (hd m hm) (Nat.not_lt_zero _)
  | succ d ih =>
    have key : ∀ m ∈ S, m ≠ 0 → q m = 0 := fun m hm hm0 => by
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
      let e : (ι →₀ ℕ) → (ι →₀ ℕ) := fun m => m - Finsupp.single i 1
      have he : ∀ m : ι →₀ ℕ, m i ≠ 0 → e m + Finsupp.single i 1 = m := fun m hm =>
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hm))
      have hinj : Set.InjOn e (S.filter fun m => m i ≠ 0) := fun m hm m' hm' h => by
        rw [← he m (Finset.mem_filter.1 hm).2, ← he m' (Finset.mem_filter.1 hm').2, h]
      have hz := ih ((S.filter fun m => m i ≠ 0).image e)
        (fun m => (m i + 1) • q (m + Finsupp.single i 1)) (fun a => by
          rw [Finset.sum_image hinj]
          have h₁ := h (c.coord i * a)
          have h₂ := congrArg (c.coord i • ·) (h a)
          simp only [derivMonomial_coord_mul, add_smul, Finset.sum_add_distrib, mul_smul,
            ← Finset.smul_sum, smul_zero] at h₁ h₂
          rw [h₂, zero_add] at h₁
          rw [← h₁, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          by_cases hm : m i = 0
          · simp [hm]
          · rw [if_pos hm, he m hm, smul_comm, ← smul_assoc]
            congr 2
            have := congrArg (· i) (he m hm)
            simpa using this)
        (fun m' hm' => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
          obtain ⟨hm, hi⟩ := Finset.mem_filter.1 hm
          have := hd m hm
          rw [← he m hi, map_add, Finsupp.degree_single] at this
          omega)
        (e m) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hm, hi⟩))
      rw [he m hi] at hz
      have hu : IsUnit (((e m) i + 1 : ℕ) : A) := by
        rw [← map_natCast (algebraMap k A)]
        exact (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))).map _
      rw [← Nat.cast_smul_eq_nsmul A] at hz
      exact hu.smul_eq_zero.1 hz
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have h1 := h 1
      rw [Finset.sum_eq_single_of_mem 0 hm fun m hm hm0 => by rw [key m hm hm0, smul_zero],
        derivMonomial_zero] at h1
      simpa using h1
    · exact key m hm hm0

end DerivedGeometry.CoordinateSystem
