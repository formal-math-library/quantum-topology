/-
The periods of the standard systems of curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Standard
import Canon.Lemmas.Skein.Punctured.Intersect

/-!
# The periods of the standard systems

The standard systems of different monomials are told apart by the periods of their curves, up
to proportionality: the circles are the curves with period zero, which gives the number of
circles; the number of curves then gives the number of lines; and the direction of the lines is
determined up to sign by the integer vectors orthogonal to it.

## Main results

* `Skein.Punctured.eq_of_equiv_stdPeriod`: a bijection between the curves of the standard
  systems of two monomials which respects orthogonality to the periods forces the monomials to
  agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- An integer vector is zero exactly when every integer vector is orthogonal to it. -/
theorem eq_zero_iff_forall_orthogonal (w : ℤ × ℤ) :
    w = 0 ↔ ∀ v : ℤ × ℤ, v.1 * w.1 + v.2 * w.2 = 0 := by
  constructor
  · rintro rfl v
    simp
  · intro h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2

/-- The period of a curve of a standard system with a nonzero direction vanishes exactly for
the circles. -/
theorem stdPeriod_eq_zero_iff (m : ℕ) {u : ℤ × ℤ} (hu : u ≠ 0) (i : ℕ) :
    stdPeriod m u i = 0 ↔ i < m := by
  rw [stdPeriod]
  split_ifs with h
  · simp [h]
  · simp [h, hu]

/-- The direction of the lines of a standard system does not vanish. -/
theorem stdDir_ne_zero (σ : Option (ℕ × Slope)) : stdDir σ ≠ 0 := by
  intro h
  have h0 := isCoprime_stdDir σ
  rw [h] at h0
  exact not_isCoprime_zero_zero h0

/-- The number of circles of the standard system of a monomial is at most the number of its
curves. -/
theorem fst_le_stdCard (q : ℕ × Option (ℕ × Slope)) : q.1 ≤ stdCard q := by
  obtain ⟨m, _ | ⟨k, u⟩⟩ := q
  · exact le_rfl
  · exact Nat.le_add_right m (k + 1)

/-- Among the first `n` natural numbers, `m ≤ n` are less than `m`. -/
theorem card_subtype_val_lt {m n : ℕ} (h : m ≤ n) :
    Fintype.card {i : Fin n // (i : ℕ) < m} = m := by
  have e : {i : Fin n // (i : ℕ) < m} ≃ Fin m :=
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun j => ⟨⟨j, lt_of_lt_of_le j.2 h⟩, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- **The standard systems of different monomials have different periods.**  If a bijection
between the curves of the standard systems of two monomials matches the curves in such a way
that the same integer vectors are orthogonal to the periods of matched curves, the monomials
agree. -/
theorem eq_of_equiv_stdPeriod {q q' : ℕ × Option (ℕ × Slope)}
    (σ : Fin (stdCard q) ≃ Fin (stdCard q'))
    (h : ∀ (i : Fin (stdCard q)) (v : ℤ × ℤ),
      v.1 * (stdPeriod q.1 (stdDir q.2) i).1 + v.2 * (stdPeriod q.1 (stdDir q.2) i).2 = 0 ↔
        v.1 * (stdPeriod q'.1 (stdDir q'.2) (σ i)).1 +
          v.2 * (stdPeriod q'.1 (stdDir q'.2) (σ i)).2 = 0) :
    q = q' := by
  have hlt : ∀ i : Fin (stdCard q), (i : ℕ) < q.1 ↔ ((σ i : Fin (stdCard q')) : ℕ) < q'.1 := by
    intro i
    rw [← stdPeriod_eq_zero_iff q.1 (stdDir_ne_zero q.2), ← stdPeriod_eq_zero_iff q'.1
      (stdDir_ne_zero q'.2), eq_zero_iff_forall_orthogonal, eq_zero_iff_forall_orthogonal]
    exact forall_congr' fun v => h i v
  have hm : q.1 = q'.1 := by
    rw [← card_subtype_val_lt (fst_le_stdCard q), ← card_subtype_val_lt (fst_le_stdCard q')]
    exact Fintype.card_congr (σ.subtypeEquiv hlt)
  have hN : stdCard q = stdCard q' := by simpa using Fintype.card_congr σ
  obtain ⟨m, _ | ⟨k, u⟩⟩ := q <;> obtain ⟨m', _ | ⟨k', u'⟩⟩ := q'
  · exact Prod.ext hm rfl
  · simp only [stdCard] at hN hm
    omega
  · simp only [stdCard] at hN hm
    omega
  · simp only [stdCard] at hN hm
    have hk : k = k' := by omega
    subst hm hk
    have hi : ¬ (((⟨m, by simp [stdCard]⟩ : Fin (stdCard (m, some (k, u)))) : ℕ) < m) :=
      lt_irrefl m
    have hi' := (hlt ⟨m, by simp [stdCard]⟩).not.1 hi
    have h0 := (h ⟨m, by simp [stdCard]⟩ (-u.1.2, u.1.1)).1 (by
      rw [stdPeriod, if_neg hi]
      simp only [stdDir]
      ring)
    rw [stdPeriod, if_neg hi'] at h0
    simp only [stdDir] at h0
    have huu : u = u' := by
      rcases eq_or_eq_neg_of_det_eq_zero u.2.1 u'.2.1 (by linarith) with h1 | h1
      · exact Subtype.ext h1
      · exact absurd (h1 ▸ u.2.2) (not_isRep_neg u'.2.2)
    rw [huu]

end Skein.Punctured
