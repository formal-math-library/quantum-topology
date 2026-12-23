/-
A plane curve that lies in another up to finitely many points.
-/
import Canon.Lemmas.PlaneModel.Slice
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Curves contained in a curve

## Main result

* `PlaneModel.eval_eq_zero_of_finite`: if a polynomial vanishes at all but finitely many zeros of
  another, which is not zero on any line parallel to the first axis, it vanishes at all of them.
-/

noncomputable section

namespace PlaneModel

open MvPolynomial

variable {k : Type*} [Field k]

/-- A zero of a polynomial is one of an irreducible factor. -/
theorem exists_irreducible_dvd_eval {F : MvPolynomial (Fin 2) k} (hF : F ≠ 0) {z : Fin 2 → k}
    (hz : eval z F = 0) : ∃ E, Irreducible E ∧ E ∣ F ∧ eval z E = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hF
  | unit u hu => exact absurd hz (hu.map (eval z)).ne_zero
  | mul F E h0 hE ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h1 | h1
    · exact ⟨E, hE, dvd_mul_right E F, h1⟩
    · obtain ⟨P, hP, hPF, hPz⟩ := ih h0 h1
      exact ⟨P, hP, hPF.mul_left E, hPz⟩

/-- If a polynomial `A` vanishes at all but finitely many zeros of a polynomial `F` that is not zero
on any line parallel to the first axis, it vanishes at all of them. -/
theorem eval_eq_zero_of_finite [IsAlgClosed k] {A F : MvPolynomial (Fin 2) k}
    (hF : ∀ w, slice w F ≠ 0) {t : Set (Fin 2 → k)} (ht : t.Finite)
    (h : ∀ z, eval z F = 0 → z ∉ t → eval z A = 0) {z : Fin 2 → k} (hz : eval z F = 0) :
    eval z A = 0 := by
  classical
  have hF0 : F ≠ 0 := fun h0 => hF 0 (by rw [h0, map_zero])
  set G := A * ∏ y ∈ ht.toFinset, (X 1 - C (y 1)) with hG
  have h1 : G ∈ vanishingIdeal k (zeroLocus k (Ideal.span {F})) := fun y hy => by
    have hy' : eval y F = 0 := hy F (Ideal.mem_span_singleton_self F)
    show eval y G = 0
    rw [hG, map_mul]
    by_cases hyt : y ∈ t
    · refine mul_eq_zero_of_right _ ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (ht.mem_toFinset.2 hyt) (by simp)
    · rw [h y hy' hyt, zero_mul]
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  obtain ⟨E, hE, hEF, hEz⟩ := exists_irreducible_dvd_eval hF0 hz
  rcases hE.prime.dvd_or_dvd (hE.prime.dvd_of_dvd_pow (hEF.trans (Ideal.mem_span_singleton.1 hn)))
    with h2 | h2
  · obtain ⟨Q, rfl⟩ := h2
    rw [map_mul, hEz, zero_mul]
  · obtain ⟨y, -, Q, hQ⟩ := (hE.prime.dvd_finsetProd_iff _).1 h2
    have h3 : slice (y 1) E * slice (y 1) Q = 0 := by
      rw [← map_mul, ← hQ]
      simp [slice]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · obtain ⟨R, rfl⟩ := hEF
      exact absurd (by rw [map_mul, h4, zero_mul]) (hF (y 1))
    · obtain ⟨R, rfl⟩ := dvd_of_slice_eq_zero h4
      have h5 : (X 1 - C (y 1) : MvPolynomial (Fin 2) k) ≠ 0 := fun h0 => by
        have := congrArg (eval ![0, y 1 + 1]) h0
        simp at this
      exact absurd (IsUnit.of_mul_eq_one R (mul_left_cancel₀ h5 (by
        linear_combination -hQ))) hE.not_isUnit

end PlaneModel
