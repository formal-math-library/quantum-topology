import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Localisation with a diagonal class

A linear form given by a sum over finitely many points, divided by weights, for which a tensor
evaluates to the weights on the diagonal and to zero off it, satisfies a decomposition identity.
After any specialisation the form `(f, g) ↦ Φ (f g)` then has rank the number of points.

## Main results

* `QuantumGroup.Positivity.form_mul_eq_sum`
* `QuantumGroup.Positivity.finrank_quotient_ker_specialForm`
-/

open Module Finset

namespace QuantumGroup.Positivity

variable {k R L A P J : Type*} [Field k] [CommRing R] [Algebra k R] [Field L] [CommRing A]
  [Algebra R A] [Fintype P] [DecidableEq P] [Fintype J] {ι : R →+* L} (hι : Function.Injective ι)
  {ev : P → A →ₐ[R] R} {e : P → R} (he : ∀ p, ι (e p) ≠ 0) {Φ : A →ₗ[R] R}
  (hΦ : ∀ f, ι (Φ f) = ∑ p, ι (ev p f) / ι (e p)) {a b : J → A}
  (hΔ : ∀ p q, ∑ j, ev p (a j) * ev q (b j) = if p = q then e p else 0)

include hι he hΦ hΔ

/-- The decomposition of the form by the diagonal class. -/
theorem form_mul_eq_sum (f g : A) : Φ (f * g) = ∑ j, Φ (f * b j) * Φ (a j * g) := by
  refine hι ?_
  simp only [map_sum, map_mul, hΦ]
  calc ∑ p, ι (ev p f) * ι (ev p g) / ι (e p)
      = ∑ p, ∑ q, ι (ev p f) * ι (ev q g) / (ι (e p) * ι (e q)) *
          ι (∑ j, ev q (a j) * ev p (b j)) := by
        refine sum_congr rfl fun p _ => ?_
        simp only [hΔ, apply_ite ι, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        field_simp [he p]
    _ = ∑ j, (∑ p, ι (ev p f) * ι (ev p (b j)) / ι (e p)) *
          ∑ q, ι (ev q (a j)) * ι (ev q g) / ι (e q) := by
        conv_lhs => simp only [map_sum, map_mul, mul_sum]
        simp only [sum_mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun q _ => sum_congr rfl fun j _ => by ring

/-- The trace of the pairing of the two halves of the diagonal class is the number of points. -/
theorem sum_form_mul_eq_card : ∑ j, Φ (b j * a j) = Fintype.card P := by
  refine hι ?_
  simp only [map_sum, map_mul, hΦ, map_natCast]
  rw [sum_comm]
  simp only [← sum_div]
  calc ∑ p, (∑ j, ι (ev p (b j)) * ι (ev p (a j))) / ι (e p) = ∑ _p : P, (1 : L) := by
        refine sum_congr rfl fun p _ => ?_
        rw [show ∑ j, ι (ev p (b j)) * ι (ev p (a j)) = ι (∑ j, ev p (a j) * ev p (b j)) by
          simp [map_sum, map_mul, mul_comm], hΔ, if_pos rfl, div_self (he p)]
    _ = Fintype.card P := by simp

variable [CharZero k] [Algebra k A] {ε : R →ₐ[k] k}
  (B : A →ₗ[k] Dual k A) (hB : ∀ f g, B f g = ε (Φ (f * g)))

include hB

/-- **The rank of a specialised form.** After any specialisation the form has a radical of
codimension the number of points. -/
theorem finrank_quotient_ker_specialForm :
    FiniteDimensional k (A ⧸ LinearMap.ker B) ∧
      finrank k (A ⧸ LinearMap.ker B) = Fintype.card P := by
  classical
  have key : ∀ f g, B f g = ∑ j, B f (b j) * B (a j) g := fun f g => by
    simp only [hB]
    rw [form_mul_eq_sum hι he hΦ hΔ, map_sum]
    simp only [map_mul]
  let S : A →ₗ[k] J → k := LinearMap.pi fun j => (LinearMap.applyₗ (b j)).comp B
  let M : Matrix J J k := Matrix.of fun j l => B (a l) (b j)
  have hS : ∀ f j, S f j = B f (b j) := fun _ _ => rfl
  have hSM : ∀ f, Matrix.toLin' M (S f) = S f := fun f => funext fun j => by
    rw [Matrix.toLin'_apply, hS, key f (b j)]
    exact sum_congr rfl fun l _ => by simp [M, hS, mul_comm]
  have hker : LinearMap.ker S = LinearMap.ker B := by
    ext f
    refine ⟨fun h => LinearMap.ext fun g => ?_, fun h => funext fun j => by
      rw [hS, LinearMap.mem_ker.1 h]; rfl⟩
    rw [key f g]
    refine sum_eq_zero fun j _ => ?_
    rw [← hS, LinearMap.mem_ker.1 h]
    simp
  have hproj : LinearMap.IsProj (LinearMap.range S) (Matrix.toLin' M) := by
    refine ⟨fun v => ?_, ?_⟩
    · refine ⟨∑ l, v l • a l, funext fun j => ?_⟩
      rw [hS, map_sum, LinearMap.sum_apply, Matrix.toLin'_apply]
      exact sum_congr rfl fun l _ => by simp [M, mul_comm]
    · rintro _ ⟨f, rfl⟩
      exact hSM f
  have hrank : (finrank k (LinearMap.range S) : k) = Fintype.card P := by
    rw [← hproj.trace, Matrix.trace_toLin'_eq]
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, hB]
    rw [← map_natCast ε, ← sum_form_mul_eq_card hι he hΦ hΔ, map_sum]
    exact sum_congr rfl fun j _ => by rw [mul_comm]
  rw [← hker]
  refine ⟨Module.Finite.equiv S.quotKerEquivRange.symm, ?_⟩
  rw [S.quotKerEquivRange.finrank_eq]
  exact_mod_cast hrank

end QuantumGroup.Positivity
