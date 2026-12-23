import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# The trace and derivations

Let `S` be free and finite over `R`, let `δ` be a derivation of `R` and `d` a derivation of `S`
into a module with an element `τ` that has no torsion, such that `d` is `δ • τ` on `R`.  If
`p • d x` is a multiple of `τ` for `x` in a basis and for `x = a`, the multiplier of `τ` in
`p • d a` has trace `p` times the derivative of the trace of `a`.

## Main results

* `Algebra.trace_derivation`.
-/

namespace Algebra

/-- The trace carries a derivation to a derivation. -/
theorem trace_derivation {k R S M ι : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra R S] [AddCommGroup M] [Module S M] [Module k M] [Fintype ι]
    (b : Module.Basis ι R S) {δ : Derivation k R R} {d : Derivation k S M} {τ : M}
    (hd : ∀ r, d (algebraMap R S r) = algebraMap R S (δ r) • τ)
    (hτ : ∀ e : S, e • τ = 0 → e = 0) {p : R} {a c : S} {cb : ι → S}
    (ha : algebraMap R S p • d a = c • τ) (hb : ∀ j, algebraMap R S p • d (b j) = cb j • τ) :
    Algebra.trace R S c = p * δ (Algebra.trace R S a) := by
  classical
  set A := leftMulMatrix b a with hA
  set Γ : ι → ι → R := fun i j => b.repr (cb j) i with hΓ
  have key : ∀ j, b j * c + a * cb j =
      ∑ i, algebraMap R S (p * δ (A i j)) * b i + ∑ i, algebraMap R S (A i j) * cb i := fun j => by
    refine sub_eq_zero.1 (hτ _ ?_)
    have h : a * b j = ∑ i, algebraMap R S (A i j) * b i := by
      conv_lhs => rw [← b.sum_repr (a * b j)]
      simp [hA, leftMulMatrix_eq_repr_mul, Algebra.smul_def]
    have h' := congrArg (fun x => algebraMap R S p • d x) h
    simp only [Derivation.leibniz, map_sum, hd, smul_add, Finset.smul_sum, smul_smul] at h'
    rw [sub_smul, sub_eq_zero, add_smul, add_smul, Finset.sum_smul, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    rw [mul_comm (b j) c]
    have e₁ : (algebraMap R S p * a) • d (b j) = (a * cb j) • τ := by
      rw [mul_comm, mul_smul, hb, smul_smul]
    have e₂ : (algebraMap R S p * b j) • d a = (c * b j) • τ := by
      rw [mul_comm, mul_smul, ha, smul_smul, mul_comm]
    rw [e₁, e₂] at h'
    rw [add_comm] at h'
    refine h'.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [show (algebraMap R S p * algebraMap R S (A i j)) • d (b i) =
      (algebraMap R S (A i j) * cb i) • τ by rw [mul_comm, mul_smul, hb, smul_smul],
      map_mul, add_comm, mul_comm (b i), ← mul_assoc]
  have hc : ∀ j, leftMulMatrix b c j j + ∑ i, Γ i j * A j i =
      p * δ (A j j) + ∑ i, A i j * Γ j i := fun j => by
    have h := congrArg (fun x => b.repr x j) (key j)
    simp only [map_add, map_sum, ← Algebra.smul_def, map_smul, Finsupp.add_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    rw [leftMulMatrix_eq_repr_mul, mul_comm c]
    refine Eq.trans (congrArg (b.repr (b j * c) j + ·) ?_) h
    conv_rhs => rw [← b.sum_repr (cb j), Finset.mul_sum]
    simp [hA, hΓ, leftMulMatrix_eq_repr_mul]
  rw [trace_eq_matrix_trace b, trace_eq_matrix_trace b, Matrix.trace, Matrix.trace, map_sum,
    Finset.mul_sum]
  simp only [Matrix.diag]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hc j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun j i => A i j * Γ j i)] at hsum
  refine add_right_cancel (hsum.trans ?_)
  simp [mul_comm]
  exact hA ▸ rfl

end Algebra
