import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rank-one idempotent matrices of size two

A two by two matrix with trace one and determinant zero is the projection onto a line.  It
compresses a matrix to a multiple of itself, so the traces of products of three of them satisfy the
cocycle identity of a line bundle, and it lifts along surjections with nilpotent kernel.

## Main results

* `Matrix.mul_mul_self_of_det_eq_zero`
* `Matrix.trace_mul_trace_eq`, `Matrix.trace_mul_trace_eq'`: the two sides of the cocycle identity.
* `Matrix.exists_rankOne_lift`
-/

namespace Matrix

variable {R : Type*} [CommRing R] {a b c d e : Matrix (Fin 2) (Fin 2) R}

/-- A matrix of rank at most one compresses a matrix to a multiple of itself. -/
theorem mul_mul_self_of_det_eq_zero (hd : e.det = 0)
    (M : Matrix (Fin 2) (Fin 2) R) : e * M * e = (e * M).trace • e := by
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mul_apply, Fin.sum_univ_two, smul_apply, trace_fin_two, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination (-(M 1 1)) * hd
  · linear_combination (M 0 1) * hd
  · linear_combination (M 1 0) * hd
  · linear_combination (-(M 0 0)) * hd

/-- One side of the cocycle identity. -/
theorem trace_mul_trace_eq (ha : a.det = 0) (hc : c.det = 0) :
    (c * b * a).trace * (d * c * a).trace = (c * a).trace * (d * c * b * a).trace := by
  calc (c * b * a).trace * (d * c * a).trace
      = (d * ((c * (b * a)).trace • c) * a).trace := by
        rw [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc c b a]
    _ = (d * c * b * (a * c * a)).trace := by
        rw [← mul_mul_self_of_det_eq_zero hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mul_mul_self_of_det_eq_zero ha, mul_smul_comm, trace_smul, smul_eq_mul,
          trace_mul_comm a c]

/-- The other side of the cocycle identity. -/
theorem trace_mul_trace_eq' (hb : b.det = 0) (hd : d.det = 0) :
    (d * c * b).trace * (d * b * a).trace = (d * b).trace * (d * c * b * a).trace := by
  calc (d * c * b).trace * (d * b * a).trace
      = (((d * (c * b)).trace • d) * (b * a)).trace := by
        rw [smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc d c b, Matrix.mul_assoc d b a]
    _ = (d * c * (b * d * b) * a).trace := by
        rw [← mul_mul_self_of_det_eq_zero hd]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mul_mul_self_of_det_eq_zero hb, mul_smul_comm, smul_mul_assoc, trace_smul,
          smul_eq_mul, trace_mul_comm b d]

/-- An idempotent of size two congruent to a rank-one one modulo nilpotents has rank one. -/
theorem trace_eq_one_and_det_eq_zero (he : IsIdempotentElem e)
    (ht : IsNilpotent (e.trace - 1)) (hd : IsNilpotent e.det) : e.trace = 1 ∧ e.det = 0 := by
  have hdet : IsIdempotentElem e.det := by
    rw [IsIdempotentElem, ← det_mul, he.eq]
  have h0 : e.det = 0 := hdet.eq_zero_of_isNilpotent hd
  refine ⟨?_, h0⟩
  have htr : IsIdempotentElem e.trace := by
    have h := congrArg Matrix.trace he.eq
    rw [trace_fin_two, trace_fin_two] at h
    rw [det_fin_two] at h0
    simp only [mul_apply, Fin.sum_univ_two] at h
    rw [IsIdempotentElem, trace_fin_two]
    linear_combination h + 2 * h0
  have h1 : IsNilpotent (1 - e.trace) := by simpa using ht.neg
  exact (sub_eq_zero.1 (htr.one_sub.eq_zero_of_isNilpotent h1)).symm

/-- **Rank-one idempotents lift along surjections with nilpotent kernel.** -/
theorem exists_rankOne_lift {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Surjective f)
    (hk : ∀ x ∈ RingHom.ker f, IsNilpotent x) {e₀ : Matrix (Fin 2) (Fin 2) S}
    (ht : e₀.trace = 1) (hd : e₀.det = 0) :
    ∃ e : Matrix (Fin 2) (Fin 2) R, e.trace = 1 ∧ e.det = 0 ∧ e.map f = e₀ := by
  have hker : ∀ M ∈ RingHom.ker (f.mapMatrix (m := Fin 2)), IsNilpotent M := by
    intro M hM
    have h0 : ∀ i j, IsNilpotent (M i j) := fun i j =>
      hk _ (congrFun (congrFun (hM : f.mapMatrix M = 0) i) j)
    have hsq : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
    have hn : ∀ {r : R}, IsNilpotent r → ∀ N : Matrix (Fin 2) (Fin 2) R, IsNilpotent (r • N) :=
      fun {r} ⟨n, h⟩ N => ⟨n, by rw [smul_pow, h, zero_smul]⟩
    have ht' : IsNilpotent M.trace :=
      trace_fin_two M ▸ (Commute.all _ _).isNilpotent_add (h0 0 0) (h0 1 1)
    have hd' : IsNilpotent M.det := det_fin_two M ▸ (Commute.all _ _).isNilpotent_sub
      ((Commute.all _ _).isNilpotent_mul_left (h0 1 1))
        ((Commute.all _ _).isNilpotent_mul_left (h0 1 0))
    have hcomm : Commute (M.trace • M) (M.det • (1 : Matrix (Fin 2) (Fin 2) R)) :=
      ((Commute.one_right M).smul_left _).smul_right _
    have h2 : IsNilpotent (M ^ 2) := hsq ▸ hcomm.isNilpotent_sub (hn ht' M) (hn hd' 1)
    exact h2.of_pow
  have he₀ : IsIdempotentElem e₀ := by
    have h := mul_mul_self_of_det_eq_zero hd 1
    rw [mul_one, ht, one_smul] at h
    exact h
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ hker e₀
    ⟨e₀.map (Function.surjInv hf), by ext i j; exact Function.surjInv_eq hf _⟩ he₀
  have hmap : e.map f = e₀ := hee
  have hn : ∀ r : R, f r = 0 → IsNilpotent r := fun r hr => hk r hr
  obtain ⟨h₁, h₂⟩ := trace_eq_one_and_det_eq_zero he (hn _ (by
      rw [map_sub, map_one,
        show f e.trace = (e.map f).trace from AddMonoidHom.map_trace f.toAddMonoidHom e]
      exact sub_eq_zero.2 ((congrArg Matrix.trace hmap).trans ht)))
    (hn _ ((f.map_det e).trans ((congrArg det hmap).trans hd)))
  exact ⟨e, h₁, h₂, hmap⟩

end Matrix
