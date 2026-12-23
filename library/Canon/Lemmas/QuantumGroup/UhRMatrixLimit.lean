/-
The universal R-matrix of the `h`-adic quantum group modulo `h`, and its flip in rank one.
-/
import Canon.Lemmas.QuantumGroup.UhRMatrixModH
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon

/-!
# The universal R-matrix of `U_h(𝔤)`: its classical limit and its flip

* `QuantumGroup.UhB.exists_rMatrix_eq_one_add_X_smul`: the element `R̃ R̊` along any word is `1`
  modulo `h`.
* `QuantumGroup.UhB.isUniversalRMatrix_rMatrix_of_ne_zero`: along a reduced word of the longest
  element it is a universal R-matrix.
* `QuantumGroup.UhB.rMatrix_mul_comm_ne_one`: in rank one `R R₂₁ ≠ 1`, so that the R-matrix of
  `U_h(𝔰𝔩₂)` is not triangular.
-/

open PowerSeries TensorProduct Kronecker

namespace QuantumGroup

namespace UhB

section ModH

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The element `R̃ R̊` of the completed tensor square of `U_h(𝔤)` along any word is `1` modulo
`h`: the exponentials and `q`-exponentials of which it is the product have arguments that are
multiples of `h`. -/
theorem exists_rMatrix_eq_one_add_X_smul (hC : C.IsFiniteType) (w : List I) :
    ∃ c : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      rMatrix k C t hC w = 1 + (X : k⟦X⟧) • c := by
  have hf : ∀ z : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      ((Pi.evalRingHom (fun n : ℕ => (UhB k C t ⊗[k⟦X⟧] UhB k C t) ⧸
        Hadic.powIdeal k (UhB k C t ⊗[k⟦X⟧] UhB k C t) n) 1).comp
        (Hadic.completedTensor k (UhB k C t) (UhB k C t)).val.toRingHom)
        ((X : k⟦X⟧) • z) = 0 := fun z => by
    have h := Hadic.pow_smul_quotient k (UhB k C t ⊗[k⟦X⟧] UhB k C t) (le_refl 1) (z.1 1)
    rw [pow_one] at h
    exact h
  have h1 := map_rMatrix_eq_one k C t _ hf w
  have h2 : (rMatrix k C t hC w - 1 : Hadic.completedTensor k (UhB k C t) (UhB k C t)).1 1 =
      0 := by
    have e : (rMatrix k C t hC w - 1 : Hadic.completedTensor k (UhB k C t) (UhB k C t)).1 1 =
        (rMatrix k C t hC w).1 1 - 1 := rfl
    rw [e, sub_eq_zero]
    exact h1
  obtain ⟨y, hy⟩ := Hadic.exists_eq_smul_of_apply_eq_zero k (UhB k C t ⊗[k⟦X⟧] UhB k C t) h2
  refine ⟨y, ?_⟩
  rw [pow_one] at hy
  rw [← hy]
  abel

end ModH

section Universal

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The theorem of Drinfeld and Jimbo.**  For a Cartan datum of finite type, a reduced word
`w` of the longest element of the Weyl group and `t` with nonzero constant coefficient, over a
field of characteristic zero, the element `R̃ R̊` along `w` is a universal R-matrix for the
coproduct of `UhB k C t`. -/
theorem isUniversalRMatrix_rMatrix_of_ne_zero (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrix k C t hC w) :=
  isUniversalRMatrix_mul_cartan k t hC.isUnit_det_pairing (rMatrix.isUnit_quasi k C t w)
    (rMatrix.quasi_mul_H k C t w) (rMatrix.quasi_mul_E k C t ht hw)
    (rMatrix.quasi_mul_F k C t ht hw) (rMatrix.isTwistedBicharacter_quasi k C t ht hw)

end Universal

section RankOne

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (C : CartanDatum Unit) (t : k⟦X⟧)

/-- In rank one the element `R = R̃ R̊` along the one-letter word is not inverse to its flip,
`R R₂₁ ≠ 1`, when the constant coefficient of `t` is not zero: in the tensor square of the
vector representation the entry of `R R₂₁` at the place of `E ⊗ F` is `p - p⁻¹` times a unit,
where `p = e^{-t h d}`. -/
theorem rMatrix_mul_comm_ne_one (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    rMatrix k C t hC [()] *
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix k C t hC [()]) ≠ 1 := by
  intro h
  have hΦ : ∀ a b : UhB k C t,
      Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (Hadic.tmul k a b) =
        rankOneRep k C t a ⊗ₖ rankOneRep k C t b := fun a b => Hadic.tensorRep_tmul k _ _ a b
  have hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrix k C t hC [()]) =
      (1 + (((q k (-t) ^ C.d () : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d ())⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
      Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        ((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d () / 2)) *
          (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
    have e : rMatrix k C t hC [()] = rMatrix.quasi k C t [()] * rMatrix.cartan k C t (-t) := rfl
    rw [e, map_mul, map_quasi_singleton _ _ () (rankOneRep_E k C t ()) (rankOneRep_F k C t ()) hΦ,
      map_cartan_rankOne _ _ () (rankOneRep_H k C t ()) hΦ]
  have hc : (((q k (-t) ^ C.d () : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d ())⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ≠
      0 := fun h0 => by
    have h2 := congrArg (coeff 1) h0
    rw [coeff_one_q_pow_sub_inv, map_zero, map_neg] at h2
    have hd : (C.d () : k) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos ()).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hd) (neg_ne_zero.2 ht) h2
  have hcol : ∀ x : Fin 2 × Fin 2, x ≠ (0, 1) →
      Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrix k C t hC [()]) x (0, 1) =
        0 := fun x hx => by
    rw [hR, Matrix.mul_diagonal]
    obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hx
      | simp [Matrix.add_apply, Matrix.smul_apply]
  have h1 := congrArg (fun x : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧ => x (0, 1) (1, 0))
    (congrArg (Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)) h)
  simp only [map_mul, map_one] at h1
  rw [Matrix.mul_apply, Matrix.one_apply_ne (by decide),
    Finset.sum_eq_single ((1, 0) : Fin 2 × Fin 2)
      (fun x _ hx => by
        rw [Hadic.tensorRep_completedTensorComm]
        exact mul_eq_zero_of_right _ (hcol x.swap fun h' =>
          hx (Prod.swap_injective (a₂ := ((1 : Fin 2), (0 : Fin 2))) h')))
      (fun h' => absurd (Finset.mem_univ _) h'),
    Hadic.tensorRep_completedTensorComm] at h1
  have h2 : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrix k C t hC [()])
      (0, 1) (1, 0) *
      Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrix k C t hC [()])
        (0, 1) (0, 1) = 0 := h1
  rw [hR, Matrix.mul_diagonal, Matrix.mul_diagonal] at h2
  simp [Matrix.add_apply, Matrix.smul_apply] at h2
  exact hc (by simpa using h2)

end RankOne

end UhB

end QuantumGroup
