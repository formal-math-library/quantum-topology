import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.Links3.Proofs.QuantumGroup.ThetaCoefficient
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.SimpleQuasiR
import Canon.Published3.QuantumGroup.QuasiRFactor

/-!
# The rank-one quasi-R-matrix in a pair of representations

A proof in the library takes two representations `π`, `π'` of a quantum group on an algebra, with
commuting images, and the finite sum `Canon.QuantumGroup.simpleQuasiR i π π' M` of multiples of the
products `π (E_i ^ n) * π' (F_i ^ n)` for `n < M`.  The official version is the factor
`Published3.QuantumGroup.quasiRFactor` of the quasi-R-matrix for a word with the single letter `i`.
It is a series in any topological algebra with an algebra map out of the tensor square of the
quantum group.  The two agree for the algebra map `x ⊗ y ↦ π x * π' y` when the power `π (E_i ^ M)`
vanishes and the parameter is not a root of unity.
-/

noncomputable section

open QuantumGroup (CartanDatum RootDatum.rootLattice Uq)
open scoped TensorProduct

namespace Published3.Links.SimpleQuasiR

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {A : Type*} [Ring A]
  [Algebra k A] {π π' : Canon.QuantumGroup C.toOther.rootLattice q →ₐ[k] A}

/-- The algebra map `x ⊗ y ↦ π x * π' y` out of the tensor square of the official quantum group, for
two representations with commuting images. -/
def tensorMap (hc : ∀ x y, Commute (π x) (π' y)) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] A :=
  Algebra.TensorProduct.lift (π.comp (Uq.otherEquiv C q).toAlgHom)
    (π'.comp (Uq.otherEquiv C q).toAlgHom) fun _ _ => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      exact hc _ _

/-- **The quasi-R-matrix of a simple root.**  Let `π`, `π'` be representations of a quantum group
with commuting images.  If the parameter is not a root of unity and `π (E_i ^ M)` vanishes, the
official series for the simple root `α_i` has the sum `simpleQuasiR i π π' M`, in every topology. -/
theorem quasiRFactor_eq_simpleQuasiR [DecidableEq I] [TopologicalSpace A]
    (hc : ∀ x y, Commute (π x) (π' y)) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) {M : ℕ}
    (hM : π (Canon.QuantumGroup.E i ^ M) = 0) :
    Published3.QuantumGroup.quasiRFactor q C [i] 0 (tensorMap hc) =
      Canon.QuantumGroup.simpleQuasiR i π π' M := by
  have hφ (n : ℕ) : tensorMap hc (Uq.posRootVector k q C [i] 0 ⊗ₜ Uq.negRootVector k q C [i] 0) ^ n
      = π (Canon.QuantumGroup.E i ^ n) * π' (Canon.QuantumGroup.F i ^ n) := by
    rw [show Uq.posRootVector k q C [i] 0 = Uq.E k q _ i from QuantumGroup.rootVectorE_cons_zero ..,
      show Uq.negRootVector k q C [i] 0 = Uq.F k q _ i from QuantumGroup.rootVectorF_cons_zero ..]
    simp [tensorMap, (hc _ _).mul_pow]
  refine (tsum_eq_sum (s := Finset.range M) fun n hn => ?_).trans
    (Finset.sum_congr rfl fun n _ => ?_)
  · have h0 : π (Canon.QuantumGroup.E i ^ n) = 0 := by
      rw [map_pow] at hM ⊢
      exact pow_eq_zero_of_le (by simpa using hn) hM
    rw [smul_pow, hφ, h0, zero_mul, smul_zero, mul_zero]
  · have h1 : QuantumGroup.qFactorial (q ^ C.d i) n ≠ 0 :=
      QuantumGroup.KBinomial.qFactorial_ne_zero (fun m hm => by
        rw [← pow_mul]
        exact hq _ (mul_pos (C.d_pos i) (Nat.pos_of_ne_zero hm))) n
    have h2 : (((q ^ C.d i) ^ 2)⁻¹ : kˣ) = (q ^ C.d i) ^ (-2 : ℤ) := by
      rw [zpow_neg]
      rfl
    have h3 (a : k) (ha : a ≠ 0) : Ring.inverse (algebraMap k A a) = algebraMap k A a⁻¹ :=
      Ring.inverse_unit (Units.map (algebraMap k A).toMonoidHom (Units.mk0 a ha))
    rw [quasiRCoefficient_eq_thetaCoeff, Crystal.thetaCoeff, QuantumGroup.CartanDatum.toOther_d]
    rw [QuantumGroup.qFactorial_eq_pow_choose_mul_prod] at h1 ⊢
    have h4 := right_ne_zero_of_mul h1
    rw [show q ^ C.d ([i].get 0) = q ^ C.d i from rfl, h2, h3 _ h4, ← Algebra.smul_def, smul_pow,
      smul_smul, hφ, ← div_eq_mul_inv, mul_div_mul_left _ _ (left_ne_zero_of_mul h1),
      div_eq_inv_mul]

end Published3.Links.SimpleQuasiR

end
