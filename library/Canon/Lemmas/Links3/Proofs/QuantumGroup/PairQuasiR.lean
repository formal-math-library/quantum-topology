import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.Links3.Proofs.QuantumGroup.SimpleQuasiR
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.QuasiROperator

/-!
# The factors of the quasi-R-matrix on a pair of integral representations

A proof in the library takes the finite sum `Canon.RepQFd.quasiRFactor hd V W w N r` of operators on
a pair of integral representations, for each position `r` of a word `w`.  The official factor
`Published3.QuantumGroup.quasiRFactor` is a series in any topological algebra with an algebra map
out of the tensor square of the quantum group.  The two agree when the root vectors are nilpotent of
order `N`.

## Main results

* `Published3.Links.PairQuasiR.quasiRFactor_eq_sum`: the official factor in a pair of commuting
  representations.
* `Published3.Links.PairQuasiR.quasiRFactor_eq`: the factor on a pair of integral representations.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open QuantumGroup (CartanDatum Uq)
open scoped TensorProduct LaurentPolynomial

namespace Published3.Links.PairQuasiR

section Algebra

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {A : Type*} [Ring A]
  [Algebra k A] {π π' : Canon.QuantumGroup C.toOther.rootLattice q →ₐ[k] A}

/-- **The factor of a position of a word.**  Let `π`, `π'` be representations of a quantum group
with commuting images.  If the parameter is not a root of unity and the power `N` of the root vector
`E_r` is zero in `π`, the official series is a finite sum, in every topology. -/
theorem quasiRFactor_eq_sum [DecidableEq I] [TopologicalSpace A]
    (hc : ∀ x y, Commute (π x) (π' y)) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (w : List I)
    (r : Fin w.length) {N : ℕ}
    (hN : π (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r ^ N) = 0) :
    Published3.QuantumGroup.quasiRFactor q C w r (SimpleQuasiR.tensorMap hc) =
      ∑ n ∈ Finset.range N, Canon.QuantumGroup.quasiRCoefficient (q ^ C.d (w.get r)) n •
        (π (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r ^ n) *
          π' (Canon.QuantumGroup.rootVectorF C.toOther.rootLattice q w r ^ n)) := by
  have hφ (n : ℕ) : SimpleQuasiR.tensorMap hc
      (Uq.posRootVector k q C w r ⊗ₜ Uq.negRootVector k q C w r) ^ n =
        π (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r ^ n) *
          π' (Canon.QuantumGroup.rootVectorF C.toOther.rootLattice q w r ^ n) := by
    rw [← RootVector.otherEquiv_posRootVector, ← RootVector.otherEquiv_negRootVector]
    simp [SimpleQuasiR.tensorMap, (hc _ _).mul_pow]
  refine (tsum_eq_sum (s := Finset.range N) fun n hn => ?_).trans
    (Finset.sum_congr rfl fun n _ => ?_)
  · have h0 : π (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r ^ n) = 0 := by
      rw [map_pow] at hN ⊢
      exact pow_eq_zero_of_le (by simpa using hn) hN
    rw [smul_pow, hφ, h0, zero_mul, smul_zero, mul_zero]
  · have h1 : QuantumGroup.qFactorial (q ^ C.d (w.get r)) n ≠ 0 :=
      QuantumGroup.KBinomial.qFactorial_ne_zero (fun m hm => by
        rw [← pow_mul]
        exact hq _ (mul_pos (C.d_pos _) (Nat.pos_of_ne_zero hm))) n
    have h2 : (((q ^ C.d (w.get r)) ^ 2)⁻¹ : kˣ) = (q ^ C.d (w.get r)) ^ (-2 : ℤ) := by
      rw [zpow_neg]
      rfl
    have h3 (a : k) (ha : a ≠ 0) : Ring.inverse (algebraMap k A a) = algebraMap k A a⁻¹ :=
      Ring.inverse_unit (Units.map (algebraMap k A).toMonoidHom (Units.mk0 a ha))
    rw [quasiRCoefficient_eq_thetaCoeff, Crystal.thetaCoeff]
    rw [QuantumGroup.qFactorial_eq_pow_choose_mul_prod] at h1 ⊢
    have h4 := right_ne_zero_of_mul h1
    rw [h2, h3 _ h4, ← Algebra.smul_def, smul_pow, smul_smul, hφ, ← div_eq_mul_inv,
      mul_div_mul_left _ _ (left_ne_zero_of_mul h1), div_eq_inv_mul]

end Algebra

open Canon.RepQFd (PairSpace pairAlgebra leftAlgHom rightAlgHom commute_leftAction_rightAction)

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X]
  {R : Canon.RootDatum C.toOther X} {d : ℕ} (hd : 0 < d) (V W : Canon.RepQFd R d)

/-- The actions on the two factors commute. -/
theorem commute_algHom :
    letI := pairAlgebra hd V W
    ∀ x y, Commute (leftAlgHom hd V W x) (rightAlgHom hd V W y) := by
  intro x y
  exact commute_leftAction_rightAction hd V W x y

/-- **The factor on a pair of integral representations.**  When the root vectors of the word are
nilpotent of order `N` on the pair, the official factor is the truncated one of the proof. -/
theorem quasiRFactor_eq [DecidableEq I]
    [TopologicalSpace (Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W))] (w : List I) {N : ℕ}
    (hN : letI := pairAlgebra hd V W
      Canon.QuantumGroup.IsRootNilpotent (leftAlgHom hd V W) (rightAlgHom hd V W) N w)
    (r : Fin w.length) :
    letI := pairAlgebra hd V W
    Published3.QuantumGroup.quasiRFactor Canon.qVar C w r
        (SimpleQuasiR.tensorMap (commute_algHom hd V W)) =
      Canon.RepQFd.quasiRFactor hd V W w N r := by
  let := pairAlgebra hd V W
  exact quasiRFactor_eq_sum _ (fun n hn => Canon.NegativeHalf.qVar_pow_ne_one n hn) w r (hN r).1

end Published3.Links.PairQuasiR

end
