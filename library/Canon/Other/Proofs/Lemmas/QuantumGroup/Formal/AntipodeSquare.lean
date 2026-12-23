import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots

/-!
# The square of the antipode

In finite type the square of the antipode of `U_ℏ` is conjugation by the balanced element
`g = K_{-2ρ}`.

## Main statements

* `Canon.FormalQuantumGroup.mk_antipode_antipode`: `S² = Ad g`.
-/

open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

section Squared


variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ) {a : I → I → ℤ}

/-- The exponential of a combination of the `H j` passes an eigenvector of their commutators. -/
theorem oneLegClass_expSeries_mul_gen {x y : Free I k} {c : k}
    (h : symClass d a (0 : Fin 1) x * symClass d a 0 y =
      symClass d a 0 y * symClass d a 0 x + c • symClass d a 0 y) :
    oneLegClass d (a := a) (expSeries (k := k) x) * symClass d a 0 y =
      ((QuantumGroup.formalExp c : (PowerSeries k)ˣ) : PowerSeries k) •
        (symClass d a 0 y * oneLegClass d (expSeries (k := k) x)) := by
  have e : oneLegClass d (a := a) (expSeries (k := k) x) =
      tensorMk a d (expSeries (k := k) (inLeg (0 : Fin 1) x)) :=
    congrArg (tensorMk a d) (mapAlgHom_expSeries_apply _ x)
  rw [e, AlgHom.comp_apply, ← tensorMk_C, ← map_mul, ← map_mul, smul_tensorMk]
  refine tensorMk_congr d a ?_
  rw [map_mul, map_mul, map_mul, mapAlgHom_scalarSeries, mapAlgHom_expSeries_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe]
  exact expSeries_mul_C h

variable [Fintype I]

/-- `S² = Ad g` on the symbols for `g = exp (ℏ ∑ c_j H_j)` with `∑ c_j a_ji = -d_i`. -/
theorem oneLegClass_antipode_antipode (hdiag : ∀ i, a i i = 2) (c : I → k)
    (hc : ∀ i, ∑ j, c j * (a j i : k) = -(d i : k)) (x : Free I k) :
    oneLegClass d (a := a)
        (antipodeSeries d (antipodeSeries d (PowerSeries.C x)).unop).unop =
      oneLegClass d (expSeries (k := k) (∑ j, c j • freeH j)) *
        oneLegClass d (PowerSeries.C x) *
        oneLegClass d (expSeries (k := k) (-∑ j, c j • freeH j)) := by
  set X : Free I k := ∑ j, c j • freeH j with hX
  have hinv : oneLegClass d (a := a) (expSeries (k := k) X) *
      oneLegClass d (expSeries (k := k) (-X)) = 1 := by
    rw [← map_mul, expSeries_mul_neg, map_one]
  have hinv' : oneLegClass d (a := a) (expSeries (k := k) (-X)) *
      oneLegClass d (expSeries (k := k) X) = 1 := by
    rw [← map_mul, expSeries_neg_mul, map_one]
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    have e : PowerSeries.C (algebraMap k (Free I k) r) =
        algebraMap k (PowerSeries (Free I k)) r := (PowerSeries.algebraMap_apply (r := r)).symm
    rw [e, AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op, AlgHom.commutes,
      MulOpposite.algebraMap_apply, unop_op]
    have hr : Commute (oneLegClass d (a := a) (expSeries (k := k) X))
        (oneLegClass d (algebraMap k (PowerSeries (Free I k)) r)) :=
      (Algebra.commute_algebraMap_right r _).map _
    rw [hr.eq, mul_assoc, hinv, mul_one]
  | add x y hx hy => simp only [map_add, unop_add, hx, hy, mul_add, add_mul]
  | mul x y hx hy =>
    simp only [map_mul, unop_mul]
    rw [hx, hy]
    simp only [mul_assoc]
    rw [← mul_assoc (oneLegClass d (expSeries (k := k) (-X)))
      (oneLegClass d (expSeries (k := k) X)),
      hinv', one_mul]
  | grade1 g =>
    rcases g with i | i | i
    · change oneLegClass d
          (antipodeSeries d (antipodeSeries d (PowerSeries.C (freeH i))).unop).unop
        = _ * oneLegClass d (PowerSeries.C (freeH i)) * _
      have hcomm : Commute (oneLegClass d (a := a) (expSeries (k := k) X))
          (symClass d a 0 (freeH i)) := by
        have h0 : Commute (symClass d a (0 : Fin 1) X) (symClass d a 0 (freeH i)) := by
          rw [hX, map_sum]
          exact Commute.sum_left _ _ _ fun j _ ↦ by
            rw [map_smul]; exact (commute_symClass_H d a 0 0 j i).smul_left _
        have := oneLegClass_expSeries_mul_gen d (c := (0 : k)) (by
          rw [h0.eq, zero_smul, add_zero])
        simpa [QuantumGroup.formalExp, Commute, SemiconjBy] using this
      rw [antipodeSeries_H, map_neg, unop_neg, antipodeSeries_H, neg_neg, oneLegClass_C,
        hcomm.eq, mul_assoc, hinv, mul_one]
    · change oneLegClass d
          (antipodeSeries d (antipodeSeries d (PowerSeries.C (freeE i))).unop).unop
        = _ * oneLegClass d (PowerSeries.C (freeE i)) * _
      have hgen : symClass d a (0 : Fin 1) X * symClass d a 0 (freeE i) =
          symClass d a 0 (freeE i) * symClass d a 0 X +
            (-(d i : k)) • symClass d a 0 (freeE i) := by
        simp only [hX, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, symClass_H_mul_E, smul_add, Finset.sum_add_distrib, smul_smul,
          ← Finset.sum_smul, hc]
      rw [antipodeSeries_E, map_neg, map_mul, unop_neg, unop_mul, antipodeSeries_E,
        (antipodeSeries_kSeries d i).2, neg_mul, neg_neg, map_mul, map_mul, oneLegClass_C,
        oneLegClass_kSeries, oneLegClass_kSeries, expClass'_mul_E, hdiag,
        oneLegClass_expSeries_mul_gen d hgen, smul_mul_assoc, smul_mul_assoc,
        mul_assoc _ _ (oneLegClass d (expSeries (k := k) (-X))), hinv, mul_one]
      have hKK : expClass d a (0 : Fin 1) i (-freeH i) * expClass d a 0 i (freeH i) = 1 := by
        rw [← map_mul, kSeries, kSeries, map_neg, smul_neg, expSeries_neg_mul, map_one]
      rw [mul_assoc, hKK, mul_one, q, QuantumGroup.formalExp_zpow]
      congr 3
      simp only [half, Int.cast_neg, Int.cast_ofNat]
      rw [show (2 : k) = algebraMap ℚ k 2 by rw [map_ofNat], neg_mul, ← mul_assoc, ← map_mul]
      norm_num
    · change oneLegClass d
          (antipodeSeries d (antipodeSeries d (PowerSeries.C (freeF i))).unop).unop
        = _ * oneLegClass d (PowerSeries.C (freeF i)) * _
      have hgen : symClass d a (0 : Fin 1) X * symClass d a 0 (freeF i) =
          symClass d a 0 (freeF i) * symClass d a 0 X + (d i : k) • symClass d a 0 (freeF i) := by
        simp only [hX, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, symClass_H_mul_F, smul_add, Finset.sum_add_distrib, smul_smul,
          mul_neg, ← Finset.sum_smul, Finset.sum_neg_distrib, hc, neg_neg]
      rw [antipodeSeries_F, map_neg, map_mul, unop_neg, unop_mul, antipodeSeries_F,
        (antipodeSeries_kSeries d i).1, mul_neg, neg_neg, map_mul, map_mul, oneLegClass_C,
        oneLegClass_kSeries, oneLegClass_kSeries, ← mul_assoc, expClass'_mul_F, hdiag,
        oneLegClass_expSeries_mul_gen d hgen, smul_mul_assoc, smul_mul_assoc,
        mul_assoc _ _ (oneLegClass d (expSeries (k := k) (-X))), hinv, mul_one]
      have hKK : expClass d a (0 : Fin 1) i (-freeH i) * expClass d a 0 i (freeH i) = 1 := by
        rw [← map_mul, kSeries, kSeries, map_neg, smul_neg, expSeries_neg_mul, map_one]
      rw [mul_assoc, hKK, mul_one, q, QuantumGroup.formalExp_zpow]
      congr 3
      simp only [half, Int.cast_ofNat]
      rw [show (2 : k) = algebraMap ℚ k 2 by rw [map_ofNat], ← mul_assoc, ← map_mul]
      norm_num

/-- In finite type `S² = Ad g` on `U_ℏ` for the balanced element `g = K_{-2ρ}`. -/
theorem mk_antipode_antipode [DecidableEq I] (D : CartanDatum I) (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsLongestWord w) (hsym : ∀ i j, (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k))
    (x : Free I k) :
    mk D.a d (antipodeSeries d (antipodeSeries d (PowerSeries.C x)).unop).unop =
      mk D.a d (balancedSeries D d w 1 * PowerSeries.C x * balancedSeries D d w (-1)) := by
  set n : I → ℤ := fun j ↦ ∑ r : Fin w.length, D.wordRoot w r j with hn
  have hsum : ∑ r : Fin w.length, D.wordRoot w r = D.twoRho := by
    rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
      show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot w) from
        Finset.coe_injective (by simp [hw.range_wordRoot hD]),
      Finset.sum_image fun r _ r' _ h ↦ hw.1.wordRoot_injective hD h]
  have h2 : ∀ i, ∑ j, n j * D.a i j = 2 := fun i ↦ by
    rw [← hD.coroot_twoRho i, ← hsum]
    simp [CartanDatum.rootLattice, hn, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Finset.sum_mul]
    exact Finset.sum_comm
  have hc : ∀ i, ∑ j, ((-n j : ℤ) : k) * half d j * (D.a j i : k) = -(d i : k) := fun i ↦ by
    calc _ = ∑ j, -(half d i) * ((n j * D.a i j : ℤ) : k) := Finset.sum_congr rfl fun j _ ↦ by
          simp only [half]; push_cast
          linear_combination (-(n j : k) * algebraMap ℚ k (1 / 2)) * hsym j i
      _ = -(half d i) * (2 : k) := by
          rw [← Finset.mul_sum, ← Int.cast_sum, h2]; norm_num
      _ = _ := by
          rw [show (2 : k) = algebraMap ℚ k 2 by rw [map_ofNat], half, neg_mul, mul_right_comm,
            ← map_mul]
          norm_num
  refine mk_eq_mk_iff.2 (sub_mem_definingIdeal_of_oneLegClass ?_)
  rw [map_mul, map_mul, oneLegClass_antipode_antipode d D.a_self _ hc]
  simp [balancedSeries, hn, neg_smul, Finset.sum_neg_distrib]

end Squared

end Canon.FormalQuantumGroup

end
