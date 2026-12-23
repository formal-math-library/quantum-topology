import Canon.Bridge.Proofs.QuantumGroup.Formal.RMatrix
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorExponential
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The universal R-matrix of the quantum group over formal power series

The element `D Θ⁻¹` of a reduced word of the longest element is formed in
`Canon.FormalQuantumGroup.TensorPower`, a quotient of the series over the tensor square of a free
algebra.  For a Cartan datum this algebra is the completed tensor square of the official quantum
group at `q = e^{ℏ / 2}`, and there the element is the official universal R-matrix.

## Main definitions and results

* `Published3.Links.FormalQuantumGroup.uhSquare`: the completed tensor square.
* `uhSquare_diagonalPart`, `uhSquare_quasiRMatrixOp`: the Cartan part and the quasi-R-matrix.
* `uhSquare_universalRMatrix`: the universal R-matrix.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

open scoped TensorProduct

section Square

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Isomorphic algebras have isomorphic completed tensor squares. -/
def squareCongr {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
    (e : A ≃ₐ[k⟦X⟧] B) : Hadic.completedTensor k A A ≃ₐ[k⟦X⟧] Hadic.completedTensor k B B :=
  AlgEquiv.ofAlgHom (Hadic.completedTensorMap k e.toAlgHom e.toAlgHom)
    (Hadic.completedTensorMap k e.symm.toAlgHom e.symm.toAlgHom)
    (Hadic.completedTensor_algHom_ext k
      (fun x => by simp [Hadic.inl_apply, Hadic.completedTensorMap_tmul])
      fun x => by simp [Hadic.inr_apply, Hadic.completedTensorMap_tmul])
    (Hadic.completedTensor_algHom_ext k
      (fun x => by simp [Hadic.inl_apply, Hadic.completedTensorMap_tmul])
      fun x => by simp [Hadic.inr_apply, Hadic.completedTensorMap_tmul])

variable {C : CartanDatum I} {d : I → kˣ}

/-- **The completed tensor square.**  The completed tensor square of the official quantum group at
`q = e^{ℏ / 2}` is the second completed tensor power. -/
def uhSquare (hd : ∀ i, (d i : k) = C.d i) :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) ≃ₐ[k⟦X⟧]
      TensorPower C.toOther.a d 2 :=
  (squareCongr (equiv C d hd).symm).trans (square C.toOther.a d)

/-- The value on the tensor product of two elements. -/
theorem uhSquare_tmul (hd : ∀ i, (d i : k) = C.d i)
    (x y : Canon.FormalQuantumGroup C.toOther.a d) :
    uhSquare hd (Hadic.tmul k (equiv C d hd x) (equiv C d hd y)) =
      tensorLeg C.toOther.a d 0 x * tensorLeg C.toOther.a d 1 y := by
  refine (congrArg (square C.toOther.a d) (Hadic.completedTensorMap_tmul k _ _ _ _)).trans ?_
  refine (square_tmul _ _).trans ?_
  simp

end Square

section RMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- The inverse of the Gram matrix of the coroots has the entries `d_i c_ij d_j`. -/
theorem gramMatrix_inv_apply (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (i j : I) :
    (gramMatrix C.toOther.a d)⁻¹ i j =
      algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j) := by
  have := algebraRat.charZero k
  obtain rfl : d = Bridge.UhFormal.scaling k C := funext fun i => Units.ext (hd i)
  rw [Bridge.UhFormal.gramMatrix_inv hC, Matrix.of_apply]

omit [Fintype I] [DecidableEq I] in
/-- The class of `H_i ⊗ H_j`. -/
theorem relConst_cartanPair (i j : I) : relConst d C.toOther.a (cartanPair (k := k) i j) =
    tensorLeg C.toOther.a d 0 (H C.toOther.a d i) *
      tensorLeg C.toOther.a d 1 (H C.toOther.a d j) := by
  rw [cartanPair, map_mul, relConst_single, relConst_single]
  rfl

/-- **The Cartan part `D`.** -/
theorem uhSquare_diagonalPart (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) :
    uhSquare hd (UhB.diagonalPart k C (halfParameter k) hC :
        (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) =
      tensorMk C.toOther.a d (cartanFactor (gramMatrix C.toOther.a d)⁻¹) := by
  set Y : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
    ∑ i, ∑ j, (PowerSeries.C (algebraMap ℚ k
      (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        Hadic.tmul k (UhB.H k C (halfParameter k) i) (UhB.H k C (halfParameter k) j)
  set y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) •
    ∑ i, ∑ j, (gramMatrix C.toOther.a d)⁻¹ i j • cartanPair i j
  have hy : uhSquare hd (halfParameter k • Y) = relConst d C.toOther.a y := by
    simp only [y, Y, map_smul, map_sum]
    refine (algebraMap_smul k⟦X⟧ (algebraMap ℚ k (1 / 2)) _).trans ?_
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [gramMatrix_inv_apply hd hC, relConst_cartanPair, ← equiv_H hd, ← equiv_H hd,
      uhSquare_tmul]
    exact algebraMap_smul k⟦X⟧ (algebraMap ℚ k _) _
  change uhSquare hd (Hadic.exp k ((X * halfParameter k : k⟦X⟧) • Y)) = _
  rw [mul_smul]
  refine (Hadic.map_exp_smul k (uhSquare hd).toAlgHom (halfParameter k • Y)).trans ?_
  change Hadic.exp k ((X : k⟦X⟧) • uhSquare hd (halfParameter k • Y)) = _
  rw [hy]
  refine Hadic.tsum_eq_of_hasSum k ?_
  change Canon.HasAdicSum (X : k⟦X⟧) _ _
  convert hasAdicSum_tensorMk_expSeries (a := C.toOther.a) (d := d) y using 1
  · funext m
    rw [smul_pow]
    exact (smul_comm _ _ _).trans (congrArg _ (algebraMap_smul k⟦X⟧ (algebraMap ℚ k _) _))
  · rfl

/-- A term of the quasi-R-matrix. -/
theorem uhSquare_quasiRTerm (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (n : Fin w.length → ℕ) :
    uhSquare hd (UhB.quasiRMatrixOp.term k C (halfParameter k) w n) =
      tensorMk C.toOther.a d (quasiRTerm C.toOther.a d w n) := by
  have hF : ∀ r : Fin w.length,
      ((-1) ^ n r * (((UhB.q k (halfParameter k) ^ C.d (w.get r)) ^
          (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        dividedPowerB (UhB.q k (halfParameter k) ^ C.d (w.get r))
          (UhB.negRootVector k C (halfParameter k) w r) (n r) =
      equiv C d hd (((-1) ^ n r * ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) :
          k⟦X⟧ˣ) : k⟦X⟧) * invFactorial d (w.get r) (n r)) •
        rootVectorF C.toOther.a d w r ^ n r) := fun r => by
    rw [map_smul, map_pow, equiv_rootVectorF hd hC, invFactorial, otherQFactorial_eq, ← q_eq hd,
      dividedPowerB, smul_smul]
  have hE : ∀ r : Fin w.length,
      ((((UhB.q k (halfParameter k) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (halfParameter k) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
            UhB.posRootVector k C (halfParameter k) w r ^ n r =
      equiv C d hd ((((q d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r •
        rootVectorE C.toOther.a d w r ^ n r) := fun r => by
    rw [map_smul, map_pow, equiv_rootVectorE hd hC, ← q_eq hd]
  have hs : ∀ (f : Fin w.length → k⟦X⟧)
      (v : Fin w.length → Canon.FormalQuantumGroup C.toOther.a d),
      (List.ofFn fun r => equiv C d hd (f r • v r)).reverse.prod =
        equiv C d hd ((∏ r, f r) • (List.ofFn v).reverse.prod) := fun f v => by
    rw [← prod_reverse_ofFn_smul, map_list_prod, List.map_reverse, List.map_ofFn]
    rfl
  have hv : ∀ v : Fin w.length → PowerSeries (Free I k),
      (List.ofFn fun r => mk C.toOther.a d (v r) ^ n r).reverse.prod =
        mk C.toOther.a d (List.ofFn fun r => v r ^ n r).reverse.prod := fun v => by
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  rw [UhB.quasiRMatrixOp.term]
  simp only [hF, hE, hs, uhSquare_tmul]
  rw [map_smul, map_smul, smul_mul_smul_comm, ← Finset.prod_mul_distrib]
  simp only [Canon.FormalQuantumGroup.rootVectorF, Canon.FormalQuantumGroup.rootVectorE]
  rw [hv, hv, tensorLeg_mk, tensorLeg_mk, ← map_mul, smul_tensorMk]
  rfl

omit [Fintype I] in
/-- The quasi-R-matrix is the sum of its terms. -/
theorem hasSum_quasiRMatrix {w : List I} (hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ),
      m < ∑ r, n r → coeff m (quasiRTerm C.toOther.a d w n) = 0) :
    Hadic.HasSum k (fun n => tensorMk C.toOther.a d (quasiRTerm C.toOther.a d w n))
      (tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w)) := by
  classical
  intro K
  refine ⟨Fintype.piFinset fun _ => Finset.range K, fun G hG => ?_⟩
  obtain ⟨v, hv⟩ : (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) ^ K ∣
      quasiRMatrix C.toOther.a d w - ∑ n ∈ G, quasiRTerm C.toOther.a d w n := by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, map_sum, sub_eq_zero, quasiRMatrix, coeff_mk]
    refine Finset.sum_of_injOn (fun n r => (n r : ℕ)) (fun n _ n' _ e => ?_) (fun n _ => hG ?_)
      (fun n _ hn => ?_) fun _ _ => rfl
    · exact funext fun r => Fin.ext (congrFun e r)
    · exact Fintype.mem_piFinset.2 fun r => Finset.mem_range.2 ((n r).isLt.trans_le hm)
    · by_contra h
      refine hn ⟨fun r => ⟨n r, ?_⟩, by simp, rfl⟩
      by_contra hr
      exact h (hzero n m ((not_lt.1 hr).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))))
  refine ⟨tensorMk C.toOther.a d v, ?_⟩
  rw [← map_sum, ← map_sub, hv, X_pow_smul_tensorMk]

/-- **The quasi-R-matrix `Θ`.** -/
theorem uhSquare_quasiRMatrixOp (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I) :
    uhSquare hd (UhB.quasiRMatrixOp k C (halfParameter k) w) =
      tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w) := by
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm C.toOther.a d w n) = 0 := fun n m hm => by
    obtain ⟨c, hc⟩ := exists_quasiRTerm_eq (D := C.toOther) (d := d) n
    rw [hc, coeff_scalarSeries_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  have hsum : Hadic.HasSum k
      (fun n => uhSquare hd (UhB.quasiRMatrixOp.term k C (halfParameter k) w n))
      (tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w)) := by
    simp only [uhSquare_quasiRTerm hd hC]
    exact hasSum_quasiRMatrix hzero
  rw [← (uhSquare hd).apply_symm_apply (tensorMk _ _ _)]
  refine congrArg (uhSquare hd) (Hadic.tsum_eq_of_hasSum k ?_)
  simpa using hsum.map k (uhSquare hd).symm.toLinearMap

/-- **The universal R-matrix.**  The element `D Θ⁻¹` of a reduced word of the longest element is
the official universal R-matrix of the word. -/
theorem uhSquare_universalRMatrix (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    uhSquare hd (UhB.universalRMatrix k C hC w) =
      tensorMk C.toOther.a d (universalRMatrix C.toOther.a d w) := by
  have hu := isUnit_quasiRMatrix C.toOther.a d (w : List I)
  have hinv : Ring.inverse (UhB.quasiRMatrixOp k C (halfParameter k) w) =
      (uhSquare hd).symm (tensorMk C.toOther.a d
        (Ring.inverse (quasiRMatrix C.toOther.a d w))) := by
    refine Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_ <;> refine (uhSquare hd).injective ?_ <;>
      rw [map_mul, map_one, AlgEquiv.apply_symm_apply, uhSquare_quasiRMatrixOp hd hC, ← map_mul]
    · rw [Ring.mul_inverse_cancel _ hu, map_one]
    · rw [Ring.inverse_mul_cancel _ hu, map_one]
  change uhSquare hd (_ * Ring.inverse (UhB.quasiRMatrixOp k C (halfParameter k) w)) = _
  rw [hinv, map_mul, uhSquare_diagonalPart hd hC, AlgEquiv.apply_symm_apply, ← map_mul]
  rfl

end RMatrix

end Published3.Links.FormalQuantumGroup
