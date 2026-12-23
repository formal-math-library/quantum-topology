import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRMatrix
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TransportedRMatrix
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula
import Canon.QuantumGroup.UhMultiplicativeRMatrix

/-!
# The Drinfeld–Jimbo R-matrix of the quantum group over formal power series

The R-matrix of the proofs is the product `R̃ D` of the `q`-exponentials of the root vectors and of
the Cartan part, for the comultiplication `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`.  The official one is
`D R̃`, for `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`.  For a Cartan datum of finite type, conjugation by `D`
takes the first pair to the second.

## Main definitions and results

* `cartanConj`: the conjugation `z ↦ D⁻¹ z D` of the official completed tensor square.
* `uhSquare_cartanConj_drinfeldJimboComul`: it takes the official comultiplication to that of the
  proofs.
* `uhSquare_cartanConj_multiplicativeRMatrix`: it takes the official R-matrix of a word to that of
  the proofs.
-/

noncomputable section

namespace Published3.Links.CartanConjugation

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter diagonalPart)
open Published3.Links.FormalQuantumGroup

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- The class of `K_i⁻¹` goes to `K_i⁻¹`. -/
theorem equiv_kSeries_neg (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (mk C.toOther.a d (kSeries d i (-freeH i))) =
      ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [← equiv_kSeries hd, ← map_mul, ← map_mul, kSeries, kSeries, smul_neg, expSeries_mul_neg,
    map_one, map_one]

/-- The value on the first tensor factor. -/
theorem uhSquare_tmul_one (hd : ∀ i, (d i : k) = C.d i)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    uhSquare hd (Hadic.tmul k (equiv C d hd x) 1) = tensorLeg C.toOther.a d 0 x := by
  simpa using uhSquare_tmul hd x 1

/-- The value on the second tensor factor. -/
theorem uhSquare_one_tmul (hd : ∀ i, (d i : k) = C.d i)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    uhSquare hd (Hadic.tmul k 1 (equiv C d hd x)) = tensorLeg C.toOther.a d 1 x := by
  simpa using uhSquare_tmul hd 1 x

/-- The exchange of the two tensor factors is that of the two legs. -/
theorem uhSquare_completedTensorComm (hd : ∀ i, (d i : k) = C.d i)
    (z : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :
    uhSquare hd (Hadic.completedTensorComm k _ _ z) =
      tensorPlace ⟨![(1 : Fin 2), 0], by decide⟩ (uhSquare hd z) :=
  DFunLike.congr_fun (f := (uhSquare hd).toAlgHom.comp (Hadic.completedTensorComm k _ _))
    (g := (tensorPlace ⟨![(1 : Fin 2), 0], by decide⟩).comp (uhSquare hd).toAlgHom)
    (Hadic.completedTensor_algHom_ext k
      (fun x => by
        obtain ⟨x, rfl⟩ := (equiv C d hd).surjective x
        refine (congrArg (uhSquare hd) (Hadic.completedTensorComm_tmul k _ _)).trans ?_
        refine (uhSquare_one_tmul hd x).trans (Eq.symm ?_)
        exact (congrArg (tensorPlace _) (uhSquare_tmul_one hd x)).trans
          (tensorPlace_tensorLeg _ _ _))
      fun x => by
        obtain ⟨x, rfl⟩ := (equiv C d hd).surjective x
        refine (congrArg (uhSquare hd) (Hadic.completedTensorComm_tmul k _ _)).trans ?_
        refine (uhSquare_tmul_one hd x).trans (Eq.symm ?_)
        exact (congrArg (tensorPlace _) (uhSquare_one_tmul hd x)).trans
          (tensorPlace_tensorLeg _ _ _)) z

variable [Fintype I] [DecidableEq I]

section Conj

variable (t : k⟦X⟧) (hC : C.IsFiniteType)

/-- Conjugation by the inverse of the Cartan part. -/
def cartanConj : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  MulSemiringAction.toAlgHom k⟦X⟧ _ (ConjAct.toConjAct (diagonalPart k C t hC)⁻¹)

/-- The conjugation as a product. -/
theorem cartanConj_apply (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    cartanConj t hC z = (diagonalPart k C t hC)⁻¹.val * z * (diagonalPart k C t hC).val :=
  rfl

/-- A relation with the inverse of the Cartan part, as a conjugation. -/
theorem cartanConj_eq {y z : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (h : UhB.rMatrix.cartan k C t (-t) * y = z * UhB.rMatrix.cartan k C t (-t)) :
    cartanConj t hC y = z := by
  refine (congrArg (· * (diagonalPart k C t hC).val) h).trans ?_
  rw [mul_assoc]
  exact (congrArg (z * ·) (diagonalPart k C t hC).inv_mul).trans (mul_one z)

/-- The official comultiplication of `E_i`, conjugated. -/
theorem cartanConj_drinfeldJimboComul_E (i : I) :
    cartanConj t hC (UhB.drinfeldJimboComul k C t (UhB.E k C t i)) =
      Hadic.tmul k (UhB.E k C t i) 1 +
        Hadic.tmul k (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (UhB.E k C t i) := by
  refine cartanConj_eq t hC ?_
  have h := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
    (UhB.cartan_mul_comul_E k t hC.isUnit_det_pairing i)
  rw [map_mul, map_mul, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul,
    UhB.completedTensorComm_cartan, ← AlgHom.comp_apply, ← UhB.drinfeldJimboComul_eq] at h
  rw [h, add_comm]

/-- The official comultiplication of `F_i`, conjugated. -/
theorem cartanConj_drinfeldJimboComul_F (i : I) :
    cartanConj t hC (UhB.drinfeldJimboComul k C t (UhB.F k C t i)) =
      Hadic.tmul k (UhB.F k C t i) (UhB.K k C t i : UhB k C t) +
        Hadic.tmul k 1 (UhB.F k C t i) := by
  refine cartanConj_eq t hC ?_
  have h := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
    (UhB.cartan_mul_comul_F k t hC.isUnit_det_pairing i)
  rw [map_mul, map_mul, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul,
    UhB.completedTensorComm_cartan, ← AlgHom.comp_apply, ← UhB.drinfeldJimboComul_eq] at h
  rw [h, add_comm]

/-- The official comultiplication of `H_i`, conjugated. -/
theorem cartanConj_drinfeldJimboComul_H (i : I) :
    cartanConj t hC (UhB.drinfeldJimboComul k C t (UhB.H k C t i)) =
      Hadic.tmul k (UhB.H k C t i) 1 + Hadic.tmul k 1 (UhB.H k C t i) := by
  refine cartanConj_eq t hC ?_
  rw [UhB.drinfeldJimboComul, UhB.lift_H]
  exact ((UhB.cartan_commute_tmul_H_one k C t (-t) i).add_right
    (UhB.cartan_commute_tmul_one_H k C t (-t) i)).eq

end Conj

/-- The comultiplication of the proofs on a symbol. -/
theorem uhSquare_cartanConj_symbol (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType)
    (x : I ⊕ I ⊕ I) :
    uhSquare hd (cartanConj (halfParameter k) hC (UhB.drinfeldJimboComul k C (halfParameter k)
        (equiv C d hd (mk C.toOther.a d (PowerSeries.C (FreeAlgebra.ι k x)))))) =
      tensorMk C.toOther.a d (drinfeldJimboComul d (FreeAlgebra.ι k x)) := by
  rw [drinfeldJimboComul, FreeAlgebra.lift_ι_apply]
  rcases x with i | i | i
  · change uhSquare hd (cartanConj _ hC (UhB.drinfeldJimboComul k C _
      (equiv C d hd (H C.toOther.a d i)))) = _
    rw [equiv_H, cartanConj_drinfeldJimboComul_H, map_add, ← equiv_H hd,
      uhSquare_tmul_one, uhSquare_one_tmul]
    simp only [Sum.elim_inl, map_add, ← tensorLeg_mk]
    rfl
  · change uhSquare hd (cartanConj _ hC (UhB.drinfeldJimboComul k C _
      (equiv C d hd (E C.toOther.a d i)))) = _
    rw [equiv_E, cartanConj_drinfeldJimboComul_E, map_add, ← equiv_E hd, ← equiv_kSeries_neg hd,
      uhSquare_tmul_one, uhSquare_tmul]
    simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_mul, ← tensorLeg_mk]
    rfl
  · change uhSquare hd (cartanConj _ hC (UhB.drinfeldJimboComul k C _
      (equiv C d hd (F C.toOther.a d i)))) = _
    rw [equiv_F, cartanConj_drinfeldJimboComul_F, map_add, ← equiv_F hd, ← equiv_kSeries hd,
      uhSquare_one_tmul, uhSquare_tmul]
    simp only [Sum.elim_inr, map_add, map_mul, ← tensorLeg_mk]
    rfl

/-- **The comultiplication.**  For a Cartan datum of finite type the comultiplication of the proofs,
on the class of a series `u` over the symbols, is `D⁻¹ Δ(u) D` for the official comultiplication `Δ`
and the Cartan part `D`. -/
theorem uhSquare_cartanConj_drinfeldJimboComul (hd : ∀ i, (d i : k) = C.d i)
    (hC : C.IsFiniteType) (u : PowerSeries (Free I k)) :
    uhSquare hd (cartanConj (halfParameter k) hC (UhB.drinfeldJimboComul k C (halfParameter k)
        (equiv C d hd (mk C.toOther.a d u)))) =
      tensorMk C.toOther.a d (Canon.HAdic.extend (drinfeldJimboComul d) u) := by
  refine DFunLike.congr_fun (Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧)
    (((uhSquare hd).toAlgHom.comp ((cartanConj (halfParameter k) hC).comp
      ((UhB.drinfeldJimboComul k C (halfParameter k)).comp
        (equiv C d hd).toAlgHom))).toRingHom.comp (mk C.toOther.a d).toRingHom)
    ((tensorMk C.toOther.a d).toRingHom.comp
      (Canon.HAdic.extend (drinfeldJimboComul d)).toRingHom) ?_ ?_ fun x => ?_) u
  · simp [mk_X]
  · simp [tensorMk_X, Canon.HAdic.extend_X]
  · induction x using FreeAlgebra.induction with
    | grade0 c =>
      have h : mk C.toOther.a d (PowerSeries.C (algebraMap k (Free I k) c)) =
          algebraMap k⟦X⟧ (Canon.FormalQuantumGroup C.toOther.a d) (PowerSeries.C c) := by
        change _ = mk C.toOther.a d (scalarSeries (PowerSeries.C c))
        rw [scalarSeries, PowerSeries.map_C]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Canon.HAdic.extend_apply_C, h, AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply k k⟦X⟧ (TensorPower C.toOther.a d 2) c).symm
    | grade1 x =>
      refine (uhSquare_cartanConj_symbol hd hC x).trans ?_
      simp [Canon.HAdic.extend_apply_C]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-! ### The R-matrix -/

section Field

open DoubledDatum

variable {k : Type*} [Field k] [Algebra ℚ k]

/-- The official R-matrix of a word, as a series. -/
theorem uhSquare_multiplicativeRMatrix (hC : C.IsFiniteType) (w : List I) :
    uhSquare (doubledScaling_eq C k) (UhB.multiplicativeRMatrix k (doubled C) (halfParameter k)
        (isFiniteType_doubled hC) w) =
      tensorMk C.toOther.a (C.toOther.doubledScaling k) (legCartan k C.toOther 0 1 *
        rootExpProd C.toOther.a (C.toOther.doubledScaling k) w) := by
  rw [UhB.multiplicativeRMatrix, ← UhB.completedTensorComm_rMatrixOp]
  refine (uhSquare_completedTensorComm (doubledScaling_eq C k) _).trans ?_
  refine (congrArg (tensorPlace _) (uhSquare_rMatrixOp hC w)).trans ?_
  refine (tensorPlace_tensorMk _ _).trans ?_
  exact congrArg (tensorMk _ _) (Canon.HAdic.flip_flip _)

/-- The official Cartan part, as a series. -/
theorem uhSquare_diagonalPart_doubled (hC : C.IsFiniteType) :
    uhSquare (doubledScaling_eq C k) (diagonalPart k (doubled C) (halfParameter k)
        (isFiniteType_doubled hC)).val =
      tensorMk C.toOther.a (C.toOther.doubledScaling k) (legCartan k C.toOther 0 1) := by
  have h : Canon.FormalQuantumGroup.cartanFactor (gramMatrix C.toOther.a
      (C.toOther.doubledScaling k))⁻¹ = legCartan k C.toOther (0 : Fin 2) 1 := by
    rw [← universalRMatrix_mul_quasiRMatrix _ _ [],
      universalRMatrix_doubledScaling (C.isFiniteType_toOther hC),
      transportedRMatrix_mul_quasiRMatrix]
  exact (uhSquare_diagonalPart (doubledScaling_eq C k) (isFiniteType_doubled hC)).trans
    (congrArg _ h)

/-- **The R-matrix.**  For a Cartan datum of finite type and every word, the R-matrix `R̃ D` of the
proofs, with `q_i = e^{ℏ d_i}`, is `D⁻¹ R D` for the official R-matrix `R = D R̃` of the word and
its Cartan part `D`. -/
theorem uhSquare_cartanConj_multiplicativeRMatrix (hC : C.IsFiniteType) (w : List I) :
    uhSquare (doubledScaling_eq C k) (cartanConj (halfParameter k) (isFiniteType_doubled hC)
        (UhB.multiplicativeRMatrix k (doubled C) (halfParameter k) (isFiniteType_doubled hC) w)) =
      drinfeldJimboRMatrix k C.toOther w := by
  have hF := uhSquare_diagonalPart_doubled (k := k) hC
  have hu := (diagonalPart k (doubled C) (halfParameter k) (isFiniteType_doubled hC)).isUnit.map
    (uhSquare (doubledScaling_eq C k))
  refine hu.mul_right_injective ?_
  rw [cartanConj_apply]
  refine (map_mul (uhSquare (doubledScaling_eq C k)) _ _).symm.trans ?_
  rw [mul_assoc, Units.mul_inv_cancel_left, map_mul, uhSquare_multiplicativeRMatrix hC,
    hF, drinfeldJimboRMatrix, drinfeldJimboRSeries_eq_legCartan, map_mul, map_mul]
  exact mul_assoc _ _ _

end Field

end Published3.Links.CartanConjugation
