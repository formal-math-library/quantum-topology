/-
The R-matrix of U_h(sl₂) as the braiding at s = e^{h/16}.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.RootLattice
import Canon.Lemmas.QuantumInvariant.KillingSlTwo
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding
import Canon.Lemmas.QuantumGroup.UhHopfLinkValue

/-!
# The R-matrix of `U_h(sl₂)` and the braiding of quantum `sl₂` at `e^{h/16}`

A representation of `U_h(sl₂)` by matrices of power series with `H` diagonal, whose generators
are, as matrices of Laurent series, those of a module of quantum `sl₂` at `s = e^{h/16}`, sends
the R-matrix followed by the exchange of the factors to a braiding of that module.

* `Hadic.map_qExp_mulVec_eq_self`: the `q`-exponential of a nilpotent matrix fixes its kernel.
* `QuantumInvariant.map_K_eq_of_map_H_diagonal`: the images of `K ^ n`.
* `QuantumInvariant.isBraiding_map_tensorRep_rMatrixOp`: the braiding.
-/

open PowerSeries

open scoped Kronecker

noncomputable section

namespace Hadic

variable (k : Type*) [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `q`-exponential of a nilpotent matrix, mapped to a ring, fixes the vectors that the
image of the matrix kills. -/
theorem map_qExp_mulVec_eq_self {S : Type*} [CommRing S] (f : k⟦X⟧ →+* S) (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l))
    (N : Matrix ι ι k⟦X⟧) (L : ℕ) (hN : N ^ (L + 1) = 0) (v : ι → S)
    (hv : (N.map f).mulVec v = 0) : ((qExp k p N).map f).mulVec v = v := by
  rw [qExp_eq_sum_range k p (L + 1) fun m hm => qExpTerm_eq_zero_of_pow_eq_zero k p hN hm,
    Finset.sum_range_succ', qExpTerm_eq_smul k p (hp 0), ← RingHom.mapMatrix_apply, map_add,
    map_sum, Matrix.add_mulVec, Matrix.sum_mulVec, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [qExpTerm_eq_smul k p (hp (i + 1)), RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul f),
      Matrix.smul_mulVec, ← RingHom.mapMatrix_apply, map_pow, pow_succ, ← Matrix.mulVec_mulVec,
      RingHom.mapMatrix_apply, hv, Matrix.mulVec_zero, smul_zero]

end Hadic

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

/-- The powers of `e^{h/16}` are the images of those of the series. -/
theorem map_val_q_zpow (z : ℤ) :
    HahnSeries.ofPowerSeries ℤ ℂ
        ((UhB.q ℂ (PowerSeries.C (16⁻¹ : ℂ)) ^ z : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      ((sixteenthExp ^ z : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
  rw [sixteenthExp, ← map_zpow]
  rfl

variable (C : CartanDatum (Fin 1)) {t : ℂ⟦X⟧} (i : Fin 1)
  (hu : t * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) = PowerSeries.C (16⁻¹ : ℂ))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix ι ι ℂ⟦X⟧)
  (l : ι → ℤ) (hH : Φ (UhB.H ℂ C t i) = Matrix.diagonal fun a => PowerSeries.C ((l a : ℤ) : ℂ))

include hu in
/-- The parameter of `U_h(sl₂)` at `e^{h/16}` does not vanish at `0`. -/
theorem constantCoeff_parameter_ne_zero : constantCoeff t ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff hu
  rw [map_mul, h, zero_mul, constantCoeff_C] at h1
  norm_num at h1

include hu hH in
/-- `K ^ z` acts, as a matrix of Laurent series, by the powers `s ^ (2 l z)` of `s = e^{h/16}`. -/
theorem map_K_eq_of_map_H_diagonal (z : ℤ) :
    (Φ ((UhB.K ℂ C t i ^ z : (UhB ℂ C t)ˣ) : UhB ℂ C t)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      Matrix.diagonal fun a => ((sixteenthExp ^ (2 * l a * z) : (LaurentSeries ℂ)ˣ) :
        LaurentSeries ℂ) := by
  rw [← UhB.rootK_lattice_single, UhB.map_rootK_of_map_H_diagonal ℂ C t Φ (fun a _ => l a)
      (fun j => by rw [Subsingleton.elim j i, hH]; simp), Matrix.diagonal_map (map_zero _)]
  congr 1
  funext a
  have h1 : C.weight (fun _ => l a) (Finsupp.single i z) = (C.d i : ℤ) * (l a * z) := by
    simp [CartanDatum.weight]
    ring
  have h2 : UhB.q ℂ t ^ ((C.d i : ℤ) * (l a * z)) =
      UhB.q ℂ (PowerSeries.C (16⁻¹ : ℂ)) ^ (2 * l a * z) := by
    rw [zpow_mul, zpow_natCast, ← UhB.q_half_sq, hu, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2, map_val_q_zpow]

variable
  (ρ' : Uq (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) →ₐ[LaurentSeries ℂ] Matrix ι ι (LaurentSeries ℂ))
  (hK : ∀ μ, ρ' (Uq.K (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) μ) =
    Matrix.diagonal fun a => ((sixteenthExp ^ (2 * l a * μ 0) : (LaurentSeries ℂ)ˣ) :
      LaurentSeries ℂ))

include hK in
/-- A non-zero coordinate of a weight vector has the weight of its basis vector. -/
theorem eq_of_isWeightVector {κ : Fin 1 → ℤ} {z : ι → LaurentSeries ℂ}
    (hz : IsWeightVector (typeA 1) sixteenthExp ρ' κ z) {a : ι} (ha : z a ≠ 0) : l a = κ 0 := by
  have h := congrFun (hz 0) a
  rw [hK, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have h1 := Units.ext (mul_right_cancel₀ ha h)
  rw [show ((typeA 1).d 0 : ℤ) = 1 from rfl, index_typeA_one, Finsupp.single_eq_same,
    ← zpow_mul] at h1
  have h2 := (injective_zpow_iff_not_isOfFinOrder.2 not_isOfFinOrder_sixteenthExp) h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The image of a Kronecker product is the Kronecker product of the images. -/
theorem map_ofPowerSeries_kronecker (A B : Matrix ι ι ℂ⟦X⟧) :
    (A ⊗ₖ B).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      A.map (HahnSeries.ofPowerSeries ℤ ℂ) ⊗ₖ B.map (HahnSeries.ofPowerSeries ℤ ℂ) := by
  ext p q
  simp [Matrix.kroneckerMap_apply]

include hu in
/-- The R-matrix followed by the exchange of the factors commutes with the coproducts. -/
theorem submatrix_swap_tensorRep_rMatrixOp_mul_comul (hC : C.IsFiniteType) (x : UhB ℂ C t) :
    (Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id *
        Hadic.tensorRep ℂ Φ Φ (UhB.comul ℂ C t x) =
      Hadic.tensorRep ℂ Φ Φ (UhB.comul ℂ C t x) *
        (Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id := by
  set Tm := Hadic.tensorRep ℂ Φ Φ
  set R := UhB.rMatrixOp ℂ C t hC [i]
  have h : Tm R * Tm (UhB.comul ℂ C t x) =
      Tm (Hadic.completedTensorComm ℂ (UhB ℂ C t) (UhB ℂ C t) (UhB.comul ℂ C t x)) * Tm R := by
    rw [← map_mul, ← map_mul]
    exact congrArg Tm ((UhB.isUniversalRMatrix_rMatrixOp ℂ C t hC
      (constantCoeff_parameter_ne_zero C i hu) (C.isLongestWord_singleton i)).mul_comul x)
  have hflip : Tm (Hadic.completedTensorComm ℂ (UhB ℂ C t) (UhB ℂ C t) (UhB.comul ℂ C t x)) =
      (Tm (UhB.comul ℂ C t x)).submatrix Prod.swap Prod.swap :=
    Matrix.ext fun p q => Hadic.tensorRep_completedTensorComm _ _ _ _ p q
  calc (Tm R).submatrix Prod.swap id * Tm (UhB.comul ℂ C t x)
      = (Tm R * Tm (UhB.comul ℂ C t x)).submatrix Prod.swap id := by
        rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, Matrix.submatrix_id_id]
    _ = _ := by
        rw [h, hflip, Matrix.submatrix_mul _ _ Prod.swap Prod.swap id Prod.swap_bijective,
          Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id]

include hu hH in
/-- The R-matrix followed by the exchange of the factors preserves the total weight. -/
theorem submatrix_swap_tensorRep_rMatrixOp_apply_eq_zero (hC : C.IsFiniteType) (p q : ι × ι)
    (hpq : l p.1 + l p.2 ≠ l q.1 + l q.2) :
    (Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id p q = 0 := by
  have h := submatrix_swap_tensorRep_rMatrixOp_mul_comul C i hu Φ hC (UhB.H ℂ C t i)
  rw [UhB.comul_H, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, map_one, hH,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_add] at h
  have h1 := congrFun (congrFun h p) q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h0 : (PowerSeries.C (((l q.1 + l q.2 - (l p.1 + l p.2) : ℤ)) : ℂ) : ℂ⟦X⟧) *
      (Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id p q = 0 := by
    push_cast
    simp only [map_sub, map_add]
    linear_combination h1
  exact (mul_eq_zero.1 h0).resolve_left ((map_ne_zero_iff _ PowerSeries.C_injective).2
    (Int.cast_ne_zero.2 (by omega)))

include hu hH hK in
/-- On `z ⊗ y`, with `y` killed by `E`, the R-matrix followed by the exchange of the factors is
`s ^ (κ ν)` times the exchange, `κ` and `ν` the weights. -/
theorem map_submatrix_swap_tensorRep_rMatrixOp_mulVec (hC : C.IsFiniteType) (L : ℕ)
    (hN : (Φ (UhB.F ℂ C t i) ⊗ₖ Φ (UhB.E ℂ C t i)) ^ (L + 1) = 0) {κ ν : Fin 1 → ℤ}
    {z y : ι → LaurentSeries ℂ} (hz : IsWeightVector (typeA 1) sixteenthExp ρ' κ z)
    (hy : IsWeightVector (typeA 1) sixteenthExp ρ' ν y)
    (hEy : ((Φ (UhB.E ℂ C t i)).map (HahnSeries.ofPowerSeries ℤ ℂ)).mulVec y = 0) :
    (((Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map
        (HahnSeries.ofPowerSeries ℤ ℂ)).mulVec (fun p => z p.1 * y p.2) =
      ((sixteenthExp ^ (typeA 1).scaledWeightForm κ ν : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) •
        fun p : ι × ι => y p.1 * z p.2 := by
  set φ := HahnSeries.ofPowerSeries ℤ ℂ
  set v : ι × ι → LaurentSeries ℂ := fun p => z p.1 * y p.2
  have hFE : ((Φ (UhB.F ℂ C t i) ⊗ₖ Φ (UhB.E ℂ C t i)).map φ).mulVec v = 0 := by
    rw [map_ofPowerSeries_kronecker]
    funext p
    have h0 : ∑ b, (Φ (UhB.E ℂ C t i)).map φ p.2 b * y b = 0 := congrFun hEy p.2
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, v, Pi.zero_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => show _ = (Φ (UhB.F ℂ C t i)).map φ p.1 a * z a *
        ((Φ (UhB.E ℂ C t i)).map φ p.2 b * y b) by ring, ← Finset.mul_sum, h0, mul_zero]
  set c₀ := (((UhB.q ℂ t ^ C.d i : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) - (((UhB.q ℂ t ^ C.d i)⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))
  have hfix := Hadic.map_qExp_mulVec_eq_self ℂ φ _ (UhB.isUnit_prod_sum_range_q_pow_zpow (C := C) (t := t) i)
    (c₀ • (Φ (UhB.F ℂ C t i) ⊗ₖ Φ (UhB.E ℂ C t i))) L (by rw [smul_pow, hN, smul_zero]) v
    (by rw [Matrix.map_smul' _ _ _ (map_mul φ), Matrix.smul_mulVec, hFE, smul_zero])
  have hR : Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i]) =
      Hadic.tensorRep ℂ Φ Φ (UhB.rMatrix.cartan ℂ C t t) *
        Hadic.tensorRep ℂ Φ Φ (Ring.inverse (UhB.quasiRMatrixOp ℂ C t [i])) :=
    map_mul _ _ _
  rw [UhB.tensorRep_cartan Φ Φ i hH hH, UhB.tensorRep_inverse_quasiRMatrixOp_singleton] at hR
  funext p
  change (((Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).map φ).mulVec v) p.swap = _
  rw [hR, Matrix.map_mul, ← Matrix.mulVec_mulVec, hfix, Matrix.diagonal_map (map_zero φ),
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, scaledWeightForm_typeA_one_eq]
  show φ _ * (z p.2 * y p.1) = _ * (y p.1 * z p.2)
  rw [mul_comm (y p.1) (z p.2)]
  by_cases hzy : z p.2 * y p.1 = 0
  · rw [hzy, mul_zero, mul_zero]
  · obtain ⟨hz0, hy0⟩ := ne_zero_and_ne_zero_of_mul hzy
    congr 1
    rw [← eq_of_isWeightVector l ρ' hK hz hz0, ← eq_of_isWeightVector l ρ' hK hy hy0]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← map_mul, ← Int.cast_mul, hu, UhB.q_mul_C_intCast, map_val_q_zpow]

include hu hH hK in
/-- **The R-matrix followed by the exchange of the factors is a braiding** at `s = e^{h/16}`. -/
theorem isBraiding_map_tensorRep_rMatrixOp (hC : C.IsFiniteType)
    (hE : (Φ (UhB.E ℂ C t i)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      ρ' (Uq.E (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) 0))
    (hF : (Φ (UhB.F ℂ C t i)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      ρ' (Uq.F (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) 0))
    (L : ℕ) (hN : (Φ (UhB.F ℂ C t i) ⊗ₖ Φ (UhB.E ℂ C t i)) ^ (L + 1) = 0) :
    IsBraiding (typeA 1) sixteenthExp ρ'
      (((Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map
        (HahnSeries.ofPowerSeries ℤ ℂ)) := by
  set φ := HahnSeries.ofPowerSeries ℤ ℂ
  have hone : (1 : Matrix ι ι ℂ⟦X⟧).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  have hcomm : ∀ x X', (Hadic.tensorRep ℂ Φ Φ (UhB.comul ℂ C t x)).map φ = X' →
      ((Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map φ * X' =
        X' * ((Hadic.tensorRep ℂ Φ Φ (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map φ :=
    fun x X' hX => by
      rw [← hX, ← Matrix.map_mul, ← Matrix.map_mul,
        submatrix_swap_tensorRep_rMatrixOp_mul_comul C i hu Φ hC]
  have hK1 : ∀ z : ℤ, (Φ ((UhB.K ℂ C t i ^ z : (UhB ℂ C t)ˣ) : UhB ℂ C t)).map φ =
      ρ' (Uq.K (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) (Finsupp.single 0 z)) := fun z => by
    rw [map_K_eq_of_map_H_diagonal C i hu Φ l hH, hK, Finsupp.single_eq_same]
  refine ⟨fun j => ?_, fun j => ?_, fun γ => ?_, fun κ ν z y hz hy hys =>
    map_submatrix_swap_tensorRep_rMatrixOp_mulVec C i hu Φ l hH ρ' hK hC L hN hz hy ?_⟩
  · refine hcomm (UhB.E ℂ C t i) _ ?_
    rw [UhB.comul_E, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul,
      Matrix.map_add _ (map_add φ), map_ofPowerSeries_kronecker, map_ofPowerSeries_kronecker,
      map_one, hone, hE, Subsingleton.elim j 0, ← zpow_one (UhB.K ℂ C t i), hK1]
    rfl
  · refine hcomm (UhB.F ℂ C t i) _ ?_
    rw [UhB.comul_F, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul,
      Matrix.map_add _ (map_add φ), map_ofPowerSeries_kronecker, map_ofPowerSeries_kronecker,
      map_one, hone, hF, Subsingleton.elim j 0, ← zpow_neg_one (UhB.K ℂ C t i), hK1,
      Finsupp.single_neg]
    rfl
  · rw [tensorK, hK, Matrix.diagonal_kronecker_diagonal]
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hl : l p.1 + l p.2 = l q.1 + l q.2
    · rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, mul_comm]
      rw [show 2 * l q.1 * γ 0 + 2 * l q.2 * γ 0 = 2 * l p.1 * γ 0 + 2 * l p.2 * γ 0 by
        linear_combination (-2 * γ 0) * hl]
    · rw [submatrix_swap_tensorRep_rMatrixOp_apply_eq_zero C i hu Φ l hH hC p q hl, map_zero,
        zero_mul, mul_zero]
  · rw [hE]
    exact hys 0

end QuantumInvariant

end
