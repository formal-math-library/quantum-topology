import Canon.Models.QuantumSl2.SmallDrinfeld
import Canon.Models.QuantumSl2.SmallRep
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Algebra.Field.ZMod

noncomputable section

open TensorProduct

namespace UqSl2

section General

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}

variable (q ℓ) in
/-- `ρ ⊗ ρ` for the natural representation `ρ`, as `4 × 4` matrices: `x ⊗ y ↦ ρ(x) ⊗ₖ ρ(y)`. -/
def natRep2 (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    SmallU q ℓ ⊗[k] SmallU q ℓ →ₐ[k] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (Algebra.TensorProduct.lid k k).toAlgHom.mapMatrix.comp
    ((Matrix.kroneckerTMulAlgEquiv (Fin 2) (Fin 2) k k k k).toAlgHom.comp
      (Algebra.TensorProduct.map (smallNatRep q ℓ hq hℓ) (smallNatRep q ℓ hq hℓ)))

namespace SmallDrinfeld

/-- The entries of `(ρ ⊗ ρ)(x ⊗ y)` are products of entries of `ρ(x)` and `ρ(y)`. -/
theorem natRep2_tmul (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) (x y : SmallU q ℓ)
    (a b : Fin 2 × Fin 2) : natRep2 q ℓ hq hℓ (x ⊗ₜ y) a b =
      smallNatRep q ℓ hq hℓ x a.1 b.1 * smallNatRep q ℓ hq hℓ y a.2 b.2 := by
  simp [natRep2]

/-- `(ρ ⊗ ρ)` of a flipped tensor is the matrix with both index pairs swapped. -/
theorem natRep2_comm (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) (t : SmallU q ℓ ⊗[k] SmallU q ℓ)
    (a1 a2 b1 b2 : Fin 2) : natRep2 q ℓ hq hℓ (TensorProduct.comm k _ _ t) (a1, a2) (b1, b2) =
      natRep2 q ℓ hq hℓ t (a2, a1) (b2, b1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [comm_tmul, natRep2_tmul, natRep2_tmul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, Matrix.add_apply, hx, hy, map_add, Matrix.add_apply]

/-- `R = ∑_{j,n<ℓ} c_n P_j E^n ⊗ K^j F^n`. -/
theorem rMatrix_eq_sum [IsSmallRoot q ℓ] : rMatrix q ℓ = ∑ j ∈ Finset.range ℓ,
    ∑ n ∈ Finset.range ℓ, rCoeff q n • ((kProj q ℓ j * toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k]
      (toSmall q ℓ (gen .K) ^ j * toSmall q ℓ (gen .F) ^ n)) := by
  rw [rMatrix, cartanR, thetaR, Finset.sum_mul_sum]
  simp only [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]

end SmallDrinfeld

/-- `u = ∑_{j,n<ℓ} c_n S(K^j F^n) P_j E^n`. -/
theorem SmallDrinfeld.drinfeldU_eq_sum [IsSmallRoot q ℓ] : drinfeldU q ℓ = ∑ j ∈ Finset.range ℓ,
    ∑ n ∈ Finset.range ℓ, rCoeff q n • (HopfAlgebra.antipode k
      (toSmall q ℓ (gen .K) ^ j * toSmall q ℓ (gen .F) ^ n) *
        (kProj q ℓ j * toSmall q ℓ (gen .E) ^ n)) := by
  rw [SmallDrinfeld.drinfeldU_eq, SmallDrinfeld.rMatrix_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, SmallDrinfeld.drinfeldMap_tmul]

open SmallDrinfeld in
/-- `S² ≠ id` on `u_q(sl₂)`: `S²(E) = K E K⁻¹ ≠ E`. -/
theorem antipode_antipode_E_ne [IsSmallRoot q ℓ] (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (toSmall q ℓ (gen .E))) ≠
      toSmall q ℓ (gen .E) := by
  intro h
  rw [antipode_antipode_small] at h
  have := congrArg (fun x => smallNatRep q ℓ hq hℓ x 0 1) h
  simp [smallNatRep_toSmall, natRep_gen, natGen, Matrix.mul_apply, Fin.sum_univ_two] at this
  exact SmallBasis.sq_ne_one q ℓ hℓ (by rw [sq]; exact this)

/-- The ribbon element differs from the Drinfeld element: `K⁻¹ u ≠ u`. -/
theorem ribbonV_ne_drinfeldU [IsSmallRoot q ℓ] (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    ribbonV q ℓ ≠ drinfeldU q ℓ := by
  intro h
  obtain ⟨U, hU⟩ := drinfeldU_isUnit (q := q) (ℓ := ℓ)
  have h1 : toSmall q ℓ (gen .Kinv) = 1 := by
    calc toSmall q ℓ (gen .Kinv) = toSmall q ℓ (gen .Kinv) * ↑U * ↑U⁻¹ := by
          rw [Units.mul_inv_cancel_right]
      _ = 1 := by rw [hU, ← ribbonV, h, ← hU, Units.mul_inv]
  have := congrArg (fun x => smallNatRep q ℓ hq hℓ x 0 0) h1
  simp [smallNatRep_toSmall, natRep_gen, natGen] at this
  apply SmallBasis.sq_ne_one q ℓ hℓ
  rw [this]; simp

end General

/-- `7` is prime. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `q = 2` in `𝔽₇`, a unit of order `3`; `q² = 4` is a primitive cube root of unity. -/
def q7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- At `q = 2` in `𝔽₇`, `q² = 4` is a primitive cube root of unity. -/
instance isSmallRoot_q7 : IsSmallRoot (k := ZMod 7) q7 3 where
  pos := by norm_num
  isPrimitiveRoot := by
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl => ?_
    interval_cases l <;> decide

namespace SmallDrinfeld

/-- The value of `q7` is `2`. -/
theorem q7_val : ((q7 : (ZMod 7)ˣ) : ZMod 7) = 2 := rfl

/-- `2³ = 1` in `𝔽₇`. -/
theorem q7_pow : ((q7 : (ZMod 7)ˣ) : ZMod 7) ^ 3 = 1 := by decide

/-- `q⁻² = 2` in `𝔽₇` at `q = 2`. -/
theorem qm_q7 : qm (k := ZMod 7) q7 = 2 := by decide

/-- `2⁻¹ = 4` in `𝔽₇`. -/
theorem inv2 : (2 : ZMod 7)⁻¹ = 4 := (eq_inv_of_mul_eq_one_left (by decide)).symm

/-- `3⁻¹ = 5` in `𝔽₇`. -/
theorem inv3 : (3 : ZMod 7)⁻¹ = 5 := (eq_inv_of_mul_eq_one_left (by decide)).symm

/-- The matrix of `(ρ ⊗ ρ)(R)` at the witness, on `v_a ⊗ v_b`. -/
def rMat7 (a b : Fin 2 × Fin 2) : ZMod 7 :=
  if a = b then (if a.1 = a.2 then 4 else 2) else if a = (0, 1) ∧ b = (1, 0) then 3 else 0

/-- The matrix of `R` on the square of the natural representation at the witness. -/
theorem natRep2_rMatrix_q7 (a b : Fin 2 × Fin 2) :
    natRep2 q7 3 q7_pow (by norm_num) (rMatrix q7 3) a b = rMat7 a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [rMatrix_eq_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, natRep2_tmul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_mul, map_pow, kProj,
    map_smul, smallNatRep_toSmall, natRep_gen]
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [natGen, q7_val, Matrix.mul_apply, Fin.sum_univ_two, rCoeff, Gaussian.qFact, Gaussian.qInt,
      pow_succ, smallNatRep_toSmall, natRep_gen, inv2, inv3, rMat7] <;> decide

end SmallDrinfeld

open SmallDrinfeld in
/-- At the witness, `R₂₁ R ≠ 1 ⊗ 1`: the braiding is not symmetric. -/
theorem witness_comm_rMatrix_mul_ne_one :
    TensorProduct.comm (ZMod 7) _ _ (rMatrix q7 3) * rMatrix q7 3 ≠ 1 := by
  intro h
  have := congrArg (fun t => natRep2 q7 3 q7_pow (by norm_num) t (0, 1) (1, 0)) h
  simp only [map_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, natRep2_comm,
    natRep2_rMatrix_q7, map_one, Matrix.one_apply] at this
  revert this
  decide

open SmallDrinfeld in
/-- At the witness, `S² ≠ id`. -/
theorem witness_antipode_antipode_ne :
    HopfAlgebra.antipode (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (toSmall q7 3 (gen .E))) ≠
      toSmall q7 3 (gen .E) :=
  antipode_antipode_E_ne q7_pow (by norm_num)

open SmallDrinfeld in
/-- At the witness, the ribbon element `K⁻¹ u` is not the Drinfeld element `u`. -/
theorem witness_ribbonV_ne_drinfeldU : ribbonV q7 3 ≠ drinfeldU q7 3 :=
  ribbonV_ne_drinfeldU q7_pow (by norm_num)

open SmallDrinfeld in
/-- At the witness, `u_q(sl₂)` is not commutative. -/
theorem witness_not_commutative : ¬ ∀ x y : SmallU q7 3, x * y = y * x :=
  small_not_commutative q7_pow (by norm_num)

open SmallDrinfeld in
/-- At the witness, `u_q(sl₂)` is not cocommutative. -/
theorem witness_not_cocommutative : ¬ ∀ x : SmallU q7 3,
    TensorProduct.comm (ZMod 7) _ _ (Coalgebra.comul (R := ZMod 7) x) =
      Coalgebra.comul (R := ZMod 7) x :=
  small_not_cocommutative q7_pow (by norm_num)

/-- Drinfeld's theorem at the witness: `u` is a unit and `S²(x) u = u x`. -/
theorem witness_drinfeldU : IsUnit (drinfeldU q7 3) ∧ ∀ x : SmallU q7 3,
    HopfAlgebra.antipode (ZMod 7) (HopfAlgebra.antipode (ZMod 7) x) * drinfeldU q7 3 =
      drinfeldU q7 3 * x :=
  ⟨drinfeldU_isUnit, antipode_antipode_mul_drinfeldU⟩

namespace SmallDrinfeld

/-- The representation `V₂` of `U_q(sl₂)` at `q = 2` in `𝔽₇` on generators: `K = diag(4, 1, 2)`,
`F vᵢ = vᵢ₊₁`, `E vᵢ = [i][3 - i] vᵢ₋₁` with `[1][2] = 6`. -/
def gen3 : Gen → Matrix (Fin 3) (Fin 3) (ZMod 7)
  | .E => !![0, 6, 0; 0, 0, 6; 0, 0, 0]
  | .F => !![0, 0, 0; 1, 0, 0; 0, 1, 0]
  | .K => !![4, 0, 0; 0, 1, 0; 0, 0, 2]
  | .Kinv => !![2, 0, 0; 0, 1, 0; 0, 0, 4]

/-- `V₂` as a representation of `U_q(sl₂)` at `q = 2` in `𝔽₇`. -/
def rep3U : U q7 →ₐ[ZMod 7] Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  RingQuot.liftAlgHom (ZMod 7) ⟨FreeAlgebra.lift (ZMod 7) gen3, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, gen3] <;>
      decide⟩

/-- `rep3U` on a generator is the matrix `gen3`. -/
theorem rep3U_gen (g : Gen) : rep3U (gen g) = gen3 g := by
  simp [rep3U]

/-- `V₂` as a representation of `u_q(sl₂)` at the witness. -/
def rep3 : SmallU q7 3 →ₐ[ZMod 7] Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  RingQuot.liftAlgHom (ZMod 7) ⟨rep3U, by
    rintro _ _ ⟨⟩ <;> simp only [map_pow, map_zero, map_one, rep3U_gen, gen3] <;> decide⟩

/-- `rep3` on a generator is the matrix `gen3`. -/
theorem rep3_gen (g : Gen) : rep3 (toSmall q7 3 (gen g)) = gen3 g := by
  rw [rep3, RingQuot.liftAlgHom_mkAlgHom_apply, rep3U_gen]

/-- `S(x^n) = S(x)^n` in `u_q(sl₂)` at the witness. -/
theorem antipode_pow_small (x : SmallU q7 3) (n : ℕ) :
    HopfAlgebra.antipode (ZMod 7) (x ^ n) = HopfAlgebra.antipode (ZMod 7) x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, ih, ← pow_succ']

/-- `ρ₃(S F) = -ρ₃(K) ρ₃(F)`. -/
theorem rep3_antipode_F :
    rep3 (HopfAlgebra.antipode (ZMod 7) (toSmall q7 3 (gen .F))) = -(gen3 .K * gen3 .F) := by
  rw [Small.antipode_toSmall, rep3, RingQuot.liftAlgHom_mkAlgHom_apply, antipode_gen]
  simp [antipodeGen, rep3U_gen]

/-- `ρ₃(P₀)` is the projection on the middle basis vector. -/
theorem rep3_kProj0 : rep3 (kProj q7 3 0) = !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by
  simp only [kProj, map_smul, map_add, map_pow, rep3_gen, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, qm_q7, Nat.cast_ofNat, inv3]
  decide

/-- `ρ₃(P₁)` is the projection on the first basis vector. -/
theorem rep3_kProj1 : rep3 (kProj q7 3 1) = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  simp only [kProj, map_smul, map_add, map_pow, rep3_gen, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, qm_q7, Nat.cast_ofNat, inv3]
  decide

/-- `ρ₃(P₂)` is the projection on the last basis vector. -/
theorem rep3_kProj2 : rep3 (kProj q7 3 2) = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
  simp only [kProj, map_smul, map_add, map_pow, rep3_gen, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, qm_q7, Nat.cast_ofNat, inv3]
  decide

/-- `c_0 = 1` at the witness. -/
theorem rCoeff_q7_0 : rCoeff q7 0 = 1 := SmallR.rCoeff_zero

/-- `c_1 = 5` at the witness. -/
theorem rCoeff_q7_1 : rCoeff q7 1 = 5 := by
  simp [rCoeff, Gaussian.qFact, Gaussian.qInt, q7_val, inv2]
  decide

/-- `c_2 = 6` at the witness. -/
theorem rCoeff_q7_2 : rCoeff q7 2 = 6 := by
  rw [rCoeff, qm_q7]
  simp [Gaussian.qFact, Gaussian.qInt, Finset.prod_range_succ, Finset.sum_range_succ, q7_val, inv2,
    div_eq_mul_inv]
  rw [show (1 + 2 : ZMod 7) = 3 by decide, inv3]
  decide

end SmallDrinfeld

open SmallDrinfeld in
/-- At the witness the ribbon element is not `1`: on `V₂` it acts by `4`. -/
theorem witness_ribbonV_ne_one : ribbonV q7 3 ≠ 1 := by
  intro h
  have hu : drinfeldU q7 3 = toSmall q7 3 (gen .K) := by
    calc drinfeldU q7 3 = toSmall q7 3 (gen .K) * ribbonV q7 3 := by
          rw [ribbonV, ← mul_assoc, SmallR.K_mul_Kinv', one_mul]
      _ = _ := by rw [h, mul_one]
  have := congrArg (fun x => rep3 x 0 0) hu
  rw [drinfeldU_eq_sum] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
  simp only [map_add, map_smul, HopfAlgebra.antipode_mul_antidistrib, antipode_pow_small,
    antipode_K] at this
  simp only [map_mul, map_pow, rep3_gen, rep3_antipode_F, rep3_kProj0, rep3_kProj1, rep3_kProj2,
    rCoeff_q7_0, rCoeff_q7_1, rCoeff_q7_2] at this
  revert this
  decide

end UqSl2
