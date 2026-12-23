/-
The generators of the quantum group on the tensor product of a lowest weight module and a highest
weight module, and the quasi-R-matrix there.
-/
import Canon.Lemmas.QuantumGroup.QuasiRIntertwine
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.BarOperator

/-!
# The tensor product of a lowest weight module and a highest weight module

Let `V(n)` and `V(n')` be integrable highest weight modules of the quantum group of a Cartan datum
(`QuantumGroup.IntegrableModule.RootForm`).  The lowest weight module of lowest weight `-n` is
`V(n)` with the roles of `E_i` and `F_i`, and of `K_i` and `K_i⁻¹`, exchanged.  On its tensor
product with `V(n')` the generators act by

* `E_i = F_i ⊗ 1 + K_i ⊗ E_i`,
* `F_i = 1 ⊗ F_i + E_i ⊗ K_i`,

where the operators on the right are those of the highest weight modules `V(n)` and `V(n')`.  The
quasi-R-matrix `Θ = ∑_ν c_ν ∑ b⁺ ⊗ (b*)⁺`, with `b` and `b*` in dual bases of the weight space `f_ν`
of Lusztig's algebra, conjugates the operators with `K_i⁻¹` in place of `K_i` into these.  So the
semilinear map `Ψ = Θ ∘ (bar ⊗ bar)` commutes with the generators.

## Main definitions and results

* `QuantumGroup.LowestHighest.actE`, `QuantumGroup.LowestHighest.actF`: the generators.
* `QuantumGroup.LowestHighest.quasiR`: the quasi-R-matrix `Θ`.
* `QuantumGroup.LowestHighest.bar`: the bar map `Ψ`.
* `QuantumGroup.LowestHighest.bar_actE`, `bar_actF`, `bar_vac`: it commutes with the generators and
  fixes the tensor product of the two extremal vectors.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LowestHighest

open IntegrableModule IntegrableModule.RootForm

section Sub

variable {R M N P Q : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup Q] [Module R M] [Module R N] [Module R P] [Module R Q]

theorem map_sub_left (f f' : M →ₗ[R] P) (g : N →ₗ[R] Q) :
    TensorProduct.map (f - f') g = TensorProduct.map f g - TensorProduct.map f' g :=
  LinearMap.map_sub₂ (TensorProduct.mapBilinear (RingHom.id R) M N P Q) f f' g

theorem map_sub_right (f : M →ₗ[R] P) (g g' : N →ₗ[R] Q) :
    TensorProduct.map f (g - g') = TensorProduct.map f g - TensorProduct.map f g' :=
  map_sub (TensorProduct.mapBilinear (RingHom.id R) M N P Q f) g g'

end Sub

variable {I : Type*} (C : CartanDatum I) (n n' : I → ℕ)

/-- The tensor product of the lowest weight module of lowest weight `-n`, which is `V(n)` with the
generators exchanged, and of the highest weight module `V(n')`. -/
abbrev Space : Type _ :=
  IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C n'

/-- The generator `E_i` on the tensor product: `F_i ⊗ 1 + K_i ⊗ E_i`. -/
noncomputable def actE (i : I) : Module.End (RatFunc ℚ) (Space C n n') :=
  TensorProduct.map (opF C n i) 1 + TensorProduct.map (opK C n i) (opE C n' i)

/-- The generator `F_i` on the tensor product: `1 ⊗ F_i + E_i ⊗ K_i`. -/
noncomputable def actF (i : I) : Module.End (RatFunc ℚ) (Space C n n') :=
  TensorProduct.map 1 (opF C n' i) + TensorProduct.map (opE C n i) (opK C n' i)

/-- The operator `F_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, which the bar involutions of the factors exchange with
`E_i`. -/
noncomputable def actEBar (i : I) : Module.End (RatFunc ℚ) (Space C n n') :=
  TensorProduct.map (opF C n i) 1 + TensorProduct.map (opKInv C n i) (opE C n' i)

/-- The operator `1 ⊗ F_i + E_i ⊗ K_i⁻¹`, which the bar involutions of the factors exchange with
`F_i`. -/
noncomputable def actFBar (i : I) : Module.End (RatFunc ℚ) (Space C n n') :=
  TensorProduct.map 1 (opF C n' i) + TensorProduct.map (opE C n i) (opKInv C n' i)

/-- The tensor product of the two extremal vectors. -/
noncomputable def vac : Space C n n' :=
  vector C n ⊗ₜ[RatFunc ℚ] vector C n'

theorem actE_tmul (i : I) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C n') :
    actE C n n' i (x ⊗ₜ[RatFunc ℚ] y) =
      opF C n i x ⊗ₜ[RatFunc ℚ] y + opK C n i x ⊗ₜ[RatFunc ℚ] opE C n' i y :=
  rfl

theorem actF_tmul (i : I) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C n') :
    actF C n n' i (x ⊗ₜ[RatFunc ℚ] y) =
      x ⊗ₜ[RatFunc ℚ] opF C n' i y + opE C n i x ⊗ₜ[RatFunc ℚ] opK C n' i y :=
  rfl

/-- The operator `a⁺ ⊗ b⁺` of a tensor `a ⊗ b` of two elements of Lusztig's algebra: both factors
act through the operators `E_i` of the highest weight modules `V(n)` and `V(n')`.  For the lowest
weight module, the operator `E_i` of `V(n)` is the generator `F_i`. -/
noncomputable def raisePair :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (Space C n n') :=
  TensorProduct.map₂ (raiseHom C n).toLinearMap (raiseHom C n').toLinearMap

theorem raisePair_tmul (a b : LusztigAlgebraB C) :
    raisePair C n n' (a ⊗ₜ[RatFunc ℚ] b) = TensorProduct.map (raiseHom C n a) (raiseHom C n' b) :=
  rfl

theorem raisePair_map_id_mulLeft (i : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    raisePair C n n' (TensorProduct.map LinearMap.id
        (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      TensorProduct.map 1 (opE C n' i) * raisePair C n n' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, raisePair_tmul, raisePair_tmul, LinearMap.mulLeft_apply, map_mul,
      raiseHom_theta, ← TensorProduct.map_mul, one_mul, LinearMap.id_apply]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]

theorem raisePair_map_id_mulRight (i : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    raisePair C n n' (TensorProduct.map LinearMap.id
        (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      raisePair C n n' t * TensorProduct.map 1 (opE C n' i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, raisePair_tmul, raisePair_tmul, LinearMap.mulRight_apply, map_mul,
      raiseHom_theta, ← TensorProduct.map_mul, mul_one, LinearMap.id_apply]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

theorem raisePair_map_mulLeft_id (i : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    raisePair C n n' (TensorProduct.map
        (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      TensorProduct.map (opE C n i) 1 * raisePair C n n' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, raisePair_tmul, raisePair_tmul, LinearMap.mulLeft_apply, map_mul,
      raiseHom_theta, ← TensorProduct.map_mul, one_mul, LinearMap.id_apply]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]

theorem raisePair_map_mulRight_id (i : I) (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    raisePair C n n' (TensorProduct.map
        (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      raisePair C n n' t * TensorProduct.map (opE C n i) 1 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, raisePair_tmul, raisePair_tmul, LinearMap.mulRight_apply, map_mul,
      raiseHom_theta, ← TensorProduct.map_mul, mul_one, LinearMap.id_apply]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

/-- The commutator of the operator of a tensor whose first factor has weight `μ` with `F_i ⊗ 1`. -/
theorem raisePair_mul_map_opF_one_sub (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    raisePair C n n' t * TensorProduct.map (opF C n i) 1 -
        TensorProduct.map (opF C n i) 1 * raisePair C n n' t =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((μ.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (raisePair C n n' (TensorProduct.map (LusztigAlgebraB.der C i) LinearMap.id t) *
            TensorProduct.map (opK C n i) 1 -
          TensorProduct.map (opKInv C n i) 1 *
            raisePair C n n'
              (TensorProduct.map (LusztigAlgebraB.derRight C i) LinearMap.id t)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb := raiseHom_mul_opF_sub C n i a.2
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      raisePair_tmul, ← TensorProduct.map_mul, mul_one, one_mul]
    rw [← map_sub_left, hb, TensorProduct.map_smul_left,
      map_sub_left]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- The commutator of the operator of a tensor whose second factor has weight `ν` with
`1 ⊗ F_i`. -/
theorem raisePair_mul_map_one_opF_sub (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    raisePair C n n' t * TensorProduct.map 1 (opF C n' i) -
        TensorProduct.map 1 (opF C n' i) * raisePair C n n' t =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (raisePair C n n' (TensorProduct.map LinearMap.id (LusztigAlgebraB.der C i) t) *
            TensorProduct.map 1 (opK C n' i) -
          TensorProduct.map 1 (opKInv C n' i) *
            raisePair C n n'
              (TensorProduct.map LinearMap.id (LusztigAlgebraB.derRight C i) t)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb := raiseHom_mul_opF_sub C n' i b.2
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      raisePair_tmul, ← TensorProduct.map_mul, mul_one, one_mul]
    rw [← map_sub_right, hb, TensorProduct.map_smul_right,
      map_sub_right]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- `(K_i ⊗ 1) ρ(t) = q^(i·μ) ρ(t) (K_i ⊗ 1)` for the operator `ρ(t)` of a tensor whose first factor
has weight `μ`. -/
theorem map_opK_one_mul_raisePair (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    TensorProduct.map (opK C n i) 1 * raisePair C n n' t =
      ((RatFunc.X : RatFunc ℚ) ^ (μ.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (raisePair C n n' t * TensorProduct.map (opK C n i) 1) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, raisePair_tmul,
      ← TensorProduct.map_mul, mul_one, one_mul]
    rw [opK_mul_raiseHom C n i a.2, TensorProduct.map_smul_left]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- `ρ(t) (K_i⁻¹ ⊗ 1) = q^(i·μ) (K_i⁻¹ ⊗ 1) ρ(t)` for the operator `ρ(t)` of a tensor whose first
factor has weight `μ`. -/
theorem raisePair_mul_map_opKInv_one (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    raisePair C n n' t * TensorProduct.map (opKInv C n i) 1 =
      ((RatFunc.X : RatFunc ℚ) ^ (μ.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (TensorProduct.map (opKInv C n i) 1 * raisePair C n n' t) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, raisePair_tmul,
      ← TensorProduct.map_mul, mul_one, one_mul]
    rw [raiseHom_mul_opKInv C n i a.2, TensorProduct.map_smul_left]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- `(1 ⊗ K_i) ρ(t) = q^(i·ν) ρ(t) (1 ⊗ K_i)` for the operator `ρ(t)` of a tensor whose second
factor has weight `ν`. -/
theorem map_one_opK_mul_raisePair (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    TensorProduct.map 1 (opK C n' i) * raisePair C n n' t =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (raisePair C n n' t * TensorProduct.map 1 (opK C n' i)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, raisePair_tmul,
      ← TensorProduct.map_mul, mul_one, one_mul]
    rw [opK_mul_raiseHom C n' i b.2, TensorProduct.map_smul_right]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- `ρ(t) (1 ⊗ K_i⁻¹) = q^(i·ν) (1 ⊗ K_i⁻¹) ρ(t)` for the operator `ρ(t)` of a tensor whose second
factor has weight `ν`. -/
theorem raisePair_mul_map_one_opKInv (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    raisePair C n n' t * TensorProduct.map 1 (opKInv C n' i) =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (TensorProduct.map 1 (opKInv C n' i) * raisePair C n n' t) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, raisePair_tmul,
      ← TensorProduct.map_mul, mul_one, one_mul]
    rw [raiseHom_mul_opKInv C n' i b.2, TensorProduct.map_smul_right]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- The operator `∑ b⁺ ⊗ (b*)⁺` of weight `ν`, with `b` in a basis of the weight space `f_ν` and
`b*` in the dual basis. -/
noncomputable def canonicalPair (ν : I →₀ ℕ) : Module.End (RatFunc ℚ) (Space C n n') :=
  raisePair C n n' (LusztigAlgebraB.canonicalElement C ν)

/-- The scalar in the commutators of the operators `∑ b⁺ ⊗ (b*)⁺`. -/
theorem commutator_scalar (i : I) (ν : I →₀ ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
      (RatFunc.X : RatFunc ℚ) ^
        (((ν + Finsupp.single i 1).sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i) *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) =
      -(RatFunc.X : RatFunc ℚ) ^ C.d i *
        (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l) := by
  rw [LusztigAlgebraB.sum_pairing_add_single', add_sub_cancel_right, mul_right_comm,
    inv_X_pow_sub_inv_mul_one_sub_sq]

/-- The operator `∑ b⁺ ⊗ (b*)⁺` of a weight in which `α_i` does not occur commutes with
`F_i ⊗ 1`. -/
theorem canonicalPair_mul_map_opF_one_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    canonicalPair C n n' ν * TensorProduct.map (opF C n i) 1 =
      TensorProduct.map (opF C n i) 1 * canonicalPair C n n' ν := by
  rw [← sub_eq_zero, canonicalPair, raisePair_mul_map_opF_one_sub C n n' i
    (LusztigAlgebraB.canonicalElement_mem_range C ν),
    LusztigAlgebraB.map_der_id_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_derRight_id_canonicalElement_of_eq_zero C i hν, map_zero, zero_mul,
    mul_zero, sub_self, smul_zero]

/-- The operator `∑ b⁺ ⊗ (b*)⁺` of a weight in which `α_i` does not occur commutes with
`1 ⊗ F_i`. -/
theorem canonicalPair_mul_map_one_opF_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    canonicalPair C n n' ν * TensorProduct.map 1 (opF C n' i) =
      TensorProduct.map 1 (opF C n' i) * canonicalPair C n n' ν := by
  rw [← sub_eq_zero, canonicalPair, raisePair_mul_map_one_opF_sub C n n' i
    (LusztigAlgebraB.canonicalElement_mem_range C ν),
    LusztigAlgebraB.map_id_der_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_id_derRight_canonicalElement_of_eq_zero C i hν, map_zero, zero_mul,
    mul_zero, sub_self, smul_zero]

/-- The commutator of the operator `∑ b⁺ ⊗ (b*)⁺` of weight `ν + α_i` with `F_i ⊗ 1`. -/
theorem canonicalPair_mul_map_opF_one_sub (i : I) (ν : I →₀ ℕ) :
    canonicalPair C n n' (ν + Finsupp.single i 1) * TensorProduct.map (opF C n i) 1 -
        TensorProduct.map (opF C n i) 1 * canonicalPair C n n' (ν + Finsupp.single i 1) =
      (-(RatFunc.X : RatFunc ℚ) ^ C.d i) •
        (TensorProduct.map (opK C n i) (opE C n' i) * canonicalPair C n n' ν -
          canonicalPair C n n' ν * TensorProduct.map (opKInv C n i) (opE C n' i)) := by
  have ht := LusztigAlgebraB.canonicalElement_mem_range C ν
  have e1 : TensorProduct.map (opK C n i) (opE C n' i) =
      TensorProduct.map 1 (opE C n' i) * TensorProduct.map (opK C n i) 1 := by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  have e2 : TensorProduct.map (opKInv C n i) (opE C n' i) =
      TensorProduct.map (opKInv C n i) 1 * TensorProduct.map 1 (opE C n' i) := by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  rw [canonicalPair, canonicalPair, raisePair_mul_map_opF_one_sub C n n' i
    (LusztigAlgebraB.canonicalElement_mem_range C (ν + Finsupp.single i 1)),
    LusztigAlgebraB.map_der_id_canonicalElement, LusztigAlgebraB.map_derRight_id_canonicalElement,
    map_smul, map_smul, raisePair_map_id_mulLeft, raisePair_map_id_mulRight, e1, e2,
    mul_assoc (TensorProduct.map 1 (opE C n' i)) (TensorProduct.map (opK C n i) 1),
    map_opK_one_mul_raisePair C n n' i ht, ← mul_assoc (raisePair C n n' _)
      (TensorProduct.map (opKInv C n i) 1), raisePair_mul_map_opKInv_one C n n' i ht]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
  rw [← mul_assoc, commutator_scalar]

/-- The commutator of the operator `∑ b⁺ ⊗ (b*)⁺` of weight `ν + α_i` with `1 ⊗ F_i`. -/
theorem canonicalPair_mul_map_one_opF_sub (i : I) (ν : I →₀ ℕ) :
    canonicalPair C n n' (ν + Finsupp.single i 1) * TensorProduct.map 1 (opF C n' i) -
        TensorProduct.map 1 (opF C n' i) * canonicalPair C n n' (ν + Finsupp.single i 1) =
      (-(RatFunc.X : RatFunc ℚ) ^ C.d i) •
        (TensorProduct.map (opE C n i) (opK C n' i) * canonicalPair C n n' ν -
          canonicalPair C n n' ν * TensorProduct.map (opE C n i) (opKInv C n' i)) := by
  have ht := LusztigAlgebraB.canonicalElement_mem_range C ν
  have e1 : TensorProduct.map (opE C n i) (opK C n' i) =
      TensorProduct.map (opE C n i) 1 * TensorProduct.map 1 (opK C n' i) := by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  have e2 : TensorProduct.map (opE C n i) (opKInv C n' i) =
      TensorProduct.map 1 (opKInv C n' i) * TensorProduct.map (opE C n i) 1 := by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  rw [canonicalPair, canonicalPair, raisePair_mul_map_one_opF_sub C n n' i
    (LusztigAlgebraB.canonicalElement_mem_range C (ν + Finsupp.single i 1)),
    LusztigAlgebraB.map_id_der_canonicalElement, LusztigAlgebraB.map_id_derRight_canonicalElement,
    map_smul, map_smul, raisePair_map_mulLeft_id, raisePair_map_mulRight_id, e1, e2,
    mul_assoc (TensorProduct.map (opE C n i) 1) (TensorProduct.map 1 (opK C n' i)),
    map_one_opK_mul_raisePair C n n' i ht, ← mul_assoc (raisePair C n n' _)
      (TensorProduct.map 1 (opKInv C n' i)), raisePair_mul_map_one_opKInv C n n' i ht]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
  rw [← mul_assoc, commutator_scalar]

/-- The operator `∑ b⁺ ⊗ (b*)⁺` of weight `ν` kills `x ⊗ y` when the elements of `f` of weight `ν`
kill `x` through the `E_i`. -/
theorem canonicalPair_tmul_eq_zero (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (y : IntegrableModule.RootForm C n')
    (h : ∀ a ∈ LusztigAlgebraB.weightSpace C ν, raiseHom C n a x = 0) :
    canonicalPair C n n' ν (x ⊗ₜ[RatFunc ℚ] y) = 0 := by
  obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  rw [canonicalPair, ← hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, raisePair_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
      h a a.2, TensorProduct.zero_tmul]
  | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply, hs, ht, add_zero]

/-- Each vector is killed by all but finitely many of the operators `∑ b⁺ ⊗ (b*)⁺`. -/
theorem finite_support_canonicalPair (c : (I →₀ ℕ) → RatFunc ℚ) (w : Space C n n') :
    (Function.support fun ν : I →₀ ℕ => c ν • canonicalPair C n n' ν w).Finite := by
  induction w using TensorProduct.induction_on with
  | zero =>
    refine Set.finite_empty.subset fun ν hν => hν ?_
    simp only [map_zero, smul_zero]
  | tmul x y =>
    refine (finite_setOf_raiseHom_ne_zero C n x).subset fun ν hν => ?_
    by_contra hnot
    refine hν ?_
    have hzero : ∀ a ∈ LusztigAlgebraB.weightSpace C ν, raiseHom C n a x = 0 := by
      intro a ha
      by_contra hne
      exact hnot ⟨a, ha, hne⟩
    simp only [canonicalPair_tmul_eq_zero C n n' ν x y hzero, smul_zero]
  | add x y hx hy =>
    refine (hx.union hy).subset fun ν hν => ?_
    by_contra hnot
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not, not_not]
      at hnot
    refine hν ?_
    simp only [map_add, smul_add, hnot.1, hnot.2, add_zero]

/-- The quasi-R-matrix `Θ = ∑_ν c_ν ∑ b⁺ ⊗ (b*)⁺` of the tensor product: the sum over all weights
`ν` of Lusztig's algebra, of which all but finitely many terms kill a given vector. -/
noncomputable def quasiR : Module.End (RatFunc ℚ) (Space C n n') where
  toFun w := ∑ᶠ ν : I →₀ ℕ, Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w
  map_add' x y := by
    rw [← finsum_add_distrib (finite_support_canonicalPair C n n' _ x)
      (finite_support_canonicalPair C n n' _ y)]
    exact finsum_congr fun ν => by rw [map_add, smul_add]
  map_smul' a x := by
    rw [RingHom.id_apply, smul_finsum]
    exact finsum_congr fun ν => by rw [map_smul, smul_comm]

theorem quasiR_apply (w : Space C n n') :
    quasiR C n n' w = ∑ᶠ ν : I →₀ ℕ, Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w :=
  rfl

/-- Summation of commutators: if `A_ν X = X A_ν` when `α_i` does not occur in `ν`, and
`A_(ν+i) X - X A_(ν+i) = -q_i (Z A_ν - A_ν W)`, for the operators `A_ν = ∑ b⁺ ⊗ (b*)⁺`, then
`Θ (X + W) = (X + Z) Θ`. -/
theorem quasiR_mul_add (i : I) (X Z W : Module.End (RatFunc ℚ) (Space C n n'))
    (h0 : ∀ ν : I →₀ ℕ, ν i = 0 → canonicalPair C n n' ν * X = X * canonicalPair C n n' ν)
    (h1 : ∀ ν : I →₀ ℕ, canonicalPair C n n' (ν + Finsupp.single i 1) * X -
        X * canonicalPair C n n' (ν + Finsupp.single i 1) =
      (-(RatFunc.X : RatFunc ℚ) ^ C.d i) •
        (Z * canonicalPair C n n' ν - canonicalPair C n n' ν * W)) :
    quasiR C n n' * (X + W) = (X + Z) * quasiR C n n' := by
  rw [mul_add, add_mul, add_comm (X * _), ← sub_eq_sub_iff_add_eq_add]
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, quasiR_apply]
  have hf1 := finite_support_canonicalPair C n n' (Carrier.quasiRBarCoeff C) (X w)
  have hf2 := finite_support_canonicalPair C n n' (Carrier.quasiRBarCoeff C) w
  have hf3 := finite_support_canonicalPair C n n' (Carrier.quasiRBarCoeff C) (W w)
  have hfin : ∀ T : Module.End (RatFunc ℚ) (Space C n n'), (Function.support fun ν : I →₀ ℕ =>
      T (Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w)).Finite := by
    refine fun T => hf2.subset fun ν hν hzero => hν ?_
    have hzero' : Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w = 0 := hzero
    change T (Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w) = 0
    rw [hzero', map_zero]
  rw [map_finsum X hf2, map_finsum Z hf2, ← finsum_sub_distrib hf1 (hfin X),
    ← finsum_sub_distrib (hfin Z) hf3]
  have hg0 : ∀ ν : I →₀ ℕ, ν i = 0 →
      Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν (X w) -
        X (Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w) = 0 := by
    intro ν hν
    have h := LinearMap.congr_fun (h0 ν hν) w
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [map_smul, h, sub_self]
  have hg1 : ∀ ν : I →₀ ℕ,
      Carrier.quasiRBarCoeff C (ν + Finsupp.single i 1) •
            canonicalPair C n n' (ν + Finsupp.single i 1) (X w) -
          X (Carrier.quasiRBarCoeff C (ν + Finsupp.single i 1) •
            canonicalPair C n n' (ν + Finsupp.single i 1) w) =
        Z (Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν w) -
          Carrier.quasiRBarCoeff C ν • canonicalPair C n n' ν (W w) := by
    intro ν
    have h := LinearMap.congr_fun (h1 ν) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
    rw [map_smul, ← smul_sub, h, smul_smul, quasiRBarCoeff_add_single_mul, map_smul, smul_sub]
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ
    (Set.range fun ν : I →₀ ℕ => ν + Finsupp.single i 1) ?_,
    finsum_mem_range (add_left_injective (Finsupp.single i 1))]
  · exact finsum_congr hg1
  · intro ν hν
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    by_cases hνi : ν i = 0
    · exact (hν (hg0 ν hνi)).elim
    · exact ⟨ν - Finsupp.single i 1, (LusztigAlgebraB.eq_tsub_add_single hνi).symm⟩

/-- The quasi-R-matrix conjugates `F_i ⊗ 1 + K_i⁻¹ ⊗ E_i` into `E_i = F_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem quasiR_mul_actEBar (i : I) :
    quasiR C n n' * actEBar C n n' i = actE C n n' i * quasiR C n n' :=
  quasiR_mul_add C n n' i _ _ _
    (fun _ hν => canonicalPair_mul_map_opF_one_of_eq_zero C n n' i hν)
    (canonicalPair_mul_map_opF_one_sub C n n' i)

/-- The quasi-R-matrix conjugates `1 ⊗ F_i + E_i ⊗ K_i⁻¹` into `F_i = 1 ⊗ F_i + E_i ⊗ K_i`. -/
theorem quasiR_mul_actFBar (i : I) :
    quasiR C n n' * actFBar C n n' i = actF C n n' i * quasiR C n n' :=
  quasiR_mul_add C n n' i _ _ _
    (fun _ hν => canonicalPair_mul_map_one_opF_of_eq_zero C n n' i hν)
    (canonicalPair_mul_map_one_opF_sub C n n' i)

/-- The tensor product of the bar involutions of the two factors. -/
noncomputable def barTensor : Space C n n' →ₛₗ[ratFuncBar] Space C n n' :=
  TensorProduct.map (barSemilinear C n) (barSemilinear C n')

theorem barTensor_tmul (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C n') :
    barTensor C n n' (x ⊗ₜ[RatFunc ℚ] y) =
      IntegrableModule.RootForm.bar C n x ⊗ₜ[RatFunc ℚ] IntegrableModule.RootForm.bar C n' y :=
  rfl

theorem barTensor_actE (i : I) (w : Space C n n') :
    barTensor C n n' (actE C n n' i w) = actEBar C n n' i (barTensor C n n' w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [actE_tmul, map_add, barTensor_tmul, barTensor_tmul, barTensor_tmul, bar_opF, bar_opK,
      bar_opE]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem barTensor_actF (i : I) (w : Space C n n') :
    barTensor C n n' (actF C n n' i w) = actFBar C n n' i (barTensor C n n' w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [actF_tmul, map_add, barTensor_tmul, barTensor_tmul, barTensor_tmul, bar_opF, bar_opK,
      bar_opE]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The bar map `Ψ = Θ ∘ (bar ⊗ bar)` of the tensor product. -/
noncomputable def bar : Space C n n' →ₛₗ[ratFuncBar] Space C n n' :=
  (quasiR C n n').comp (barTensor C n n')

theorem bar_apply (w : Space C n n') :
    bar C n n' w = quasiR C n n' (barTensor C n n' w) :=
  rfl

/-- The bar map commutes with `E_i`. -/
theorem bar_actE (i : I) (w : Space C n n') :
    bar C n n' (actE C n n' i w) = actE C n n' i (bar C n n' w) := by
  rw [bar_apply, barTensor_actE, ← Module.End.mul_apply, quasiR_mul_actEBar,
    Module.End.mul_apply, bar_apply]

/-- The bar map commutes with `F_i`. -/
theorem bar_actF (i : I) (w : Space C n n') :
    bar C n n' (actF C n n' i w) = actF C n n' i (bar C n n' w) := by
  rw [bar_apply, barTensor_actF, ← Module.End.mul_apply, quasiR_mul_actFBar,
    Module.End.mul_apply, bar_apply]

/-- The bar map fixes the tensor product of the two extremal vectors. -/
theorem bar_vac : bar C n n' (vac C n n') = vac C n n' := by
  rw [bar_apply, vac, barTensor_tmul, bar_vector, bar_vector, quasiR_apply,
    finsum_eq_single _ (0 : I →₀ ℕ)]
  · rw [quasiRBarCoeff_zero, one_smul, canonicalPair, LusztigAlgebraB.canonicalElement_zero,
      raisePair_tmul, map_one, map_one, TensorProduct.map_one, Module.End.one_apply]
  · intro ν hν
    rw [canonicalPair_tmul_eq_zero, smul_zero]
    intro a ha
    refine raiseHom_eq_zero_of_not_le C n (fun hle => hν ?_) ha (vector_mem_weightSpace C n)
    exact le_antisymm hle zero_le

end LowestHighest

end QuantumGroup
