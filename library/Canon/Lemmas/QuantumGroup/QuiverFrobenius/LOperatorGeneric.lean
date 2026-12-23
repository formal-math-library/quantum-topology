/-
The L-operators of the vector representation of the generic quantum group of `GL_n`.
-/
import Canon.Lemmas.QuantumGroup.LOperatorInverse
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LambdaCartan

/-!
# The generic L-operators of `GL_n`

Let `π` be the vector representation of the quantum group of `GL_n` over `ℚ(X)`.  The matrices
`(π ⊗ 1) R` and `(π ⊗ 1) R₂₁⁻¹` have entries in the quantum group.  The exchange with the coproducts
of the `F_p` and `E_p` determines them row by row, so that the entries lie in Lusztig's integral
form.

## Main results

* `QuantumGroup.QuiverFrobenius.genericLOp`: the two matrices, with `comul_genericLOp` and
  `genericLOp_exchange`.
* `QuantumGroup.QuiverFrobenius.genericLOp_mem`: the entries are integral.
* `QuantumGroup.QuiverFrobenius.genericVectorRep_genericLOp`: their values on the vector
  representation are the blocks of the R-matrix.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

section Leg

variable (k : Type*) [Field k] (n : ℕ) (X : Type*) [Ring X] [Algebra k X]

/-- The matrix of an element of `End (kⁿ) ⊗ X`. -/
def legEntries : Module.End k (Fin n → k) ⊗[k] X →ₐ[k] Matrix (Fin n) (Fin n) X :=
  ((matrixEquivTensor (Fin n) k X).symm.toAlgHom.comp
    (Algebra.TensorProduct.comm k (Matrix (Fin n) (Fin n) k) X).toAlgHom).comp
      (Algebra.TensorProduct.map Matrix.toLinAlgEquiv'.symm.toAlgHom (AlgHom.id k X))

variable {k n X}

/-- The matrix of a pure tensor. -/
@[simp]
theorem legEntries_tmul (f : Module.End k (Fin n → k)) (x : X) (i j : Fin n) :
    legEntries k n X (f ⊗ₜ x) i j = LinearMap.toMatrix' f i j • x := by
  simp [legEntries, matrixEquivTensor_apply_symm, Algebra.smul_def, Algebra.commutes]

/-- The matrix of the image under a homomorphism in the second leg. -/
theorem legEntries_map {Y : Type*} [Ring Y] [Algebra k Y] (φ : X →ₐ[k] Y)
    (z : Module.End k (Fin n → k) ⊗[k] X) :
    (legEntries k n X z).map φ =
      legEntries k n Y (Algebra.TensorProduct.map (AlgHom.id k _) φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul f x => ext; simp
  | add a b ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]; ext; simp

/-- The entries are the coefficients of the values on the standard basis. -/
theorem legEntries_apply (z : Module.End k (Fin n → k) ⊗[k] X) (b a : Fin n) :
    legEntries k n X z b a = TensorProduct.lid k X
      ((LinearMap.proj b : (Fin n → k) →ₗ[k] k).rTensor X
        (Uq.legEval k (Fin n → k) X z (Pi.single a 1 ⊗ₜ 1))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => simp [LinearMap.toMatrix'_apply]
  | add y z hy hz => simp only [map_add, Matrix.add_apply, hy, hz, LinearMap.add_apply]

end Leg

section Blocks

variable {k : Type*} [Field k] (x : kˣ) {n : ℕ}

/-- The value of `K_μ` for a coordinate `μ`. -/
theorem kMat_eval (a : Fin n) : kMat x (Pi.evalAddMonoidHom (fun _ => ℤ) a) =
    diagonal fun i => if i = a then (x : k) else 1 := by
  refine congrArg diagonal (funext fun i => ?_)
  by_cases h : i = a <;> simp [h]

/-- The value of `K_(-μ)` for a coordinate `μ`. -/
theorem kMat_neg_eval (a : Fin n) : kMat x (-Pi.evalAddMonoidHom (fun _ => ℤ) a) =
    diagonal fun i => if i = a then (↑x⁻¹ : k) else 1 := by
  refine congrArg diagonal (funext fun i => ?_)
  by_cases h : i = a <;> simp [h]

/-- The value of `K_(-α)` for a simple root `α`. -/
theorem kMat_neg_root (p : Fin (n - 1)) : kMat x (-(gl n).latticeDatum.root p) =
    diagonal fun i =>
      if i = lowIdx p then (↑x⁻¹ : k) else if i = highIdx p then (x : k) else 1 := by
  refine congrArg diagonal (funext fun i => ?_)
  rw [latticeDatum_gl_root, AddMonoidHom.neg_apply, coroot_single]
  by_cases h : i = lowIdx p
  · simp [h]
  · by_cases h' : i = highIdx p <;> simp [h, h']

/-- The entries of the positive block as matrices. -/
theorem of_glBlock_true (a b : Fin n) : (Matrix.of fun u i => glBlock x n true i u a b) =
    (if a = b then diagonal fun i => if i = a then (x : k) else 1 else 0) +
      if b < a then ((x : k) - ↑x⁻¹) • single a b 1 else 0 := by
  ext u i
  rw [Matrix.of_apply, glBlock_true_apply, Matrix.add_apply]
  congr 1
  · by_cases h : a = b <;> by_cases hu : u = i <;> simp [h, hu, eq_comm]
  · by_cases h : b < a
    · simp [h, single_apply]
      grind
    · simp [h]
      grind

/-- The entries of the negative block as matrices. -/
theorem of_glBlock_false (a b : Fin n) : (Matrix.of fun u i => glBlock x n false i u a b) =
    (if a = b then diagonal fun i => if i = a then (↑x⁻¹ : k) else 1 else 0) +
      if a < b then ((↑x⁻¹ : k) - x) • single a b 1 else 0 := by
  ext u i
  rw [Matrix.of_apply, glBlock_false_apply, Matrix.add_apply]
  congr 1
  · by_cases h : a = b <;> by_cases hu : u = i <;> simp [h, hu, eq_comm]
  · by_cases h : a < b
    · simp [h, single_apply]
      grind
    · simp [h]
      grind

/-- The step up the rows. -/
theorem glBlock_true_highIdx (p : Fin (n - 1)) (b : Fin n) :
    (Matrix.of fun u i => glBlock x n true i u (highIdx p) b) =
      single (highIdx p) (lowIdx p) 1 * (Matrix.of fun u i => glBlock x n true i u (lowIdx p) b) -
        (↑x⁻¹ : k) • ((Matrix.of fun u i => glBlock x n true i u (lowIdx p) b) *
          single (highIdx p) (lowIdx p) 1) +
      if highIdx p = b then kMat x (-(gl n).latticeDatum.root p) *
        Matrix.of fun u i => glBlock x n true i u (lowIdx p) (lowIdx p) else 0 := by
  have hp : (lowIdx p : ℕ) = p ∧ (highIdx p : ℕ) = p + 1 := ⟨rfl, rfl⟩
  rw [kMat_neg_root]
  simp only [of_glBlock_true]
  rcases lt_trichotomy b (lowIdx p) with h | h | h
  · have h1 : b < highIdx p := by rw [Fin.lt_def] at h ⊢; omega
    simp [h, h1, h.ne', h1.ne', h1.ne]
  · subst h
    have h1 : lowIdx p < highIdx p := by rw [Fin.lt_def]; omega
    simp only [highIdx_ne_lowIdx, h1, lt_irrefl, if_true, if_false, zero_add, add_zero]
    ext u i
    rw [Matrix.sub_apply, mul_diagonal, Matrix.smul_apply, Matrix.smul_apply, diagonal_mul]
    by_cases hu : highIdx p = u ∧ lowIdx p = i
    · obtain ⟨rfl, rfl⟩ := hu
      simp
    · simp [hu]
  · have h0 : ¬ b < highIdx p := by rw [Fin.lt_def] at h ⊢; omega
    simp only [h0, h.ne, h.not_gt, if_true, if_false, lt_irrefl, add_zero, mul_zero, zero_mul,
      smul_zero, sub_zero, zero_add, diagonal_mul_diagonal]
    refine if_congr Iff.rfl (congrArg diagonal (funext fun i => ?_)) rfl
    by_cases hi : i = lowIdx p
    · simp [hi]
    · simp [hi]

/-- The step down the rows. -/
theorem glBlock_false_lowIdx (p : Fin (n - 1)) (b : Fin n) :
    (Matrix.of fun u i => glBlock x n false i u (lowIdx p) b) =
      (((x ^ ((if b = lowIdx p then 1 else 0) - if b = highIdx p then 1 else 0 : ℤ) : kˣ) : k) •
        (single (lowIdx p) (highIdx p) 1 *
          Matrix.of fun u i => glBlock x n false i u (highIdx p) b) +
        (if lowIdx p = b then Matrix.of fun u i => glBlock x n false i u (highIdx p) (highIdx p)
          else 0) - (Matrix.of fun u i => glBlock x n false i u (highIdx p) b) *
            single (lowIdx p) (highIdx p) 1) * kMat x (-(gl n).latticeDatum.root p) := by
  have hp : (lowIdx p : ℕ) = p ∧ (highIdx p : ℕ) = p + 1 := ⟨rfl, rfl⟩
  rw [kMat_neg_root]
  simp only [of_glBlock_false]
  rcases lt_trichotomy b (highIdx p) with h | h | h
  · have h0 : ¬ lowIdx p < b := by rw [Fin.lt_def] at h ⊢; omega
    simp only [h0, h.ne', h.not_gt, if_true, if_false, lt_irrefl, add_zero, mul_zero, zero_mul,
      smul_zero, sub_zero, zero_add, ite_mul, diagonal_mul_diagonal]
    refine if_congr Iff.rfl (congrArg diagonal (funext fun i => ?_)) rfl
    by_cases hi : i = lowIdx p
    · simp [hi]
    · by_cases hi' : i = highIdx p <;> simp [hi, hi']
  · subst h
    have h1 : lowIdx p < highIdx p := by rw [Fin.lt_def]; omega
    simp only [highIdx_ne_lowIdx, lowIdx_ne_highIdx, h1, lt_irrefl, if_true, if_false, zero_add,
      add_zero]
    ext u i
    simp only [Matrix.sub_apply, mul_diagonal, Matrix.smul_apply, diagonal_mul]
    by_cases hu : lowIdx p = u ∧ highIdx p = i
    · obtain ⟨rfl, rfl⟩ := hu
      simp
      field_simp
    · simp [hu]
  · have h1 : lowIdx p < b := by rw [Fin.lt_def] at h ⊢; omega
    simp [h, h1, h1.ne, h.ne, h.ne', h1.ne']
    ext u i
    rw [mul_diagonal]
    by_cases hi : b = i
    · subst hi
      simp [h.ne', h1.ne']
    · simp [hi]

end Blocks

variable (n : ℕ)

/-- The vector representation of the generic quantum group of `GL_n` as endomorphisms. -/
def genericVectorEnd : Uq (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (Fin n → RatFunc ℚ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (genericVectorRep n)

/-- The torus form of `GL_n`. -/
def glTorusForm (μ ν : (Fin n → ℤ) →+ ℤ) : (RatFunc ℚ)ˣ :=
  genericParameter ℚ ^ ∑ a, μ (Pi.single a 1) * ν (Pi.single a 1)

/-- This is a torus form. -/
theorem isTorusForm_glTorusForm :
    Uq.IsTorusForm (genericParameter ℚ) (gl n).latticeDatum (glTorusForm n) where
  add_left μ ν x := by
    rw [glTorusForm, glTorusForm, glTorusForm, ← _root_.zpow_add]
    congr 1
    simp [add_mul, Finset.sum_add_distrib]
  symm x y := by simp [glTorusForm, mul_comm]
  root_left i x := by
    rw [glTorusForm]
    congr 1
    simp only [latticeDatum_root, latticeDatum_pairing, show (gl n).cartan.d i = 1 from rfl,
      Nat.cast_one, one_smul]
    have h : ∀ a, (gl n).coroot i (Pi.single a 1) = (gl n).root i a := fun a => by
      simp [gl, Pi.single_apply, eq_comm]
    have hx : ∀ w : Fin n → ℤ, x w = ∑ a, w a * x (Pi.single a 1) := fun w => by
      conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← smul_eq_mul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hx]
    simp [h]
  separating x y h := by
    refine AddMonoidHom.functions_ext' _ _ _ fun a => AddMonoidHom.ext_int ?_
    have := h (Pi.evalAddMonoidHom (fun _ => ℤ) a)
    simp only [glTorusForm, Pi.evalAddMonoidHom_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    have hinf : ¬ IsOfFinOrder (genericParameter ℚ) := fun hf => by
      obtain ⟨r, hr, hr'⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
      exact genericParameter_pow_ne_one ℚ hr.ne' hr'
    simpa using injective_zpow_iff_not_isOfFinOrder.mpr hinf this

/-- The standard basis vectors are weight vectors. -/
theorem single_mem_torusWeightSpace (a : Fin n) :
    Pi.single a 1 ∈ Uq.torusWeightSpace (glTorusForm n) (genericVectorEnd n)
      (Pi.evalAddMonoidHom (fun _ => ℤ) a) := by
  refine Uq.mem_torusWeightSpace.2 fun μ => ?_
  have h : genericVectorEnd n (Uq.K (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum μ) =
      Matrix.toLin' (kMat (genericParameter ℚ) μ) := by
    rw [genericVectorEnd, AlgHom.comp_apply, genericVectorRep_K, map_kMat, map_laurentUnit]
    rfl
  rw [h, Matrix.toLin'_apply, kMat, Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul,
    smul_eq_mul, mul_one]
  simp [glTorusForm, Pi.single_apply]

/-- The vector representation is of type one. -/
theorem isTypeOne_genericVectorEnd : Uq.IsTypeOne (glTorusForm n) (genericVectorEnd n) := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem (Pi.evalAddMonoidHom _ a) ?_
  rw [← mul_one (v a), ← smul_eq_mul, Pi.single_smul]
  exact Submodule.smul_mem _ _ (single_mem_torusWeightSpace n a)

/-- The generic quantum group of `GL_n`. -/
abbrev GenericGl := Uq (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum

/-- The generic parameter is not a root of unity. -/
theorem generic_pow_ne_one (m : ℕ) (hm : m ≠ 0) : genericParameter ℚ ^ m ≠ 1 :=
  genericParameter_pow_ne_one ℚ hm

open Classical in
/-- The two L-operators of the vector representation, `(π ⊗ 1) R` and `(π ⊗ 1) R₂₁⁻¹`. -/
def vectorLeg : Bool → Module.End (RatFunc ℚ) (Fin n → RatFunc ℚ) ⊗[RatFunc ℚ] GenericGl n
  | true => Uq.lPlusOp (isTorusForm_glTorusForm n) (isTypeOne_genericVectorEnd n)
  | false => Ring.inverse (Uq.lMinusOp (isTorusForm_glTorusForm n) (isTypeOne_genericVectorEnd n))

/-- The L-operators are invertible. -/
theorem isUnit_vectorLeg (σ : Bool) : IsUnit (vectorLeg n σ) := by
  classical
  cases σ
  · exact (Uq.isUnit_lMinusOp (gl n).isFiniteType (generic_pow_ne_one) _ _).ringInverse
  · exact Uq.isUnit_lPlusOp (gl n).isFiniteType (generic_pow_ne_one) _ _

/-- The L-operators exchange the coproduct with its opposite. -/
theorem vectorLeg_mul_comul (σ : Bool) (x : GenericGl n) :
    vectorLeg n σ * Algebra.TensorProduct.map (genericVectorEnd n) (AlgHom.id _ _)
        (Coalgebra.comul (R := RatFunc ℚ) x) =
      Algebra.TensorProduct.map (genericVectorEnd n) (AlgHom.id _ _)
        (TensorProduct.comm _ _ _ (Coalgebra.comul (R := RatFunc ℚ) x)) * vectorLeg n σ := by
  classical
  cases σ
  · exact Uq.inverse_lMinusOp_mul_comul (gl n).isFiniteType generic_pow_ne_one _ _ x
  · exact Uq.lPlusOp_mul_comul (gl n).isFiniteType generic_pow_ne_one _ _ x

/-- The coproduct of the L-operators. -/
theorem comul_vectorLeg (σ : Bool) :
    Algebra.TensorProduct.map (AlgHom.id (RatFunc ℚ) (Module.End (RatFunc ℚ) (Fin n → RatFunc ℚ)))
        (Bialgebra.comulAlgHom (RatFunc ℚ) (GenericGl n)) (vectorLeg n σ) =
      Uq.legOneThree _ _ _ (vectorLeg n σ) * Uq.legOneTwo _ _ _ (vectorLeg n σ) := by
  classical
  cases σ
  · exact Uq.comul_inverse_lMinusOp (gl n).isFiniteType generic_pow_ne_one _ _
  · exact Uq.comul_lPlusOp (gl n).isFiniteType generic_pow_ne_one _ _

/-- The entry at `(a, b)` is the coefficient of `v_b` in the value of the L-operator at `v_a`. -/
def genericLOp (σ : Bool) : Matrix (Fin n) (Fin n) (GenericGl n) :=
  (legEntries (RatFunc ℚ) n (GenericGl n) (vectorLeg n σ))ᵀ

/-- The entries have the coproduct of matrix coefficients. -/
theorem comul_genericLOp (σ : Bool) (a b : Fin n) :
    Coalgebra.comul (R := RatFunc ℚ) (genericLOp n σ a b) =
      ∑ m, genericLOp n σ a m ⊗ₜ genericLOp n σ m b := by
  have h := congrArg (legEntries (RatFunc ℚ) n _) (comul_vectorLeg n σ)
  rw [map_mul, ← legEntries_map, ← legEntries_map, ← legEntries_map] at h
  have h' := congrFun (congrFun h b) a
  rw [Matrix.mul_apply] at h'
  simpa [genericLOp] using h'

/-- The counit of the entries. -/
theorem counit_genericLOp (σ : Bool) (a b : Fin n) :
    Coalgebra.counit (R := RatFunc ℚ) (genericLOp n σ a b) = if a = b then 1 else 0 := by
  let E : Matrix (Fin n) (Fin n) (RatFunc ℚ) :=
    Matrix.of fun a b => Coalgebra.counit (genericLOp n σ b a)
  have hu : IsUnit (legEntries (RatFunc ℚ) n (GenericGl n) (vectorLeg n σ)) :=
    (isUnit_vectorLeg n σ).map (legEntries (RatFunc ℚ) n (GenericGl n)).toRingHom
  have h : legEntries (RatFunc ℚ) n (GenericGl n) (vectorLeg n σ) *
      E.map (algebraMap (RatFunc ℚ) (GenericGl n)) =
        legEntries (RatFunc ℚ) n (GenericGl n) (vectorLeg n σ) * 1 := by
    ext b a
    have e := congrArg (TensorProduct.lid (RatFunc ℚ) (GenericGl n))
      (Coalgebra.rTensor_counit_comul (R := RatFunc ℚ) (genericLOp n σ a b))
    rw [comul_genericLOp] at e
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at e
    rw [Matrix.mul_one, Matrix.mul_apply]
    simp only [Matrix.map_apply, E, Matrix.of_apply, ← Algebra.commutes, ← Algebra.smul_def]
    exact e
  have h' := congrFun (congrFun (hu.mul_left_cancel h) b) a
  have h'' := congrArg (Bialgebra.counitAlgHom (RatFunc ℚ) (GenericGl n)) h'
  rw [Matrix.one_apply, apply_ite (Bialgebra.counitAlgHom (RatFunc ℚ) (GenericGl n)), map_one,
    map_zero] at h''
  exact ((Bialgebra.counitAlgHom (RatFunc ℚ) (GenericGl n)).commutes _).symm.trans
    (h''.trans (if_congr eq_comm rfl rfl))

/-- The exchange of the entries with a coproduct. -/
theorem genericLOp_exchange (σ : Bool) {ι : Type*} (s : Finset ι) (l r : ι → GenericGl n)
    {x : GenericGl n} (hx : Coalgebra.comul (R := RatFunc ℚ) x = ∑ i ∈ s, l i ⊗ₜ r i)
    (a d : Fin n) :
    ∑ c, ∑ i ∈ s, genericVectorRep n (l i) c a • (genericLOp n σ c d * r i) =
      ∑ c, ∑ i ∈ s, genericVectorRep n (r i) d c • (l i * genericLOp n σ a c) := by
  have h := congrArg (legEntries (RatFunc ℚ) n _) (vectorLeg_mul_comul n σ x)
  rw [map_mul, map_mul, hx] at h
  have h' := congrFun (congrFun h d) a
  rw [Matrix.mul_apply, Matrix.mul_apply] at h'
  simpa [genericLOp, genericVectorEnd, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul] using h'

/-- The value of `K_μ` on the vector representation. -/
theorem genericVectorRep_K' (μ : (Fin n → ℤ) →+ ℤ) :
    genericVectorRep n (Uq.K (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum μ) =
      kMat (genericParameter ℚ) μ := by
  rw [genericVectorRep_K, map_kMat, map_laurentUnit]

/-- The value of `F_p` on the vector representation. -/
theorem genericVectorRep_F' (p : Fin (n - 1)) :
    genericVectorRep n (Uq.F (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p) =
      Matrix.single (highIdx p) (lowIdx p) 1 := by
  have h := genericVectorRep_F p 1
  rwa [dividedPower_one, map_fMat] at h

/-- The value of `E_p` on the vector representation. -/
theorem genericVectorRep_E' (p : Fin (n - 1)) :
    genericVectorRep n (Uq.E (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p) =
      Matrix.single (lowIdx p) (highIdx p) 1 := by
  have h := genericVectorRep_E p 1
  rwa [dividedPower_one, map_eMat] at h

/-- The recursion up the rows. -/
theorem genericLOp_highIdx (σ : Bool) (p : Fin (n - 1)) (d : Fin n) :
    genericLOp n σ (highIdx p) d =
      Uq.F _ _ _ p * genericLOp n σ (lowIdx p) d -
        (RatFunc.X : RatFunc ℚ)⁻¹ • (genericLOp n σ (lowIdx p) d * Uq.F _ _ _ p) +
        if highIdx p = d then
          Uq.K _ _ _ (-(gl n).latticeDatum.root p) * genericLOp n σ (lowIdx p) (lowIdx p)
        else 0 := by
  have h := genericLOp_exchange n σ {true, false}
    (fun i => bif i then Uq.F _ _ _ p else Uq.K _ _ _ (-(gl n).latticeDatum.root p))
    (fun i => bif i then 1 else Uq.F _ _ _ p) (x := Uq.F _ _ _ p)
    ((Uq.comul_F p).trans (by simp)) (lowIdx p) d
  simp [genericVectorRep_F', genericVectorRep_K', kMat, Matrix.single_apply, Matrix.diagonal_apply,
    latticeDatum_gl_root, -latticeDatum_root, Finset.sum_add_distrib, Matrix.one_apply,
    coroot_single, ite_and] at h
  rw [latticeDatum_gl_root, sub_add_eq_add_sub, eq_sub_iff_add_eq, h]

/-- The recursion down the rows. -/
theorem genericLOp_lowIdx (σ : Bool) (p : Fin (n - 1)) (d : Fin n) :
    genericLOp n σ (lowIdx p) d =
      ((RatFunc.X : RatFunc ℚ) ^
          ((if d = lowIdx p then 1 else 0) - if d = highIdx p then 1 else 0 : ℤ) •
        (Uq.E _ _ _ p * genericLOp n σ (highIdx p) d) +
        (if lowIdx p = d then genericLOp n σ (highIdx p) (highIdx p) else 0) -
        genericLOp n σ (highIdx p) d * Uq.E _ _ _ p) *
          Uq.K _ _ _ (-(gl n).latticeDatum.root p) := by
  have h := genericLOp_exchange n σ {true, false}
    (fun i => bif i then Uq.E _ _ _ p else 1)
    (fun i => bif i then Uq.K _ _ _ ((gl n).latticeDatum.root p) else Uq.E _ _ _ p)
    (x := Uq.E _ _ _ p) ((Uq.comul_E p).trans (by simp)) (highIdx p) d
  simp [genericVectorRep_E', genericVectorRep_K', kMat, Matrix.single_apply, Matrix.diagonal_apply,
    latticeDatum_gl_root, -latticeDatum_root, Finset.sum_add_distrib, Matrix.one_apply,
    coroot_single, ite_and] at h
  rw [latticeDatum_gl_root, ← eq_sub_iff_add_eq.2 h, mul_assoc, Uq.K_mul_K, add_neg_cancel,
    Uq.K_zero, mul_one]

/-- The first row of the first L-operator. -/
theorem genericLOp_true_first {a : Fin n} (ha : (a : ℕ) = 0) (b : Fin n) :
    genericLOp n true a b =
      if a = b then Uq.K _ _ _ (Pi.evalAddMonoidHom (fun _ => ℤ) a) else 0 := by
  classical
  rw [genericLOp, Matrix.transpose_apply, legEntries_apply, vectorLeg,
    ← Uq.rTensor_applyₗ_eq_legEval, Uq.rTensor_applyₗ_lPlusOp (gl n).isFiniteType
      generic_pow_ne_one _ _ (single_mem_torusWeightSpace n a) fun p => ?_]
  · simp [Pi.single_apply, eq_comm]
  · have h : a ≠ highIdx p := fun h => by simp [h, highIdx] at ha
    rw [genericVectorEnd, AlgHom.comp_apply, genericVectorRep_E']
    ext c
    simp [h.symm]

/-- The last row of the second L-operator. -/
theorem genericLOp_false_last {a : Fin n} (ha : (a : ℕ) + 1 = n) (b : Fin n) :
    genericLOp n false a b =
      if a = b then Uq.K _ _ _ (-Pi.evalAddMonoidHom (fun _ => ℤ) a) else 0 := by
  classical
  rw [genericLOp, Matrix.transpose_apply, legEntries_apply, vectorLeg,
    Uq.legEval_inverse_lMinusOp (gl n).isFiniteType generic_pow_ne_one _ _
      (single_mem_torusWeightSpace n a) fun p => ?_]
  · simp [Pi.single_apply, eq_comm]
  · have h : a ≠ lowIdx p := fun h => by have := p.isLt; simp [h, lowIdx] at ha; omega
    rw [genericVectorEnd, AlgHom.comp_apply, genericVectorRep_F']
    ext c
    simp [h.symm]

/-- Induction up the rows. -/
theorem rowInduction {P : Fin n → Prop} (h₀ : ∀ a : Fin n, (a : ℕ) = 0 → P a)
    (h : ∀ p : Fin (n - 1), P (lowIdx p) → P (highIdx p)) (a : Fin n) : P a := by
  obtain ⟨a, ha⟩ := a
  induction a with
  | zero => exact h₀ _ rfl
  | succ a ih => exact h ⟨a, by omega⟩ (ih (by omega))

/-- Induction down the rows. -/
theorem rowInduction_down {P : Fin n → Prop} (h₀ : ∀ a : Fin n, (a : ℕ) + 1 = n → P a)
    (h : ∀ p : Fin (n - 1), P (highIdx p) → P (lowIdx p)) (a : Fin n) : P a := by
  obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) + 1 + m = n := ⟨n - (a + 1), by omega⟩
  induction m generalizing a with
  | zero => exact h₀ a hm
  | succ m ih => exact h ⟨a, by omega⟩ (ih ⟨a + 1, by omega⟩ (by simp only; omega))

/-- The `E_p` are integral. -/
theorem genericGl_E_mem (p : Fin (n - 1)) :
    Uq.E (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p ∈
      Uq.lusztigForm ℤ ℚ (gl n).latticeDatum := by
  simpa using Uq.dividedPower_E_mem_lusztigForm (R := (gl n).latticeDatum) p 1

/-- The `F_p` are integral. -/
theorem genericGl_F_mem (p : Fin (n - 1)) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p ∈
      Uq.lusztigForm ℤ ℚ (gl n).latticeDatum := by
  simpa using Uq.dividedPower_F_mem_lusztigForm (R := (gl n).latticeDatum) p 1

/-- Powers of the parameter keep the integral form. -/
theorem genericGl_zpow_smul_mem {x : GenericGl n}
    (hx : x ∈ Uq.lusztigForm ℤ ℚ (gl n).latticeDatum) (m : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ m • x ∈ Uq.lusztigForm ℤ ℚ (gl n).latticeDatum := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (gl n).latticeDatum
  have h : algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) ((laurentUnit ℤ ℚ ^ m : _ˣ) : _) =
      (RatFunc.X : RatFunc ℚ) ^ m := by
    have := congrArg Units.val (map_zpow (Units.map (algebraMap (laurentSubalgebra ℤ ℚ)
      (RatFunc ℚ) : laurentSubalgebra ℤ ℚ →* RatFunc ℚ)) (laurentUnit ℤ ℚ) m)
    rw [map_laurentUnit, Units.val_zpow_eq_zpow_val] at this
    exact this
  rw [← h, algebraMap_smul]
  exact Subalgebra.smul_mem _ hx _

/-- The entries of the L-operators lie in Lusztig's integral form. -/
theorem genericLOp_mem (σ : Bool) (a b : Fin n) :
    genericLOp n σ a b ∈ Uq.lusztigForm ℤ ℚ (gl n).latticeDatum := by
  cases σ
  · refine rowInduction_down n (P := fun a => ∀ b, genericLOp n false a b ∈
      Uq.lusztigForm ℤ ℚ (gl n).latticeDatum) (fun a ha b => ?_) (fun p h b => ?_) a b
    · rw [genericLOp_false_last n ha]
      split_ifs
      exacts [Uq.K_mem_lusztigForm _, zero_mem _]
    · rw [genericLOp_lowIdx]
      have hE := genericGl_E_mem n p
      refine mul_mem (sub_mem (add_mem (genericGl_zpow_smul_mem n (mul_mem hE (h b)) _) ?_)
        (mul_mem (h b) hE)) (Uq.K_mem_lusztigForm _)
      split_ifs
      exacts [h _, zero_mem _]
  · refine rowInduction n (P := fun a => ∀ b, genericLOp n true a b ∈
      Uq.lusztigForm ℤ ℚ (gl n).latticeDatum) (fun a ha b => ?_) (fun p h b => ?_) a b
    · rw [genericLOp_true_first n ha]
      split_ifs
      exacts [Uq.K_mem_lusztigForm _, zero_mem _]
    · rw [genericLOp_highIdx, ← _root_.zpow_neg_one]
      refine add_mem (sub_mem (mul_mem (genericGl_F_mem n p) (h b))
        (genericGl_zpow_smul_mem n (mul_mem (h b) (genericGl_F_mem n p)) _)) ?_
      split_ifs
      exacts [mul_mem (Uq.K_mem_lusztigForm _) (h _), zero_mem _]

/-- The values of the L-operators on the vector representation are the blocks of the R-matrix. -/
theorem genericVectorRep_genericLOp (σ : Bool) (a b : Fin n) :
    genericVectorRep n (genericLOp n σ a b) =
      Matrix.of fun u i => glBlock (genericParameter ℚ) n σ i u a b := by
  cases σ
  · refine rowInduction_down n (P := fun a => ∀ b, genericVectorRep n (genericLOp n false a b) =
      Matrix.of fun u i => glBlock (genericParameter ℚ) n false i u a b)
      (fun a ha b => ?_) (fun p h b => ?_) a b
    · rw [genericLOp_false_last n ha, apply_ite (genericVectorRep n), map_zero,
        genericVectorRep_K', kMat_neg_eval, of_glBlock_false,
        if_neg (c := a < b) (by simp only [Fin.lt_def]; omega), add_zero]
    · rw [genericLOp_lowIdx, glBlock_false_lowIdx, map_mul, map_sub, map_add, map_smul, map_mul,
        map_mul, apply_ite (genericVectorRep n), map_zero, h, h, genericVectorRep_E',
        genericVectorRep_K', Units.val_zpow_eq_zpow_val]
      rfl
  · refine rowInduction n (P := fun a => ∀ b, genericVectorRep n (genericLOp n true a b) =
      Matrix.of fun u i => glBlock (genericParameter ℚ) n true i u a b)
      (fun a ha b => ?_) (fun p h b => ?_) a b
    · rw [genericLOp_true_first n ha, apply_ite (genericVectorRep n), map_zero,
        genericVectorRep_K', kMat_eval, of_glBlock_true,
        if_neg (c := b < a) (by simp [Fin.lt_def, ha]), add_zero]
    · rw [genericLOp_highIdx, glBlock_true_highIdx, map_add, map_sub, map_smul, map_mul, map_mul,
        apply_ite (genericVectorRep n), map_zero, map_mul, h, h, genericVectorRep_F',
        genericVectorRep_K']
      simp

end QuantumGroup.QuiverFrobenius
