/-
The L-operators of Lusztig's quantum group of `GL_n` at any parameter.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LOperatorGeneric

/-!
# The L-operators of `U_q(gl_n)`

The two L-operators of the vector representation have entries in Lusztig's integral form, so they
exist at every complex number `q ≠ 0`, also at a root of unity.

## Main results

* `QuantumGroup.QuiverFrobenius.restrictedLOp`: the two matrices, with their coproduct and counit
  and with their values on the vector representation and its dual.
* `QuantumGroup.QuiverFrobenius.rMat_mul_restrictedLOp`: their exchange relations.
* `QuantumGroup.QuiverFrobenius.detLambdaHom_eq_act_restrictedLOp`: they act on
  `D_q(Mat(Q, d))°` by the block homomorphisms.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

/-- Ring homomorphisms take blocks of the R-matrix to such blocks. -/
theorem map_glBlock_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Rˣ) {n : ℕ}
    (σ : Bool) (i u a b : Fin n) :
    f (glBlock x n σ i u a b) = glBlock (Units.map (f : R →* S) x) n σ i u a b := by
  have h : ∀ (y : Rˣ) (w z : Fin n × Fin n),
      f (glRMatrix y n w z) = glRMatrix (Units.map (f : R →* S) y) n w z := fun y w z => by
    simp only [glRMatrix, Matrix.of_apply, map_add, apply_ite f, map_one, map_zero, map_sub]
    rfl
  cases σ
  · exact (h _ _ _).trans (by rw [map_inv]; rfl)
  · exact h _ _ _

variable (n : ℕ)

/-- The L-operators with entries in Lusztig's integral form. -/
def integralLOp (σ : Bool) : Matrix (Fin n) (Fin n) (Uq.lusztigForm ℤ ℚ (gl n).latticeDatum) :=
  Matrix.of fun a b => ⟨genericLOp n σ a b, genericLOp_mem n σ a b⟩

/-- The exchange of two integral L-operators. -/
theorem integralLOp_exchange (σ τ : Bool) (i a j b : Fin n) :
    ∑ c, ∑ m, glBlock (laurentUnit ℤ ℚ) n τ i c a m •
        (integralLOp n σ c j * integralLOp n τ m b) =
      ∑ c, ∑ m, glBlock (laurentUnit ℤ ℚ) n τ c j m b •
        (integralLOp n τ a m * integralLOp n σ i c) := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (gl n).latticeDatum
  have h := genericLOp_exchange n σ Finset.univ (genericLOp n τ a) (fun m => genericLOp n τ m b)
    (comul_genericLOp n τ a b) i j
  simp only [genericVectorRep_genericLOp, Matrix.of_apply] at h
  have hx : ∀ i c a m : Fin n, glBlock (genericParameter ℚ) n τ i c a m =
      algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (glBlock (laurentUnit ℤ ℚ) n τ i c a m) :=
    fun i c a m => by rw [map_glBlock_apply, map_laurentUnit]
  simp only [hx, algebraMap_smul] at h
  refine Subtype.ext ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Subalgebra.coe_mul]
  exact h

variable (q : ℂˣ)

/-- The L-operators of the restricted quantum group of `GL_n`. -/
def restrictedLOp (σ : Bool) :
    Matrix (Fin n) (Fin n) (RestrictedUq (gl n).latticeDatum ℂ q) :=
  (integralLOp n σ).map (RestrictedUq.ofLusztigForm _ ℂ q)

variable {n}

/-- The coproduct of the entries. -/
theorem comul_restrictedLOp (σ : Bool) (a b : Fin n) :
    Coalgebra.comul (R := ℂ) (restrictedLOp n q σ a b) =
      ∑ m, restrictedLOp n q σ a m ⊗ₜ restrictedLOp n q σ m b :=
  RestrictedUq.comul_tmul _ ℂ q Finset.univ (integralLOp n σ a) (fun m => integralLOp n σ m b) 1 _
    (comul_genericLOp n σ a b)

/-- The counit of the entries. -/
theorem counit_restrictedLOp (σ : Bool) (a b : Fin n) :
    Coalgebra.counit (R := ℂ) (restrictedLOp n q σ a b) = (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
  refine (RestrictedUq.counit_tmul _ ℂ q 1 (integralLOp n σ a b) (if a = b then 1 else 0)
    ((counit_genericLOp n σ a b).trans (by split_ifs <;> rfl))).trans ?_
  rw [mul_one, Matrix.one_apply]
  split_ifs
  exacts [map_one _, map_zero _]

/-- The values on the vector representation. -/
theorem vectorRep_restrictedLOp (σ : Bool) (a b u i : Fin n) :
    vectorRep n q (restrictedLOp n q σ a b) u i = glBlock q n σ i u a b := by
  let := specializationAlgebra ℂ q
  have h := RestrictedUq.matrixRep_one_tmul _ (genericVectorRep n)
    (fun p m => mem_integralMatrices.mpr ⟨_, (genericVectorRep_E p m).symm⟩)
    (fun p m => mem_integralMatrices.mpr ⟨_, (genericVectorRep_F p m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericVectorRep_K μ).symm⟩) ℂ q (integralLOp n σ a b)
    (Matrix.of fun u i => glBlock (laurentUnit ℤ ℚ) n σ i u a b)
    ((genericVectorRep_genericLOp n σ a b).trans (Matrix.ext fun u i => by
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, map_glBlock_apply, map_laurentUnit]))
  refine (congrFun (congrFun h u) i).trans ?_
  rw [Matrix.map_apply, Matrix.of_apply, map_glBlock_apply, map_specialization_laurentUnit ℂ q]

/-- The exchange of two L-operators. -/
theorem restrictedLOp_exchange (σ τ : Bool) (i a j b : Fin n) :
    ∑ c, ∑ m, glBlock q n τ i c a m • (restrictedLOp n q σ c j * restrictedLOp n q τ m b) =
      ∑ c, ∑ m, glBlock q n τ c j m b • (restrictedLOp n q τ a m * restrictedLOp n q σ i c) := by
  have h := congrArg (RestrictedUq.ofLusztigForm _ ℂ q) (integralLOp_exchange n σ τ i a j b)
  have hq : Units.map (RestrictedUq.specializationHom ℂ q : laurentSubalgebra ℤ ℚ →* ℂ)
    (laurentUnit ℤ ℚ) = q := map_specialization_laurentUnit ℂ q
  simp only [map_sum, RestrictedUq.ofLusztigForm_smul, map_mul, map_glBlock_apply, hq] at h
  exact h

/-- The values on the dual of the vector representation. -/
theorem dualVectorRep_restrictedLOp (σ : Bool) (a b l j : Fin n) :
    dualVectorRep n q (restrictedLOp n q σ a b) l j = glBlock q⁻¹ n σ l j a b := by
  let D : Matrix (Fin n) (Fin n) (Matrix (Fin n) (Fin n) ℂ) := Matrix.of fun l j =>
    Matrix.of fun a b => dualVectorRep n q (restrictedLOp n q σ a b) l j
  have h : glBlock q n σ * D = 1 := by
    refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
    have e := congrFun ((isExchangePair_vectorRep q).pairing (restrictedLOp n q σ a b)) (i, j)
    rw [kronRep_of_comul _ _ _ _ _ (comul_restrictedLOp q σ a b), counit_restrictedLOp] at e
    simp only [vecMul, dotProduct, pairVec, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.sum_apply, kroneckerMap_apply,
      vectorRep_restrictedLOp, Pi.smul_apply, smul_eq_mul] at e
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, D, Matrix.of_apply]
    refine e.trans ?_
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hD := left_inv_eq_right_inv (glBlock_inv_mul q n σ) h
  exact congrFun (congrFun (congrFun (congrFun hD.symm l) j) a) b

/-- The matrix form of the exchange: `R S₂ T₁ = T₁ S₂ R` for the images of the L-operators, unless
`S = L⁺` and `T = L⁻`. -/
theorem rMat_mul_restrictedLOp {B : Type*} [Ring B] [Algebra ℂ B]
    (f : RestrictedUq (gl n).latticeDatum ℂ q →ₐ[ℂ] B) (σ τ : Bool) (h : τ = true ∨ σ = false) :
    rMat q n * legTwo n ((restrictedLOp n q σ).map f) * legOne ((restrictedLOp n q τ).map f) n =
      legOne ((restrictedLOp n q τ).map f) n * legTwo n ((restrictedLOp n q σ).map f) *
        rMat q n := by
  rcases h with rfl | rfl
  · ext ⟨a, i⟩ ⟨b, j⟩
    have e := congrArg f (restrictedLOp_exchange q σ true i a j b)
    simp only [map_sum, map_smul, map_mul] at e
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    simp only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, Matrix.map_apply,
      ← Algebra.commutes, ← Algebra.smul_def]
    exact e
  · have e' : rMat q⁻¹ n * (legOne ((restrictedLOp n q τ).map f) n *
        legTwo n ((restrictedLOp n q false).map f)) =
        legTwo n ((restrictedLOp n q false).map f) * legOne ((restrictedLOp n q τ).map f) n *
          rMat q⁻¹ n := by
      ext ⟨i, a⟩ ⟨j, b⟩
      have e := congrArg f (restrictedLOp_exchange q τ false i a j b)
      simp only [map_sum, map_smul, map_mul] at e
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, Matrix.map_apply,
        ← Algebra.commutes, ← Algebra.smul_def]
      exact e
    have h1 : (rMat q n * rMat q⁻¹ n : Matrix _ _ B) = 1 := rMat_mul_inv q n
    have h2 : (rMat q⁻¹ n * rMat q n : Matrix _ _ B) = 1 := rMat_inv_mul q n
    generalize legTwo n ((restrictedLOp n q false).map f) = Y at e' ⊢
    generalize legOne ((restrictedLOp n q τ).map f) n = X at e' ⊢
    calc rMat q n * Y * X = rMat q n * (Y * X * rMat q⁻¹ n) * rMat q n := by
          rw [Matrix.mul_assoc _ _ (rMat q n), Matrix.mul_assoc (Y * X), h2, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = X * Y * rMat q n := by
          rw [← e', ← Matrix.mul_assoc, h1, Matrix.one_mul]

section Quiver

universe u v

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q} {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}

/-- **The block homomorphisms are the actions of the L-operators.** -/
theorem detLambdaHom_eq_act_restrictedLOp
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ) (v : Q.I₀) (σ : Bool)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) (a b : Fin (d v)) :
    detLambdaHom q Q d v σ f a b = (ρ.atVertex v).act (restrictedLOp (d v) q σ a b) f :=
  detLambdaHom_eq_act hρ v σ id Function.injective_id (fun _ _ x _ _ => ⟨x, rfl⟩)
    (restrictedLOp (d v) q σ) (comul_restrictedLOp q σ) (counit_restrictedLOp q σ)
    (fun i u a b => (vectorRep_restrictedLOp q σ a b u i).symm)
    (fun w j a b => (dualVectorRep_restrictedLOp q σ a b w j).symm) f a b

end Quiver

end QuantumGroup.QuiverFrobenius
