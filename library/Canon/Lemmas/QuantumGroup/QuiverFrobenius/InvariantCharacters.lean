/-
The invariant characters of the reflection equation algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.QuantumMomentMap

/-!
# The characters of `O_q(GL_n)` in `Rep_q(GL_n)`

A character of the reflection equation algebra `O_q(GL_n)` is a morphism in `Rep_q(GL_n)` if the
quantum group of `GL_n` acts trivially on its values.

* `QuantumGroup.QuiverFrobenius.invariantCharacter_iff`: these are the characters that take the
  matrix of generators to a scalar matrix.
* `QuantumGroup.QuiverFrobenius.existsUnique_scalarCharacter`: there is one for every nonzero
  scalar.
-/

open Matrix
open scoped Coalgebra

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

variable {n : ℕ} {q : ℂˣ}

/-- A matrix that commutes with those of the vector representation is a scalar matrix. -/
theorem exists_eq_smul_of_commute_vectorRep {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ h, Commute (vectorRep n q h) M) : ∃ c : ℂ, M = c • 1 := by
  have hE p : Commute (single (lowIdx p) (highIdx p) (1 : ℂ)) M := by
    simpa only [vectorRep_E, eMat] using hM (RestrictedUq.E _ ℂ q p 1)
  have hF p : Commute (single (highIdx p) (lowIdx p) (1 : ℂ)) M := by
    simpa only [vectorRep_F, fMat] using hM (RestrictedUq.F _ ℂ q p 1)
  obtain _ | n := n
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hd (i : Fin (n + 1)) : M i i = M 0 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (diag_eq_of_commute_single (hF i)).trans ih
  refine ⟨M 0 0, Matrix.ext fun i j => ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · simp [hd]
  rw [Matrix.smul_apply, one_apply_ne hij, smul_zero]
  obtain rfl | ⟨p, rfl⟩ := Fin.eq_zero_or_eq_succ j
  · obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 hij
    exact col_eq_zero_of_commute_single (hE ⟨0, p.pos⟩) hij
  · exact col_eq_zero_of_commute_single (hF p) hij

/-- Every nonzero scalar matrix is the value of exactly one character of `O_q(GL_n)`. -/
theorem existsUnique_scalarCharacter (ξ : ℂˣ) :
    ∃! χ : ReflectionAlgebra q n →ₐ[ℂ] ℂ, (reflGen q n).map χ = (ξ : ℂ) • 1 := by
  have h : IsReflection q ((ξ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    simp [IsReflection, legOne, legTwo, smul_kronecker, kronecker_smul]
  refine ⟨reflectionLift _ ((↑ξ⁻¹ : ℂ) • 1) h (by simp [smul_smul]) (by simp [smul_smul]),
    Matrix.ext fun i j => reflectionLift_gen _ _ _ i j, fun χ hχ => reflectionAlgHom_ext fun i j =>
      (congrFun (congrFun hχ i) j).trans (reflectionLift_gen _ _ _ i j).symm⟩

/-- **The characters of `O_q(GL_n)` in `Rep_q(GL_n)`**, those on whose values the quantum group of
`GL_n` acts trivially, are the characters that take the matrix of generators to a scalar matrix. -/
theorem invariantCharacter_iff (χ : ReflectionAlgebra q n →ₐ[ℂ] ℂ) :
    (∀ h x, χ ((glAdjointAction n q).act h x) = Coalgebra.counit (R := ℂ) h * χ x) ↔
      ∃ ξ : ℂˣ, (reflGen q n).map χ = (ξ : ℂ) • 1 := by
  have hex := isExchangePair_full n q
  obtain ⟨-, h₁, h₂⟩ := isReflection_reflGen (N := n) q
  refine ⟨fun hχ => ?_, fun ⟨ξ, hξ⟩ h x => ?_⟩
  · have e : rowCoeff ℂ (fullVectorRep n q) * ((reflGen q n).map χ).map constHom *
        colCoeff ℂ (fullDualVectorRep n q) = ((reflGen q n).map χ).map constHom :=
      Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => by
        have e := hχ h (reflGen q n i j)
        rw [glAdjointAction_act_reflGen, map_sum] at e
        simp only [map_smul] at e
        exact (coeff_conj_apply _ _ _ i j h).trans e)
    have hS := congrArg (· * rowCoeff ℂ (fullVectorRep n q)) e
    simp only [Matrix.mul_assoc, (hex.exch ℂ).s'_mul, Matrix.mul_one] at hS
    obtain ⟨c, hc⟩ := exists_eq_smul_of_commute_vectorRep (q := q) (M := ((reflGen q n).map χ)ᵀ)
      fun u => Matrix.ext fun i j => by
        have h := congrArg (fun f => f.ofConv (LusztigUq.ofRestricted _ q u))
          (congrFun (congrFun hS j) i)
        simp only [Matrix.mul_apply, rowCoeff_apply, map_apply, formHom_mul_constHom,
          constHom_mul_formHom, WithConv.ofConv_sum, LinearMap.sum_apply,
          LinearMap.smulRight_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          entryLinearMap_apply, fullVectorRep_ofRestricted, smul_eq_mul] at h
        simpa only [Matrix.mul_apply, transpose_apply, map_apply, mul_comm] using h.symm
    have hc : (reflGen q n).map χ = c • 1 := by
      rw [← transpose_transpose ((reflGen q n).map χ), hc, transpose_smul, transpose_one]
    obtain rfl | hn := eq_or_ne n 0
    · exact ⟨1, Subsingleton.elim _ _⟩
    have : NeZero n := ⟨hn⟩
    have e := congrFun (congrFun (map_mul_map_eq_one χ h₁) 0) 0
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, one_apply_eq] at e
    exact ⟨⟨c, _, e, (mul_comm _ _).trans e⟩, hc⟩
  · have key {F : Matrix (Fin n) (Fin n) (ReflectionAlgebra q n)}
        (hF : IsGaugedBy (fullVectorRep n q) (fullDualVectorRep n q) hex.adjointHom F) {c : ℂ}
        (hc : F.map χ = c • 1) (h i j) :
        χ ((glAdjointAction n q).act h (F i j)) = Coalgebra.counit (R := ℂ) h * χ (F i j) := by
      have hp := congrFun (hex.pairing h) (i, j)
      have hc' a b : χ (F a b) = c * pairVec n (a, b) := congrFun (congrFun hc a) b
      rw [glAdjointAction, hex.exists_adjointAction.choose_spec, hF.apply, map_sum, hc']
      simp only [map_smul, hc', smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      refine congrArg (c * ·) (Eq.trans ?_ hp)
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hξ' : (reflInv q n).map χ = ((ξ⁻¹ : ℂˣ) : ℂ) • 1 := by
      have e := map_mul_map_eq_one χ h₁
      rw [hξ, Matrix.smul_mul, Matrix.one_mul] at e
      rw [← e, smul_smul, Units.inv_mul, one_smul]
    have hx : x ∈ Algebra.adjoin ℂ _ := adjoin_reflGen_union ℂ q n ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction generalizing h with
    | mem x hx =>
      obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hx
      exacts [key hex.isGaugedBy_reflGen hξ h _ _, key hex.isGaugedBy_reflInv hξ' h _ _]
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, (glAdjointAction n q).act_one]
      simp [mul_comm]
    | add x y _ _ hx hy => simp only [map_add, hx, hy, mul_add]
    | mul x y _ _ hx hy =>
      rw [act_mul_eq_sum, map_sum]
      have e := congrArg (Coalgebra.counit (R := ℂ)) (Coalgebra.sum_counit_smul (ℛ ℂ h))
      simp only [map_sum, map_smul, smul_eq_mul] at e
      simp only [map_mul, hx, hy, mul_mul_mul_comm _ (χ x), ← Finset.sum_mul, e]

end QuantumGroup.QuiverFrobenius
