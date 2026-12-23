/-
The laws of an embedding of odd symplectic complexes of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Embeddings of complexes of residual fields

A matrix between two spaces of residual fields keeps the form degree and the pairing of the forms
and commutes with their differentials if and only if the map of residual fields that it gives keeps
the degree and the odd symplectic form and commutes with the differentials of the residual fields.

## Main results

* `QuantisationTheory.BVBFV.reduction_laws_of_vecMul`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  {M : Bool → W'.Res → W.Res → ℝ}

omit [Fintype ι] in
/-- A vector of one kind and component with one coordinate is homogeneous. -/
theorem componentVector_single_mem (k : Bool) (i : ι) (t : W.Res) :
    componentVector k i (Pi.single t 1) ∈ residualPart W ι (coordinateDegree W.deg (k, i, t)) :=
  fun y hy => by
    rw [componentVector_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact Pi.single_eq_of_ne (fun e => hy (by rw [← e])) _
    · rfl

/-- The differential on a vector of one kind and component. -/
theorem componentVector_vecMul_differentialMatrix (k : Bool) (i : ι) (a : W.Res → ℝ) (s : W.Res) :
    (componentVector k i a ᵥ* differentialMatrix W ι) (k, i, s) =
      ∑ r, a r * differentialMatrix W ι (k, i, r) (k, i, s) := by
  rw [Matrix.vecMul, dotProduct, sum_componentVector_mul]

/-- **The laws of an embedding.** -/
theorem reduction_laws_of_vecMul [Nonempty ι]
    (hmem : ∀ g, ∀ x ∈ residualPart W' ι g, x ᵥ* reductionMatrix W W' ι M ∈ residualPart W ι g)
    (hform : ∀ g h, ∀ x ∈ residualPart W' ι g, ∀ y ∈ residualPart W' ι h,
      coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) (y ᵥ* reductionMatrix W W' ι M) =
        coordinatePairing n W'.deg x y)
    (hd : ∀ g, ∀ x ∈ residualPart W' ι g,
      x ᵥ* reductionMatrix W W' ι M ᵥ* differentialMatrix W ι =
        x ᵥ* differentialMatrix W' ι ᵥ* reductionMatrix W W' ι M) :
    (∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) ∧
    (∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0) ∧
    (∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s) ∧
    ∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsign : ∀ d : ℤ, ((d.negOnePow : ℤ) : ℝ) ≠ 0 := fun d =>
    Int.cast_ne_zero.2 (Units.ne_zero _)
  have hrow : ∀ k t, componentVector k i (Pi.single t 1) ᵥ* reductionMatrix W W' ι M =
      componentVector k i (M k t) := fun k t => by
    rw [componentVector_vecMul]
    exact congrArg _ (funext fun r => by simp [Pi.single_apply])
  have hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0 := fun k t r hr => by
    have h := hmem _ _ (componentVector_single_mem k i t) (k, i, r) fun e => hr (by
      cases k <;> simp [coordinateDegree] at e <;> omega)
    rwa [hrow, componentVector_apply, if_pos ⟨rfl, rfl⟩] at h
  refine ⟨hdeg, fun t t' => ?_, fun t s => ?_, fun u s => ?_⟩
  · have h := hform _ _ _ (componentVector_single_mem true i t) _
      (componentVector_single_mem false i t')
    rw [hrow, hrow, coordinatePairing_componentVector, coordinatePairing_componentVector,
      if_pos ⟨by simp, rfl⟩, if_pos ⟨by simp, rfl⟩] at h
    refine mul_left_cancel₀ (a := pairingSign n (W'.deg t)) (left_ne_zero_of_mul_eq_one
      (pairingSign_mul_self _ _)) ?_
    refine Eq.trans ?_ (h.trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = W'.deg t
      · rw [hr]
      · simp [hdeg true t r hr]
    · by_cases ht : t = t'
      · simp [Pi.single_apply, ht]
      · simp [Pi.single_apply, ht, Ne.symm ht]
  · have h := congrFun (hd _ _ (componentVector_single_mem true i t)) (true, i, s)
    rw [hrow, componentVector_vecMul_differentialMatrix, vecMul_reductionMatrix_apply] at h
    simp only [componentVector_vecMul_differentialMatrix, differentialMatrix_apply, and_self,
      if_true, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ] at h
    refine mul_left_cancel₀ (hsign (coordinateDegree W'.deg (true, i, t))) ?_
    refine Eq.trans ?_ (h.trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = W'.deg t
      · rw [coordinateDegree, coordinateDegree, hr]
        ring
      · simp [hdeg true t r hr]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
  · have h := congrFun (hd _ _ (componentVector_single_mem false i u)) (false, i, s)
    rw [hrow, componentVector_vecMul_differentialMatrix, vecMul_reductionMatrix_apply] at h
    simp only [componentVector_vecMul_differentialMatrix, differentialMatrix_apply, and_self,
      if_true, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      Bool.false_eq_true, if_false] at h
    refine mul_left_cancel₀ (mul_ne_zero (hsign (coordinateDegree W'.deg (false, i, u)))
      (pow_ne_zero (n + 1 + W.deg s) (neg_ne_zero.2 (one_ne_zero (α := ℝ))))) ?_
    refine Eq.trans ?_ (h.trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = W'.deg u
      · rw [coordinateDegree, coordinateDegree, hr]
        ring
      · simp [hdeg false u r hr]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : W.deg s = W'.deg t
      · rw [ht]
        ring
      · simp [hdeg false t s ht]

end QuantisationTheory.BVBFV
