import Canon.Other.Proofs.Lemmas.Analysis.Jet.Identity
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexBraid
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexConjugator
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalExistence

/-!
# The monodromy is conjugate to the braid operators of the associator

Where no block sum is resonant, the value at the base point of the left-bracketed solution
conjugates the braid operators of the associator to the exchanged transports along the half-turns.
Both sides are holomorphic in the parameter, and their Taylor series are the two sides of the
identity at a formal parameter.

## Main definitions

* `Canon.FiniteType.KZ.braidConjugator`: the value of the left-bracketed solution.

## Main results

* `Canon.FiniteType.KZ.IsMonodromy.mul_braidConjugator`: the conjugation.
-/

open scoped TensorProduct
open Set Complex
open Canon.NilpotentODE (leftBlock leftConjugator crossingAt separatedDomain halfTurnSeries)
open Canon.LinearExpansion (mat)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ} {t : g ⊗[ℂ] g} {ℏ : ℂ}

variable (V n) in
/-- The value at the base configuration of the left-bracketed solution at parameter `ℏ`. -/
def braidConjugator (t : g ⊗[ℂ] g) (ℏ : ℂ) : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) :=
  (mat _).symm (leftConjugator n (fun a b => ℏ • rateFamily V t a b) fun k => ((k : ℕ) : ℝ))

/-- The domain of the braid operators lies in that of the left-bracketed solution. -/
theorem braidDomain_subset_separatedDomain :
    braidDomain V (n + 1) t ⊆ separatedDomain (rateFamily (n := n + 1) V t) := fun z hz => by
  refine mem_iInter.2 fun ⟨(S, S'), hd⟩ => ?_
  have h := mem_endNonResonant_blockSum (t := t) hz hd
  simp only [endNonResonant, SimplePole.nonResonantSet, mem_ofPred_eq, blockSum, map_sum] at h
  simp only [SimplePole.nonResonantSet, mem_ofPred_eq, rateFamily, ← Finset.smul_sum, smul_smul,
    mul_one_div]
  exact h

/-- The conjugator is invertible on the domain. -/
theorem isUnit_braidConjugator (hℏ : ℏ ∈ braidDomain V (n + 1) t) :
    IsUnit (braidConjugator V n t ℏ) :=
  (NilpotentODE.isUnit_leftConjugator_smul _ (NilpotentODE.natVal_mem_orderedConfigs _)
    (braidDomain_subset_separatedDomain hℏ)).map (mat _).symm

/-- The conjugator in matrices is holomorphic on the domain. -/
theorem differentiableOn_braidConjugator :
    DifferentiableOn ℂ (fun ℏ => mat _ (braidConjugator V n t ℏ)) (braidDomain V (n + 1) t) := by
  simp only [braidConjugator, AlgEquiv.apply_symm_apply]
  exact (NilpotentODE.differentiableOn_leftConjugator_smul _
    (NilpotentODE.natVal_mem_orderedConfigs _)).mono braidDomain_subset_separatedDomain

/-- The braid operator in matrices is the bracketed crossing of the chords divided by `2πi`. -/
theorem mat_assocBraid (i : Fin n) (z : ℂ) :
    mat _ (assocBraid (n := n + 1) V t i z) =
      crossingAt (rateFamily (n := n + 1) V t) (exchangeMatrix V i) i z := by
  have hl : BraidGroup.left (n := n + 1) i = i.castSucc := rfl
  have hr : BraidGroup.right (n := n + 1) i = i.succ := rfl
  have hA : mat _ ((z / (2 * Real.pi * I)) • blockSum V t (Finset.Iio i.castSucc) {i.castSucc}) =
      z • leftBlock (rateFamily (n := n + 1) V t) i := by
    simp only [leftBlock, rateFamily, blockSum, Finset.sum_singleton, map_smul, map_sum,
      Finset.smul_sum, smul_smul, mul_one_div, ← Finset.filter_gt_eq_Iio]
  have hB : mat _ ((z / (2 * Real.pi * I)) • chord V t i.castSucc i.succ) =
      z • rateFamily V t i.castSucc i.succ := by
    simp only [rateFamily, map_smul, smul_smul, mul_one_div]
  have hC : mat _ ((z / 2) • chord V t i.castSucc i.succ) =
      z • (Real.pi * I : ℂ) • rateFamily V t i.castSucc i.succ := by
    simp only [rateFamily, map_smul, smul_smul]
    congr 1
    field_simp
  rw [assocBraid, assocBraidFrom, map_mul, map_mul, map_mul, endPhi, endPhi, endExp,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hl, hr,
    hA, hB, hC]
  rfl

/-- The exchanged transport along a half-turn is conjugate to the braid operator. -/
theorem IsTransport.mul_braidConjugator (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V (n + 1) t) {i : Fin n}
    {P : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V)}
    (hP : IsTransport t ℏ (halfTurn (n := n + 1) i) P) :
    exchange V (n := n + 1) i * P * braidConjugator V n t ℏ =
      braidConjugator V n t ℏ * assocBraid (n := n + 1) V t i ℏ := by
  have hω := isWeakContinuous_rate_halfTurn (V := V) (n := n + 1) t i
  set M := mat (⨂[ℂ] _ : Fin (n + 1), V)
  set T := rateFamily (n := n + 1) V t
  obtain ⟨F, hF⟩ := NilpotentODE.exists_isHalfTurnExpansion T i
  obtain ⟨hent, hG⟩ := LinearExpansion.exists_solution hω (F := fun m s => M.symm (F m s))
    (fun s => by simp [hF.1]) (fun m => by simp [hF.2.1]) (fun m s hs => by
      rw [LinearExpansion.hasWeakDeriv_iff]
      simp only [M, AlgEquiv.apply_symm_apply, map_mul, ← halfTurnRate_rateFamily]
      exact hF.2.2 m s hs)
  obtain ⟨G, g0, g1, gd⟩ := hG ℏ
  have hPv := hP.unique ⟨G, g0, g1, fun s hs v φ =>
    (gd s hs v φ).congr_deriv (by rw [smul_rate_mul])⟩ hω
  set E := exchangeMatrix V i
  set Q : ℂ → PowerMatrix V (n + 1) := fun z => ∑' m, z ^ m • F m 1
  have hQ : ∀ z, M (LinearExpansion.value (fun m => M.symm (F m 1)) z) = Q z := fun z => by
    simp [LinearExpansion.value, M, Q]
  have ha : ∀ r : ℝ, 0 ≤ r → Summable fun m => r ^ m * ‖F m 1‖ := fun r hr => by
    simpa [M] using hent r hr
  have hQd : Differentiable ℂ Q := fun z => by
    refine (Complex.differentiableOn_tsum_of_summable_norm (ha (‖z‖ + 1) (by positivity))
      (fun m => (differentiable_id.pow m).differentiableOn.smul_const (F m 1))
      Metric.isOpen_ball (U := Metric.ball 0 (‖z‖ + 1)) fun m w hw => ?_).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul, Pi.pow_apply, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (mem_ball_zero_iff.1 hw).le m) (norm_nonneg _)
  have hC : DifferentiableOn ℂ (fun z => M (braidConjugator V n t z)) (braidDomain V (n + 1) t) :=
    differentiableOn_braidConjugator
  have hB : DifferentiableOn ℂ (fun z => M (assocBraid (n := n + 1) V t i z))
      (braidDomain V (n + 1) t) := differentiableOn_assocBraidFrom (by simp)
  have h0 := zero_mem_braidDomain (V := V) (n := n + 1) (t := t)
  have hU := isOpen_braidDomain.mem_nhds h0
  have key : EqOn (fun z => E * Q z * M (braidConjugator V n t z))
      (fun z => M (braidConjugator V n t z) * M (assocBraid (n := n + 1) V t i z))
      (braidDomain V (n + 1) t) := by
    refine Jet.eqOn_of_jet_eq isOpen_braidDomain isPreconnected_braidDomain h0
      ((hQd.const_mul E).differentiableOn.mul hC) (hC.mul hB) fun N => ?_
    have hTQ : PowerSeries.mk (Jet.taylor Q) = PowerSeries.mk fun m => F m 1 :=
      congrArg PowerSeries.mk (funext fun k => Jet.taylor_tsum_pow_smul
        (a := fun m => F m 1) (by simpa using ha 1 zero_le_one) k)
    have hTC : (fun z => M (braidConjugator V n t z)) =
        fun z : ℂ => leftConjugator n (fun a b => z • T a b) fun k => ((k : ℕ) : ℝ) :=
      funext fun z => AlgEquiv.apply_symm_apply _ _
    rw [Jet.jet_mul (analyticAt_const.fun_mul (hQd.analyticAt 0)) (hC.analyticAt hU),
      Jet.jet_mul analyticAt_const (hQd.analyticAt 0), Jet.jet_const,
      Jet.jet_mul (hC.analyticAt hU) (hB.analyticAt hU), ← Jet.toeplitz_C,
      ← Jet.toeplitz_mk_taylor Q, hTQ, ← map_mul, hTC, ← Jet.toeplitz_mk_taylor,
      show (fun z => M (assocBraid (n := n + 1) V t i z)) = crossingAt T E i from
        funext (mat_assocBraid i), ← Jet.toeplitz_mk_taylor, ← map_mul, ← map_mul]
    exact congrArg _ (NilpotentODE.halfTurnSeries_conj (isInfinitesimalBraidFamily_rateFamily ht) i
      (exchangeMatrix_mul_self i) (exchangeMatrix_rateFamily t i) hF)
  refine M.injective ?_
  rw [map_mul, map_mul, map_mul, hPv, hQ]
  exact key hℏ

/-- The monodromy is conjugate to the braid operators of the associator on the domain. -/
theorem IsMonodromy.mul_braidConjugator (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V (n + 1) t)
    {ρ : BraidGroup (n + 1) →* (Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V))ˣ}
    (hρ : IsMonodromy t ℏ ρ) (i : Fin n) :
    (ρ (BraidGroup.σ i)).val * braidConjugator V n t ℏ =
      braidConjugator V n t ℏ * assocBraid (n := n + 1) V t i ℏ := by
  obtain ⟨P, hP, e⟩ := hρ i
  rw [e]
  exact hP.mul_braidConjugator ht hℏ

end Canon.FiniteType.KZ
