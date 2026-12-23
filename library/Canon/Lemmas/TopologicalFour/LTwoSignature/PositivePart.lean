/-
The L²-signature of a matrix over a group algebra by positive and negative parts.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.KernelVanishing
import Canon.Lemmas.TopologicalFour.LTwoSignature.SpectralProjections
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# The `L²`-signature by positive and negative parts

A self-adjoint operator is in one way the difference `P - N` of positive operators with `P N = 0`.
The closures of the images of `P` and `N` are its positive and its negative spectral subspace.  For
the operator of a hermitian matrix over `ℂ[Γ]` on `ℓ²(Γ)ⁿ` the difference of their von Neumann
dimensions is the `L²`-signature.

## Main results

* `TopologicalFour.LTwo.positiveSubspace_sub`
* `TopologicalFour.LTwo.isL2Signature_iff_exists_isPositive`
-/

open GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator is the difference of its positive part and its negative part. -/
theorem exists_isPositive_sub {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ∃ P N : H →L[ℂ] H, P.IsPositive ∧ N.IsPositive ∧ P ∘L N = 0 ∧ T = P - N :=
  ⟨T⁺, T⁻, (ContinuousLinearMap.nonneg_iff_isPositive _).1 (CFC.posPart_nonneg T),
    (ContinuousLinearMap.nonneg_iff_isPositive _).1 (CFC.negPart_nonneg T),
    CFC.posPart_mul_negPart T, (CFC.posPart_sub_negPart T).symm⟩

/-- The positive spectral subspace is the closure of the image of the positive part. -/
theorem positiveSubspace_sub {P N : H →L[ℂ] H} (hP : P.IsPositive) (hN : N.IsPositive)
    (h : P ∘L N = 0) : positiveSubspace (P - N) = P.range.topologicalClosure := by
  have e : cfc (fun x : ℝ => max x 0) (P - N) = P :=
    (cfcₙ_eq_cfc (f := fun x : ℝ => max x 0)).symm.trans
      (CFC.posPart_negPart_unique rfl h ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hP)
        ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hN)).1
  rw [positiveSubspace, e]
  exact (ContinuousLinearMap.orthogonal_ker _).trans (by rw [hP.isSelfAdjoint.adjoint_eq])

/-- The negative spectral subspace is the closure of the image of the negative part. -/
theorem positiveSubspace_neg_sub {P N : H →L[ℂ] H} (hP : P.IsPositive) (hN : N.IsPositive)
    (h : P ∘L N = 0) : positiveSubspace (-(P - N)) = N.range.topologicalClosure := by
  rw [neg_sub]
  refine positiveSubspace_sub hN hP ?_
  have h' := congrArg ContinuousLinearMap.adjoint h
  rwa [ContinuousLinearMap.adjoint_comp, hP.isSelfAdjoint.adjoint_eq, hN.isSelfAdjoint.adjoint_eq,
    map_zero] at h'

end

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- The operator of a matrix is self-adjoint only if the matrix is hermitian. -/
theorem eq_adjointElement_of_isSelfAdjoint {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)}
    (hA : IsSelfAdjoint (regularOperator A)) (i j : Fin n) :
    A i j = GroupRing.adjointElement (A j i) := by
  have key : ∀ (i j : Fin n) (g k : Γ),
      regularOperator A (delta (g, i)) (k, j) = (A i j).coeff (g⁻¹ * k) := by
    intro i j g k
    rw [regularOperator_apply, Finset.sum_eq_single i _ (by simp)]
    · rw [Finsupp.sum, Finset.sum_eq_single (g⁻¹ * k)]
      · rw [show k * (g⁻¹ * k)⁻¹ = g by group, delta_apply_self, mul_one]
      · exact fun h _ hh => mul_eq_zero_of_right _ (delta_apply_ne fun e => hh
          (eq_inv_mul_of_mul_eq (mul_inv_eq_iff_eq_mul.1 (congrArg Prod.fst e)).symm))
      · exact fun hh => by rw [Finsupp.notMem_support_iff.1 hh, zero_mul]
    · exact fun l _ hl => Finset.sum_eq_zero fun h _ => mul_eq_zero_of_right _
        (delta_apply_ne fun e => hl (congrArg Prod.snd e))
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun h => ?_)
  have h1 : (A i j).coeff h = inner ℂ (delta (h, j)) (regularOperator A (delta (1, i))) := by
    rw [inner_delta_left, key, inv_one, one_mul]
  have h2 : inner ℂ (regularOperator A (delta (h, j))) (delta (1, i)) =
      starRingEnd ℂ ((A j i).coeff h⁻¹) := by
    rw [← inner_conj_symm, inner_delta_left, key, mul_one]
  rw [coeff_adjointElement, h1, ← h2, ← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq]

open scoped Classical in
/-- **The `L²`-signature, written out.**  The number `s` is the signature of the matrix `A` over
`ℂ[Γ]` exactly if the operator of `A` on `ℓ²(Γ)ⁿ` is `P - N` for positive operators `P` and `N`
with product `0`, so for its positive and its negative part, and `s` is the `Γ`-trace of the
projection onto the closure of the image of `P` minus that for `N`. -/
theorem isL2Signature_iff_exists_isPositive (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (s : ℝ) :
    GroupRing.IsL2Signature A s ↔
      ∃ P N : lp (fun _ : Γ × Fin n => ℂ) 2 →L[ℂ] lp (fun _ : Γ × Fin n => ℂ) 2,
        P.IsPositive ∧ N.IsPositive ∧ P ∘L N = 0 ∧
        (∀ v g j, (P - N) v (g, j) = ∑ i, (A i j).coeff.sum fun h c => c * v (g * h⁻¹, i)) ∧
        s = ∑ i, ‖P.range.topologicalClosure.starProjection (lp.single 2 (1, i) (1 : ℂ))‖ ^ 2 -
          ∑ i, ‖N.range.topologicalClosure.starProjection (lp.single 2 (1, i) (1 : ℂ))‖ ^ 2 := by
  have hd : ∀ i : Fin n, lp.single 2 ((1 : Γ), i) (1 : ℂ) = delta (1, i) := fun i => by
    unfold delta
    congr!
  simp only [hd]
  rw [isL2Signature_iff_vonNeumannDimension]
  constructor
  · rintro ⟨hA, rfl⟩
    obtain ⟨P, N, hP, hN, h, e⟩ := exists_isPositive_sub (isSelfAdjoint_regularOperator hA)
    refine ⟨P, N, hP, hN, h, fun v g j => by rw [← e, regularOperator_apply], ?_⟩
    simp only [e, positiveSubspace_sub hP hN h, positiveSubspace_neg_sub hP hN h]
    rfl
  · rintro ⟨P, N, hP, hN, h, e, rfl⟩
    have e' : regularOperator A = P - N := by
      refine ContinuousLinearMap.ext fun v => lp.ext (funext fun ⟨g, j⟩ => ?_)
      rw [regularOperator_apply, e]
    refine ⟨eq_adjointElement_of_isSelfAdjoint (e' ▸ hP.isSelfAdjoint.sub hN.isSelfAdjoint), ?_⟩
    simp only [e', positiveSubspace_sub hP hN h, positiveSubspace_neg_sub hP hN h]
    rfl

end TopologicalFour.LTwo

end
