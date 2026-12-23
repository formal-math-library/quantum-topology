import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Quantum.ToricCodeSchema
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.PauliString

/-!
# Energy levels of the toric code

For a Hamiltonian `-∑ i, J i • A i` of commuting self-inverse isometries with a common fixed
vector, every level above the least one is at least `2 · min J` higher. With positive couplings
the toric code is of this form on every triangulation of a closed surface, so it has one lowest
level and a gap that does not depend on the triangulation. Its terms depend continuously on the
couplings.

## Main results

* `Quantum.le_eigenvalue_of_commute`: the gap of a commuting Hamiltonian.
* `Quantum.HamiltonianSchema.toricCode.continuous_localTerm_schema`: continuity in the
  coefficients of the rule.
-/

namespace Quantum

/-- Let the `A i` be commuting norm-preserving operators that square to the identity and let
`δ ≤ 2 J i` for all `i`. An eigenvalue `μ ≠ -∑ i, J i` of `-∑ i, J i • A i` is at least
`δ - ∑ i, J i`. -/
theorem le_eigenvalue_of_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ : Type*} [Fintype κ] (J : κ → ℝ) (hJ : ∀ i, 0 < J i) (A : κ → E →L[ℂ] E)
    (hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖) (hcomm : ∀ i j, Commute (A i) (A j))
    (hsq : ∀ i, A i * A i = 1) {δ : ℝ} (hδ : ∀ i, δ ≤ 2 * J i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      ((-∑ i, (J i : ℂ) • A i : E →L[ℂ] E) : E →ₗ[ℂ] E) (μ : ℂ))
    (hne : μ ≠ -∑ i, J i) : δ - ∑ i, J i ≤ μ := by
  obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
  set H : E →L[ℂ] E := -∑ i, (J i : ℂ) • A i with hH
  have hHψ : H ψ = (μ : ℂ) • ψ := hψ.apply_eq_smul
  obtain ⟨i, hi⟩ : ∃ i, A i ψ ≠ ψ := by
    by_contra! hall
    have h : H ψ = ((-∑ i, J i : ℝ) : ℂ) • ψ := by
      rw [← ContinuousLinearMap.coe_coe, ← Module.End.mem_eigenspace_iff, hH]
      have hψ' : ψ ∈ {φ : E | ∀ i, A i φ = φ} := hall
      rwa [← coe_eigenspace_neg_sum_smul J hJ A hA] at hψ'
    exact hne (Complex.ofReal_injective (smul_left_injective ℂ hψ.2 (hHψ.symm.trans h)))
  -- the part of `ψ` on which the term `A i` is violated
  set φ : E := ψ - A i ψ with hφ
  have hφ0 : φ ≠ 0 := sub_ne_zero.2 (Ne.symm hi)
  have hneg : A i φ = -φ := by
    have h := congrArg (fun T : E →L[ℂ] E => T ψ) (hsq i)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h
    rw [hφ, map_sub, h, neg_sub]
  have hHA : Commute H (A i) :=
    (Commute.sum_left _ _ _ fun j _ => (hcomm j i).smul_left (J j : ℂ)).neg_left
  have hHφ : H φ = (μ : ℂ) • φ := by
    have h : H (A i ψ) = A i (H ψ) := congrArg (fun T : E →L[ℂ] E => T ψ) hHA.eq
    rw [hφ, map_sub, h, hHψ, map_smul, ← smul_sub]
  have hkey := eigenvalue_add_sum_mul_norm_sq J A hA μ φ hHφ
  have hterm : J i * (‖φ - A i φ‖ ^ 2 / 2) ≤ ∑ j, J j * (‖φ - A j φ‖ ^ 2 / 2) :=
    Finset.single_le_sum (f := fun j => J j * (‖φ - A j φ‖ ^ 2 / 2))
      (fun j _ => mul_nonneg (hJ j).le (by positivity)) (Finset.mem_univ i)
  have htwo : ‖φ - A i φ‖ = 2 * ‖φ‖ := by
    rw [hneg, sub_neg_eq_add, ← two_smul ℂ φ, norm_smul, Complex.norm_ofNat]
  rw [htwo, ← hkey] at hterm
  have hpos : 0 < ‖φ‖ ^ 2 := pow_pos (norm_pos_iff.2 hφ0) 2
  nlinarith [hδ i]

namespace HamiltonianSchema.toricCode

/-- The Hamiltonian of the toric code on `K` has the least level `-(Je |V| + Jm |F|)` and no
other level below this plus `2 · min Je Jm`. -/
theorem hamiltonian_levels {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {Je Jm : ℝ}
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    ∃ E₀ : ℝ, Module.End.HasEigenvalue
        (hamiltonian K Je Jm : EuclideanSpace ℂ (sites {2} K → ZMod 2) →ₗ[ℂ]
          EuclideanSpace ℂ (sites {2} K → ZMod 2)) (E₀ : ℂ) ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue
        (hamiltonian K Je Jm : EuclideanSpace ℂ (sites {2} K → ZMod 2) →ₗ[ℂ]
          EuclideanSpace ℂ (sites {2} K → ZMod 2)) (μ : ℂ) →
        μ ≠ E₀ → E₀ + 2 * min Je Jm ≤ μ := by
  set J : Fin n ⊕ sites {3} K → ℝ := Sum.elim (fun _ => Je) fun _ => Jm
  set A : Fin n ⊕ sites {3} K →
      EuclideanSpace ℂ (sites {2} K → ZMod 2) →L[ℂ] EuclideanSpace ℂ (sites {2} K → ZMod 2) :=
    Sum.elim (starOp K) (plaquetteOp K)
  have hJ : ∀ i, 0 < J i := by rintro (v | f) <;> assumption
  have hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖ := by
    rintro (v | f) ψ
    · exact norm_pauliXString_apply _ ψ
    · exact norm_pauliZString_apply _ ψ
  have hsq : ∀ i, A i * A i = 1 := by
    rintro (v | f)
    · exact pauliXString_mul_self _
    · exact pauliZString_mul_self _
  have hcomm : ∀ i j, Commute (A i) (A j) := by
    rintro (v | f) (w | g)
    · exact commute_pauliXString _ _
    · exact commute_pauliXString_pauliZString
        ((dotProduct_comm _ _).trans (boundary_dotProduct_star K g v))
    · exact (commute_pauliXString_pauliZString
        ((dotProduct_comm _ _).trans (boundary_dotProduct_star K f w))).symm
    · exact commute_pauliZString _ _
  have h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, A i ψ = ψ := by
    obtain ⟨ψ, hψ, hX, hZ⟩ := exists_ne_zero_fixed_strings
      (fun v : Fin n => fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then (1 : ZMod 2) else 0)
      (fun f : sites {3} K => fun e : sites {2} K =>
        if (e : Finset (Fin n)) ⊆ f then (1 : ZMod 2) else 0)
      fun v f => boundary_dotProduct_star K f v
    exact ⟨ψ, hψ, Sum.rec hX hZ⟩
  have hH : hamiltonian K Je Jm = -∑ i, (J i : ℂ) • A i :=
    neg_smul_sum_sub_smul_sum Je Jm (starOp K) (plaquetteOp K)
  rw [hH]
  refine ⟨-∑ i, J i, (isLeast_eigenvalue_neg_sum_smul J hJ A hA h0).1, fun μ hμ hne => ?_⟩
  have h := le_eigenvalue_of_commute J hJ A hA hcomm hsq (δ := 2 * min Je Jm) (by
    rintro (v | f)
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le) hμ hne
  linarith

/-- The terms of the rule depend continuously on its coefficients. -/
theorem continuous_localTerm_schema {X : Type*} [TopologicalSpace X] {a₀ a₁ b₀ b₁ : X → ℝ}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hb₀ : Continuous b₀) (hb₁ : Continuous b₁)
    {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) :
    Continuous fun x => (schema (a₀ x) (a₁ x) (b₀ x) (b₁ x)).localTerm K s := by
  classical
  have h : Continuous fun x => if IsSurfaceComplex K then
      localTerm K (a₀ x) (a₁ x) (b₀ x) (b₁ x) s else 0 := by
    unfold localTerm
    split_ifs
    · refine continuous_pi fun x => continuous_pi fun y => ?_
      simp only [SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply]
      split_ifs <;> fun_prop
    · refine continuous_pi fun x => continuous_pi fun y => ?_
      simp only [SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply]
      split_ifs <;> fun_prop
    all_goals exact continuous_const
  exact h

end HamiltonianSchema.toricCode

end Quantum
