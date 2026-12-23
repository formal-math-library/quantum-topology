/-
Rigid semisimple representations: deformations, orbits and the dimension of the tangent space.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.InfinitesimalRigidity
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Semisimple representations in `SL₂(ℂ)` and their coboundaries

A first order deformation that is conjugate to the constant one has a commutator as derivative.
When all reducible representations of a group are diagonalisable two representations with the same
character are conjugate. The commutators with a representation form a space of dimension three,
two or zero as it has no common eigenvector, is diagonal and not central, or is central; for an
infinitesimally rigid representation these are the dimensions of the tangent space.

## Main results

* `FarTopology.SkeinFloer.exists_commutator_eq_of_conj_const`
* `FarTopology.SkeinFloer.exists_conjRep_eq_of_character_eq_of_diagonalisable`
* `FarTopology.SkeinFloer.finrank_range_commutator_irreducible`,
  `FarTopology.SkeinFloer.finrank_range_commutator_diagonal`,
  `FarTopology.SkeinFloer.finrank_range_commutator_central`
-/

open Matrix CharacterVariety TrivSqZeroExt
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G]

/-- The kernel of the dual numbers over their closed point has square zero. -/
theorem dualNumber_mul_eq_zero {u v : DualNumber ℂ} (hu : fstHom ℂ ℂ ℂ u = 0)
    (hv : fstHom ℂ ℂ ℂ v = 0) : u * v = 0 := by
  have hu' : u.fst = 0 := hu
  have hv' : v.fst = 0 := hv
  ext <;> simp [hu', hv']

/-- **A deformation conjugate to the constant one is infinitesimally a conjugation.** -/
theorem exists_commutator_eq_of_conj_const {ρ : G →* SL(2, ℂ)} {σ : G →* SL(2, DualNumber ℂ)}
    (hσ : ∀ g, (σ g).1.map fst = (ρ g).1) {Q : GL (Fin 2) (DualNumber ℂ)}
    (hQ : (Q : Matrix (Fin 2) (Fin 2) (DualNumber ℂ)).map (fstHom ℂ ℂ ℂ) = 1)
    (h : ∀ g, (σ g).1 * (Q : Matrix (Fin 2) (Fin 2) (DualNumber ℂ)) =
      (Q : Matrix (Fin 2) (Fin 2) (DualNumber ℂ)) *
        (σ g).1.map (fun s => algebraMap ℂ (DualNumber ℂ) (fstHom ℂ ℂ ℂ s))) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  set U := (Q : Matrix (Fin 2) (Fin 2) (DualNumber ℂ)).map snd with hU
  refine ⟨U - (U.trace / 2) • 1, by simp, fun g => ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sub_sub_sub_cancel_right]
  ext i j
  have hs : ∀ i j, ((σ g).1 i j).fst = (ρ g).1 i j := fun i j => congrFun (congrFun (hσ g) i) j
  have hq : ∀ i j, (Q.1 i j).fst = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    fun i j => congrFun (congrFun hQ i) j
  have e := congrArg snd (congrFun (congrFun (h g) i) j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, fstHom_apply,
    algebraMap_eq_inl, snd_add, DualNumber.snd_mul, fst_inl, snd_inl, hs, hq, mul_zero,
    zero_add] at e
  simp only [hU, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply] at e ⊢ <;> linear_combination e

/-- The conjugate of a conjugate by the product. -/
theorem conjRep_conjRep_inv (P : SL(2, ℂ)) (ρ : G →* SL(2, ℂ)) :
    conjRep P⁻¹ (conjRep P ρ) = ρ := by
  rw [← conjRep_mul_eq, inv_mul_cancel, conjRep_one_eq]

/-- **With diagonalisable reducible representations the characters are the orbits.** -/
theorem exists_conjRep_eq_of_character_eq_of_diagonalisable
    (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
      ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)
    {ρ η : G →* SL(2, ℂ)} (h : character ρ = character η) : ∃ A, conjRep A ρ = η := by
  by_cases hρ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v
  · have hη : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (η g).1 *ᵥ v = k • v := by
      rw [← forall_trace_commutator_eq_two_iff] at hρ ⊢
      exact fun g k => (congrFun h _).symm.trans (hρ g k)
    obtain ⟨P, hP⟩ := hd ρ hρ
    obtain ⟨R, hR⟩ := hd η hη
    rcases eq_or_eq_conjRep_sl2Swap_of_diagonal (σ := conjRep P ρ) (σ' := conjRep R η)
      (fun g => by rw [conjRep_apply_eq]; exact hP g)
      (fun g => by rw [conjRep_apply_eq]; exact hR g)
      (by rw [character_conjRep, character_conjRep, h]) with e | e
    · exact ⟨R⁻¹ * P, by rw [conjRep_mul_eq, ← e, conjRep_conjRep_inv]⟩
    · exact ⟨R⁻¹ * (sl2Swap * P), by
        rw [conjRep_mul_eq, conjRep_mul_eq, ← e, conjRep_conjRep_inv]⟩
  · exact exists_conjRep_eq_of_character_eq h hρ

/-- The commutators with a representation, as a linear map. -/
def commutatorMap (ρ : G →* SL(2, ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (G → Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.pi fun g => LinearMap.mulRight ℂ (ρ g).1 - LinearMap.mulLeft ℂ (ρ g).1

/-- The value of the commutator map. -/
theorem commutatorMap_apply (ρ : G →* SL(2, ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (g : G) :
    commutatorMap ρ A g = A * (ρ g).1 - (ρ g).1 * A := rfl

/-- A matrix lies in the kernel of the commutator map when it commutes with all values. -/
theorem mem_ker_commutatorMap {ρ : G →* SL(2, ℂ)} {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ LinearMap.ker (commutatorMap ρ) ↔ ∀ g, A * (ρ g).1 = (ρ g).1 * A := by
  simp [funext_iff, commutatorMap_apply, sub_eq_zero]

/-- **Without common eigenvector the coboundaries have dimension three.** -/
theorem finrank_range_commutator_irreducible {ρ : G →* SL(2, ℂ)}
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 3 := by
  have hker : LinearMap.ker (commutatorMap ρ) = Submodule.span ℂ {1} := by
    refine le_antisymm (fun A hA => ?_) ?_
    · rw [mem_ker_commutatorMap] at hA
      have h0 : A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        refine eq_of_forall_commutator_eq hρ (by simp) (Matrix.trace_zero _ _) fun g => ?_
        simp [Matrix.sub_mul, Matrix.mul_sub, hA g]
      exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 h0).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, mem_ker_commutatorMap]
      simp
  have h := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
  rw [hker, finrank_span_singleton one_ne_zero, Module.finrank_matrix] at h
  simp at h
  omega

/-- **At a diagonal non-central representation the coboundaries have dimension two.** -/
theorem finrank_range_commutator_diagonal {ρ : G →* SL(2, ℂ)}
    (hρ : ∀ g, (ρ g).1 0 1 = 0 ∧ (ρ g).1 1 0 = 0) {g₀ : G}
    (hg₀ : (ρ g₀).1 0 0 ≠ (ρ g₀).1 1 1) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 2 := by
  have hker : LinearMap.ker (commutatorMap ρ) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℂ ℂ) := by
    refine le_antisymm (fun A hA => ?_) ?_
    · have h := mem_ker_commutatorMap.1 hA g₀
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, (hρ g₀).1, (hρ g₀).2] at h01 h10
      have hne := sub_ne_zero.2 hg₀
      have a01 : A 0 1 = 0 := (mul_eq_zero.1 (show ((ρ g₀).1 0 0 - (ρ g₀).1 1 1) * A 0 1 = 0 by
        linear_combination -h01)).resolve_left hne
      have a10 : A 1 0 = 0 := (mul_eq_zero.1 (show ((ρ g₀).1 0 0 - (ρ g₀).1 1 1) * A 1 0 = 0 by
        linear_combination h10)).resolve_left hne
      refine ⟨A.diag, Matrix.ext fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [a01, a10]
    · rintro _ ⟨d, rfl⟩
      refine mem_ker_commutatorMap.2 fun g => ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [(hρ g).1, (hρ g).2, mul_comm]
  have h := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
  rw [hker, LinearMap.finrank_range_of_inj (f := Matrix.diagonalLinearMap (Fin 2) ℂ ℂ)
    Matrix.diagonal_injective, Module.finrank_matrix] at h
  simp at h
  omega

/-- **At a central representation there are no coboundaries.** -/
theorem finrank_range_commutator_central {ρ : G →* SL(2, ℂ)}
    (hρ : ∀ g, (ρ g).1 0 1 = 0 ∧ (ρ g).1 1 0 = 0 ∧ (ρ g).1 0 0 = (ρ g).1 1 1) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 0 := by
  have h0 : commutatorMap ρ = 0 := by
    refine LinearMap.ext fun A => funext fun g => ?_
    obtain ⟨h01, h10, hd⟩ := hρ g
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [commutatorMap_apply, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hd, mul_comm]
  rw [h0, LinearMap.range_zero, finrank_bot]

end FarTopology.SkeinFloer
