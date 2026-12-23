/-
Representations of perfect groups in `SL₂(ℂ)`.
-/
import Canon.Lemmas.CharacterVariety.Reducibility
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Representations of a perfect group in `SL₂(ℂ)`

A perfect group, such as the fundamental group of an integral homology sphere, has no nontrivial
homomorphism to a commutative group. Hence its only representation in `SL₂(ℂ)` with a common
eigenvector is the trivial one, and the trivial representation has no first-order deformation.

## Main results

* `FarTopology.SkeinFloer.eq_one_of_exists_eigenvector`
* `FarTopology.SkeinFloer.eq_zero_of_map_mul_eq_add`
-/

open Matrix CharacterVariety

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G] [Group.IsPerfect G]

/-- A multiplicative function on a perfect group with values in a commutative monoid is
constant. -/
theorem eq_one_of_map_mul {N : Type*} [CommMonoid N] {f : G → N} (h1 : f 1 = 1)
    (hmul : ∀ g h, f (g * h) = f g * f h) (g : G) : f g = 1 := by
  let F : G →* Nˣ := ({ toFun := f, map_one' := h1, map_mul' := hmul } : G →* N).toHomUnits
  have hg : g ∈ F.ker := Abelianization.commutator_subset_ker F Group.IsPerfect.mem_commutator
  exact congrArg Units.val (MonoidHom.mem_ker.1 hg)

/-- An additive function on a perfect group vanishes. -/
theorem eq_zero_of_map_mul_eq_add {A : Type*} [AddCommGroup A] {f : G → A}
    (h : ∀ g h, f (g * h) = f g + f h) (g : G) : f g = 0 := by
  have h1 : f 1 = 0 := by simpa using h 1 1
  exact congrArg Multiplicative.toAdd
    (eq_one_of_map_mul (N := Multiplicative A) (f := fun g => Multiplicative.ofAdd (f g))
      (by rw [h1]; rfl) (fun g k => by rw [h]; rfl) g)

/-- The only representation of a perfect group in `SL₂(ℂ)` with a common eigenvector is the
trivial one. -/
theorem eq_one_of_exists_eigenvector {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) : ρ = 1 := by
  obtain ⟨v, hv, hρ⟩ := hρ
  obtain ⟨P, hP⟩ := exists_conjRep_apply_one_zero_eq_zero hv hρ
  set σ := conjRep P ρ with hσ
  have hmul : ∀ g h i j, (σ (g * h)).1 i j =
      (σ g).1 i 0 * (σ h).1 0 j + (σ g).1 i 1 * (σ h).1 1 j := by
    intro g h i j
    rw [map_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : ∀ g, (σ g).1 0 0 = 1 :=
    eq_one_of_map_mul (by simp) fun g h => by rw [hmul, hP, mul_zero, add_zero]
  have h11 : ∀ g, (σ g).1 1 1 = 1 :=
    eq_one_of_map_mul (by simp) fun g h => by rw [hmul, hP, zero_mul, zero_add]
  have h01 : ∀ g, (σ g).1 0 1 = 0 :=
    eq_zero_of_map_mul_eq_add fun g h => by rw [hmul, h00, h11, one_mul, mul_one, add_comm]
  have hσ1 : σ = 1 := by
    refine MonoidHom.ext fun g => Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, hP]
  calc ρ = conjRep P⁻¹ σ := by rw [hσ, ← conjRep_mul_eq, inv_mul_cancel, conjRep_one_eq]
    _ = 1 := MonoidHom.ext fun g => by simp [hσ1, conjRep_apply_eq]

/-- A nontrivial representation of a perfect group in `SL₂(ℂ)` has no common eigenvector. -/
theorem not_exists_eigenvector_of_ne_one {ρ : G →* SpecialLinearGroup (Fin 2) ℂ} (hρ : ρ ≠ 1) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v :=
  fun h => hρ (eq_one_of_exists_eigenvector h)

end FarTopology.SkeinFloer
