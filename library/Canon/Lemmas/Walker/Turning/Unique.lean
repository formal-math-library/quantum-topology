/-
Walker's correction term does not depend on the choices in its definition.
-/
import Canon.Lemmas.Walker.Turning.Formula
import Canon.Lemmas.Walker.Turning.Logarithm

/-!
# Uniqueness of the correction term

The formula for the correction term of two sets of representations of a surface group with one
boundary circle applies to those that come from two free groups, as from the two handlebodies of a
Heegaard splitting.  So their correction terms are unique, if the Lagrangian subspaces have
continuous arguments.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.two_mul_eq_of_basis`
* `ComparisonTheorems.Walker.IsCorrectionTerm.unique_of_isArgument`
-/

open Function Set
open Matrix (specialUnitaryGroup)

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
  {c : FreeGroupBasis (Fin (2 * g)) F} {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
  {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle} {r r' : ℝ}
  {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂} {q₁ : F →* G₁} {q₂ : F →* G₂}

/-- **The correction term in three parts**, for representations that come from two free groups. -/
theorem IsCorrectionTerm.two_mul_eq_of_basis (h : IsCorrectionTerm c Q₁ Q₂ χ r)
    (hq₁ : Surjective q₁) (hq₂ : Surjective q₂)
    (hR₁ : q₁ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hR₂ : q₂ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hQ₁ : Q₁ 0 ⊆ range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
    (hQ₂ : Q₂ ⊆ range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂)
    {T₁ : ℝ × (Fin g → ℝ) → ℝ} {T₂ : (Fin g → ℝ) → ℝ}
    (hT₁ : IsArgument (evenTerms c) (oddTerms c) (fun s => basisLogarithm x₁ q₁ s.2)
      (fun s => normalVectors (Q₁ s.1) (character (basisLogarithm x₁ q₁ s.2))) T₁)
    (hT₂ : IsArgument (evenTerms c) (oddTerms c) (basisLogarithm x₂ q₂)
      (fun y => normalVectors Q₂ (character (basisLogarithm x₂ q₂ y))) T₂)
    {y₁ y₂ : Fin g → ℝ} (hy₁ : character (basisLogarithm x₁ q₁ y₁) = χ)
    (hy₂ : character (basisLogarithm x₂ q₂ y₂) = χ) :
    2 * r = T₁ (1, y₁) + T₁ (1, -y₁) - 2 * T₁ (0, 0) +
        2 * logarithmForm (evenTerms c) (oddTerms c) (basisLogarithm x₁ q₁ y₁) -
      (T₂ y₂ + T₂ (-y₂) - 2 * T₂ 0 +
        2 * logarithmForm (evenTerms c) (oddTerms c) (basisLogarithm x₂ q₂ y₂)) -
      (meetingAngle (evenTerms c) (oddTerms c) (basisLogarithm x₁ q₁ y₁)
          (normalVectors (Q₁ 1) χ) (normalVectors Q₂ χ) +
        meetingAngle (evenTerms c) (oddTerms c) (-basisLogarithm x₁ q₁ y₁)
          (normalVectors (Q₁ 1) χ⁻¹) (normalVectors Q₂ χ⁻¹) -
        2 * meetingAngle (evenTerms c) (oddTerms c) 0 (normalVectors (Q₁ 0) 1)
          (normalVectors Q₂ 1)) :=
  h.two_mul_eq rfl rfl (fun _ hv => mem_range_basisLogarithm x₁ hq₁ fun r => hQ₁ (hv r))
    (fun _ hv => mem_range_basisLogarithm x₂ hq₂ fun r => hQ₂ (hv r))
    (intersectionForm_basisLogarithm x₁ hR₁) (intersectionForm_basisLogarithm x₂ hR₂)
    (hT₁.comp (f := fun s : unitInterval × (Fin g → ℝ) => ((s.1 : ℝ), s.2)) (by fun_prop)
      (fun _ => rfl) fun _ => rfl) hT₂ hy₁ hy₂

/-- **The correction term is unique**, for representations that come from two free groups and whose
Lagrangian subspaces have continuous arguments. -/
theorem IsCorrectionTerm.unique_of_isArgument (h : IsCorrectionTerm c Q₁ Q₂ χ r)
    (h' : IsCorrectionTerm c Q₁ Q₂ χ r') (hq₁ : Surjective q₁) (hq₂ : Surjective q₂)
    (hR₁ : q₁ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hR₂ : q₂ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hQ₁ : Q₁ 0 ⊆ range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
    (hQ₂ : Q₂ ⊆ range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂)
    {T₁ : ℝ × (Fin g → ℝ) → ℝ} {T₂ : (Fin g → ℝ) → ℝ}
    (hT₁ : IsArgument (evenTerms c) (oddTerms c) (fun s => basisLogarithm x₁ q₁ s.2)
      (fun s => normalVectors (Q₁ s.1) (character (basisLogarithm x₁ q₁ s.2))) T₁)
    (hT₂ : IsArgument (evenTerms c) (oddTerms c) (basisLogarithm x₂ q₂)
      (fun y => normalVectors Q₂ (character (basisLogarithm x₂ q₂ y))) T₂) : r = r' := by
  obtain ⟨v₁, v₂, N, hv₁, h₁, hv₂, h₂, -, -⟩ := id h
  obtain ⟨y₁, rfl⟩ := mem_range_basisLogarithm x₁ hq₁ fun r => hQ₁ (hv₁ r)
  obtain ⟨y₂, rfl⟩ := mem_range_basisLogarithm x₂ hq₂ fun r => hQ₂ (hv₂ r)
  exact mul_left_cancel₀ (two_ne_zero (α := ℝ))
    ((h.two_mul_eq_of_basis hq₁ hq₂ hR₁ hR₂ hQ₁ hQ₂ hT₁ hT₂ h₁ h₂).trans
      (h'.two_mul_eq_of_basis hq₁ hq₂ hR₁ hR₂ hQ₁ hQ₂ hT₁ hT₂ h₁ h₂).symm)

end ComparisonTheorems.Walker
