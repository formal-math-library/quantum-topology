/-
Walker's correction term vanishes at central characters.
-/
import Canon.Lemmas.Walker.Turning.Unmoved

/-!
# The correction term of a central character

At a character `χ` with `χ² = 1` the normal vectors of a handlebody are those of the trivial
character, and an isotopy compatible with the stratification does not move them.  So Walker's
correction term is `0` there.

## Main results

* `ComparisonTheorems.Walker.IsArgument.add_neg_eq_two_mul`
* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_zero_of_isArgument`
* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_zero_of_range`
-/

open Function Set
open Matrix (specialUnitaryGroup)
open scoped Real

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]

/-- The contribution of one handlebody to the correction term vanishes at a character with trivial
square, if the Lagrangian subspaces do not change when the character is multiplied by it. -/
theorem IsArgument.add_neg_eq_two_mul {a b : Fin g → F} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {l : E →ₗ[ℝ] (Additive F →+ ℝ)} (hl : ∀ γ, Continuous fun y => l y γ) {L : E → Set (F → ℂ)}
    {T : E → ℝ} (hT : IsArgument a b l L T) {x : E} (hx : character (l x) ^ 2 = 1)
    (hL : ∀ y, L (y + x) = L y) : T x + T (-x) + 2 * logarithmForm a b (l x) = 2 * T 0 := by
  obtain ⟨m, hm⟩ := exists_eq_half hx a
  obtain ⟨k, hk⟩ := exists_eq_half hx b
  have h1 := hT.add_half hm hk fun i => hl _
  have h2 := (hT.comp (f := fun y => y + x) (by fun_prop) (fun y => map_add l y x) hL).sub_eq_sub h1
    0 (-x)
  have h3 : 2 * logarithmForm a b (l x) =
      ∑ i, 4 * l x (.ofMul (a i)) * (m i + k i) := by
    rw [logarithmForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, hk]
    ring
  simp only [Function.comp_apply, zero_add, neg_add_cancel, map_zero, map_neg,
    AddMonoidHom.zero_apply, AddMonoidHom.neg_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    mul_neg, neg_mul, Finset.sum_neg_distrib] at h2
  linear_combination h2 + h3

/-- At a logarithm of a character with trivial square the normal vectors of the representations that
come from a free group are those without it. -/
theorem normalVectors_basisLogarithm_add (x : FreeGroupBasis (Fin g) G₁) {q : F →* G₁}
    (hq : Surjective q) {y : Fin g → ℝ} (hy : character (basisLogarithm x q y) ^ 2 = 1)
    (y' : Fin g → ℝ) :
    normalVectors (range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q)
        (character (basisLogarithm x q (y' + y))) =
      normalVectors (range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q)
        (character (basisLogarithm x q y')) := by
  have h1 : ∀ γ, ((x.lift fun i => Circle.exp (2 * π * (y' + y) i)) γ : ℂ) ^ 2 =
      ((x.lift fun i => Circle.exp (2 * π * y' i)) γ : ℂ) ^ 2 := hq.forall.2 fun γ => by
    have h2 := DFunLike.congr_fun hy γ
    have h3 : character (basisLogarithm x q (y' + y)) γ ^ 2 =
        character (basisLogarithm x q y') γ ^ 2 := by
      rw [map_add, character_add, MonoidHom.mul_apply, mul_pow]
      exact (congrArg _ h2).trans (mul_one _)
    rw [character_basisLogarithm, character_basisLogarithm] at h3
    exact_mod_cast congrArg ((↑) : Circle → ℂ) h3
  rw [character_basisLogarithm, character_basisLogarithm, normalVectors_range_comp x hq,
    normalVectors_range_comp x hq]
  simp only [IsCrossed, h1]

/-- **The correction term vanishes at characters with trivial square**, for representations that
come from two free groups, if those that move have the same normal vectors there at all times and
their Lagrangian subspaces have continuous arguments. -/
theorem IsCorrectionTerm.eq_zero_of_isArgument {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {x₁ : FreeGroupBasis (Fin g) G₁}
    {x₂ : FreeGroupBasis (Fin g) G₂} {q₁ : F →* G₁} {q₂ : F →* G₂} {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c Q₁
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) χ r)
    (hq₁ : Surjective q₁) (hq₂ : Surjective q₂)
    (hR₁ : q₁ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hR₂ : q₂ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hQ₁ : Q₁ 0 = range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
    {T₁ : ℝ × (Fin g → ℝ) → ℝ}
    (hT₁ : IsArgument (evenTerms c) (oddTerms c) (fun s => basisLogarithm x₁ q₁ s.2)
      (fun s => normalVectors (Q₁ s.1) (character (basisLogarithm x₁ q₁ s.2))) T₁)
    (hχ : χ ^ 2 = 1) (hs : ∀ s, normalVectors (Q₁ s) χ = normalVectors (Q₁ 0) χ) : r = 0 := by
  obtain ⟨T₂, hT₂⟩ := exists_isArgument_range c hq₂ hR₂ x₂ continuous_id
  obtain ⟨v₁, v₂, N, hv₁, h₁, hv₂, h₂, -, -⟩ := id h
  obtain ⟨y₁, rfl⟩ := mem_range_basisLogarithm x₁ hq₁ fun r => hQ₁ ▸ hv₁ r
  obtain ⟨y₂, rfl⟩ := mem_range_basisLogarithm x₂ hq₂ hv₂
  have h3 := h.two_mul_eq_of_basis hq₁ hq₂ hR₁ hR₂ hQ₁.subset subset_rfl hT₁ hT₂ h₁ h₂
  have hinv : χ⁻¹ = χ := by rw [inv_eq_iff_mul_eq_one, ← pow_two, hχ]
  -- the contributions of the two sides, at time `0` for the one that moves
  have k₁ := (hT₁.comp (f := fun y : Fin g → ℝ => ((0 : ℝ), y)) (by fun_prop) (fun _ => rfl)
    fun _ => rfl).add_neg_eq_two_mul (continuous_basisLogarithm x₁ q₁) (h₁ ▸ hχ) (by
      simp only [hQ₁]
      exact normalVectors_basisLogarithm_add x₁ hq₁ (h₁ ▸ hχ))
  have k₂ := hT₂.add_neg_eq_two_mul (l := basisLogarithm x₂ q₂) (continuous_basisLogarithm x₂ q₂)
    (h₂ ▸ hχ) (normalVectors_basisLogarithm_add x₂ hq₂ (h₂ ▸ hχ))
  -- the argument does not change with the time
  have k₃ {y : Fin g → ℝ} (hy : character (basisLogarithm x₁ q₁ y) = χ) :
      T₁ (1, y) = T₁ (0, y) := by
    have h4 (f : ℝ → ℝ) (hf : Continuous f) := hT₁.comp (f := fun s : ℝ => (f s, y)) (by fun_prop)
      (fun _ => rfl) (L' := fun _ => normalVectors (Q₁ 0) χ) fun s => by rw [hy, hs]
    have h5 := (h4 id continuous_id).sub_eq_sub (h4 (fun _ => 0) continuous_const) 1 0
    simp only [Function.comp_apply, id] at h5
    linarith
  -- the angles
  have h0 : character (0 : Additive F →+ ℝ) = 1 := sub_self (0 : Additive F →+ ℝ) ▸
    character_sub_eq_one rfl
  have k₄ : normalVectors (Q₁ 0) χ = normalVectors (Q₁ 0) 1 := by
    have h4 := normalVectors_basisLogarithm_add x₁ hq₁ (h₁ ▸ hχ) 0
    rwa [zero_add, h₁, map_zero, h0, ← hQ₁] at h4
  have k₅ : normalVectors (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) χ =
      normalVectors (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) 1 := by
    have h4 := normalVectors_basisLogarithm_add x₂ hq₂ (h₂ ▸ hχ) 0
    rwa [zero_add, h₂, map_zero, h0] at h4
  have k₆ {v : Additive F →+ ℝ} (hv : character v ^ 2 = 1) :
      meetingAngle (evenTerms c) (oddTerms c) v (normalVectors (Q₁ 0) 1)
        (normalVectors (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) 1) =
      meetingAngle (evenTerms c) (oddTerms c) 0 (normalVectors (Q₁ 0) 1)
        (normalVectors (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) 1) := by
    obtain ⟨m, hm⟩ := exists_eq_half hv (evenTerms c)
    obtain ⟨k, hk⟩ := exists_eq_half hv (oddTerms c)
    obtain ⟨V, hV, -⟩ := hT₁.2 (0, 0)
    obtain ⟨W, hW, -⟩ := hT₂.2 0
    simp only [id, map_zero, h0] at hV hW
    rw [← meetingAngle_add_half ⟨V, hV⟩ ⟨W, hW⟩ hm hk, zero_add]
  have h4 : character (-basisLogarithm x₁ q₁ y₁) = χ := by rw [character_neg_log, h₁, hinv]
  rw [hinv, hs, k₄, k₅, k₆ (v := basisLogarithm x₁ q₁ y₁) (by rw [h₁, hχ]),
    k₆ (v := -basisLogarithm x₁ q₁ y₁) (by rw [h4, hχ]), k₃ h₁, k₃ (by rw [map_neg, h4])] at h3
  simp only [Function.comp_apply] at k₁
  linarith

/-- **The correction term vanishes at characters with trivial square**, for two handlebodies that
are not moved. -/
theorem IsCorrectionTerm.eq_zero_of_range {c : FreeGroupBasis (Fin (2 * g)) F} {q₁ : F →* G₁}
    {q₂ : F →* G₂} (hq₁ : Surjective q₁) (hq₂ : Surjective q₂)
    (hR₁ : q₁ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (hR₂ : q₂ (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂) {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c
      (fun _ => range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₁)
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q₂) χ r) (hχ : χ ^ 2 = 1) :
    r = 0 := by
  obtain ⟨T₁, hT₁⟩ := exists_isArgument_range c hq₁ hR₁ x₁ (S := ℝ × (Fin g → ℝ)) continuous_snd
  exact h.eq_zero_of_isArgument (x₂ := x₂) hq₁ hq₂ hR₁ hR₂ rfl hT₁ hχ fun _ => rfl

end ComparisonTheorems.Walker
