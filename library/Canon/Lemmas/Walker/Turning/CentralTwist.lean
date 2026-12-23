/-
The correction term of an isotopy that is multiplied by a central character.
-/
import Canon.Lemmas.Walker.Sweep.CentralTwist
import Canon.Lemmas.Walker.Turning.Conjugate

/-!
# The correction term after multiplication by a central character

A character `ε` with the values `1` and `-1` that extends to the first handlebody acts on the
representations by multiplication.  It changes neither the normal vectors nor the representations
that extend to the handlebody.  So the correction term of `ε χ`, for the isotopy that is conjugated
by this action, has the same contribution of the first handlebody as the correction term of `χ` for
the given isotopy.

## Main result

* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_sub_of_centralMul`
-/

open Matrix unitInterval

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- **The correction term in three parts**, for an isotopy that is multiplied by a central character
`ε`.  The first part and the angle are those of the given isotopy. -/
theorem IsCorrectionTerm.eq_sub_of_centralMul {c : FreeGroupBasis (Fin (2 * g)) F}
    (ha : a = Casson.IsCassonOrientation.evenTerms c)
    (hb : b = Casson.IsCassonOrientation.oddTerms c) {ε χ : F →* Circle} (hε : ε ^ 2 = 1)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {r : ℝ}
    (h : IsCorrectionTerm c (fun s => centralMul hε '' Q₁ s) Q₂ (ε * χ) r)
    (hQ : centralMul hε '' Q₁ 0 = Q₁ 0)
    (hQ₁ : ∀ s, ∀ ρ ∈ Q₁ s, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ₂ : ∀ ρ ∈ Q₂, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ₁' : ∀ s, ∀ k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s)
    (hQ₂' : ∀ k, ∀ ρ ∈ Q₂, SU2Rep.conj k ρ ∈ Q₂) {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    {l₁ : E₁ →ₗ[ℝ] (Additive F →+ ℝ)} {l₂ : E₂ →ₗ[ℝ] (Additive F →+ ℝ)}
    (hc : ∀ i, Continuous fun x => l₁ x (.ofMul (a i)))
    (hl₁ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₁ 0) → v ∈ LinearMap.range l₁)
    (hl₂ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₂) → v ∈ LinearMap.range l₂)
    (h₁ : ∀ x y, intersectionForm a b (l₁ x) (l₁ y) = 0)
    (h₂ : ∀ x y, intersectionForm a b (l₂ x) (l₂ y) = 0) {T₁ : I × E₁ → ℝ} {T₂ : E₂ → ℝ}
    (hT₁ : IsArgument a b (fun p : I × E₁ => l₁ p.2)
      (fun p => normalVectors (Q₁ p.1) (character (l₁ p.2))) T₁)
    (hT₂ : IsArgument a b l₂ (fun x => normalVectors Q₂ (character (l₂ x))) T₂)
    {e x₁ : E₁} {x₂ : E₂} (he : character (l₁ e) = ε) (hx₁ : character (l₁ x₁) = χ)
    (hx₂ : character (l₂ x₂) = ε * χ) :
    r = T₁ (1, x₁) - T₁ (0, 0) + logarithmForm a b (l₁ x₁)
      - (T₂ x₂ - T₂ 0 + logarithmForm a b (l₂ x₂))
      - (meetingAngle a b (l₁ x₁) (normalVectors (Q₁ 1) χ) (normalVectors Q₂ (ε * χ))
        - meetingAngle a b 0 (normalVectors (Q₁ 0) 1) (normalVectors Q₂ 1)) := by
  have he' : character (l₁ e) ^ 2 = 1 := by rw [he, hε]
  have hn (s : ℝ) (y : E₁) : normalVectors (centralMul hε '' Q₁ s) (character (l₁ (y + e))) =
      normalVectors (Q₁ s) (character (l₁ y)) := by
    rw [map_add, character_add, he, mul_comm, normalVectors_centralMul]
  -- an argument for the multiplied isotopy
  have hT := ((hT₁.comp (f := fun p : I × E₁ => (p.1, p.2 - e)) (by fun_prop) (fun _ => rfl)
    fun _ => rfl).add_of_sq_eq_one he' fun i => (hc i).comp (by fun_prop)).comp continuous_id
      (v' := fun p : I × E₁ => l₁ p.2) (fun p => by rw [id, ← map_add, sub_add_cancel])
      (L' := fun p => normalVectors (centralMul hε '' Q₁ p.1) (character (l₁ p.2)))
      fun p => by rw [id, ← hn, sub_add_cancel]
  have hQε (s : ℝ) : ∀ ρ ∈ centralMul hε '' Q₁ s, ρ (SU2Rep.commutatorProd a b g) = 1 := by
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [centralMul_apply, hQ₁ s ρ hρ, mul_one, abelianRep, MonoidHom.comp_apply,
      character_commutatorProd, map_one]
  have hQε' (s : ℝ) (k) : ∀ ρ ∈ centralMul hε '' Q₁ s,
      SU2Rep.conj k ρ ∈ centralMul hε '' Q₁ s := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨_, hQ₁' s k ρ hρ, centralMul_conj hε k ρ⟩
  have hx : character (l₁ (x₁ + e)) = ε * χ := by rw [map_add, character_add, he, hx₁, mul_comm]
  have e₁ := h.eq_sub ha hb hQε hQ₂ hQε' hQ₂' (hQ.symm ▸ hl₁) hl₂ h₁ h₂ hT hT₂ hx hx₂
  simp only [Function.comp_apply, id, add_sub_cancel_right, zero_sub, hQ] at e₁
  have e₂ := (hT₁.comp (f := fun x : E₁ => ((0 : I), x)) (by fun_prop) (fun _ => rfl)
    fun _ => by rw [Set.Icc.coe_zero]).add_eq (hQ₁ 0) (hQ₁' 0) h₁ he'
      (fun y => by simpa only [hQ] using hn 0 y) (-e)
  have e₃ := logarithmForm_add (a := a) (b := b) (l₁ x₁) (l₁ e)
  have e₄ := logarithmForm_add (a := a) (b := b) (l₁ (-e)) (l₁ e)
  have hx' : character (l₁ (x₁ + e)) ^ 2 = character (l₁ x₁) ^ 2 := by
    rw [hx, hx₁, mul_pow, hε, one_mul]
  obtain ⟨V, hV, -⟩ := hT₁.2 (1, x₁)
  obtain ⟨W, hW, -⟩ := hT₂.2 x₂
  simp only [Set.Icc.coe_one, hx₁] at hV
  simp only [hx₂] at hW
  have e₅ := meetingAngle_eq_of_sq_eq hx' (hV.of_sq_eq hx'.symm) (hW.of_sq_eq (by rw [hx₂, hx]))
  rw [h₁, ← map_add] at e₃ e₄
  rw [neg_add_cancel] at e₄
  rw [Function.comp_apply, Function.comp_apply, neg_add_cancel] at e₂
  rw [normalVectors_centralMul, e₅] at e₁
  linear_combination e₁ + e₃ + e₂ - e₄

end ComparisonTheorems.Walker
