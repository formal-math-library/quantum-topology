/-
The orbit decomposition of a representation space with semisimple reducible representations.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ReducedFiniteCharacters

/-!
# Orbits when the characters are finite and the reducible representations diagonalisable

If all reducible representations of a group are diagonalisable and it has finitely many characters,
its space of representations is the disjoint union of finitely many clopen conjugacy orbits, one
for each point of the character scheme. Each representation has no common eigenvector, or commutes
with one of its values whose trace squared is not four, or is central and alone in its orbit.

## Main results

* `FarTopology.SkeinFloer.isClopen_conjOrbit_of_diagonalisable`: the orbits are clopen.
* `FarTopology.SkeinFloer.irreducible_or_regular_value_or_central`: the three kinds of orbit.
-/

open Matrix CharacterVariety
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G]
  (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
    ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)

include hd in
/-- The orbit is the fibre over the point of the character scheme. -/
theorem conjOrbit_eq_fibre (ρ : G →* SL(2, ℂ)) :
    conjOrbit ρ = {τ | charPoint τ = charPoint ρ} := by
  ext τ
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨A, rfl⟩
    exact (charPoint_eq_iff _ _).2 (character_conjRep A ρ)
  · exact exists_conjRep_eq_of_character_eq_of_diagonalisable hd ((charPoint_eq_iff _ _).1 h).symm

include hd in
/-- **The orbits are open and closed** when there are finitely many characters. -/
theorem isClopen_conjOrbit_of_diagonalisable [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)]
    (ρ : G →* SL(2, ℂ)) : @IsClopen _ (repTopology G) (conjOrbit ρ) := by
  let _ := repTopology G
  have hclosed : ∀ η : G →* SL(2, ℂ), IsClosed {τ : G →* SL(2, ℂ) | charPoint τ = charPoint η} := by
    intro η
    simp only [charPoint_eq_iff, funext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_character_apply g) continuous_const
  have hcompl : (conjOrbit ρ)ᶜ =
      ⋃ χ ∈ {χ : CharRing ℂ G →ₐ[ℂ] ℂ | χ ≠ charPoint ρ}, {τ | charPoint τ = χ} := by
    ext τ
    simp [conjOrbit_eq_fibre hd]
  refine ⟨conjOrbit_eq_fibre hd ρ ▸ hclosed ρ, isClosed_compl_iff.1 ?_⟩
  rw [hcompl]
  refine (Set.toFinite _).isClosed_biUnion fun χ _ => ?_
  obtain ⟨η, rfl⟩ := exists_charPoint_eq χ
  exact hclosed η

include hd in
/-- **The three kinds of orbit.** -/
theorem irreducible_or_regular_value_or_central (ρ : G →* SL(2, ℂ)) :
    (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) ∨
      (∃ g₀, (ρ g₀).1.trace ^ 2 ≠ 4 ∧ ∀ g, ρ g * ρ g₀ = ρ g₀ * ρ g) ∨
      ((∀ g, ρ g = 1 ∨ ρ g = -1) ∧ conjOrbit ρ = {ρ}) := by
  by_cases hρ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v
  · obtain ⟨P, hP⟩ := hd ρ hρ
    have hcomm : ∀ g k, ρ g * ρ k = ρ k * ρ g := fun g k => by
      refine (MulAut.conj P).injective ?_
      simp only [map_mul, MulAut.conj_apply]
      obtain ⟨X, hX⟩ : ∃ X, X = P * ρ g * P⁻¹ := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = P * ρ k * P⁻¹ := ⟨_, rfl⟩
      obtain ⟨hX01, hX10⟩ := hX ▸ hP g
      obtain ⟨hY01, hY10⟩ := hY ▸ hP k
      rw [← hX, ← hY]
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hX01, hX10, hY01, hY10, mul_comm]
    by_cases h4 : ∃ g₀, (ρ g₀).1.trace ^ 2 ≠ 4
    · obtain ⟨g₀, hg₀⟩ := h4
      exact Or.inr (Or.inl ⟨g₀, hg₀, fun g => hcomm g g₀⟩)
    · push Not at h4
      have hcentral : ∀ g, ρ g = 1 ∨ ρ g = -1 := fun g => by
        obtain ⟨D, hD⟩ : ∃ D, D = P * ρ g * P⁻¹ := ⟨_, rfl⟩
        obtain ⟨h01, h10⟩ := hP g
        rw [← hD] at h01 h10
        have hdet := D.det_coe
        have htr : D.1.trace ^ 2 = 4 := by
          rw [hD, SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
            ← mul_assoc, inv_mul_cancel, one_mul]
          exact h4 g
        rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
        rw [Matrix.trace_fin_two] at htr
        have heq : D.1 0 0 = D.1 1 1 := by
          have : (D.1 0 0 - D.1 1 1) ^ 2 = 0 := by linear_combination htr - 4 * hdet
          exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        have hρg : ρ g = P⁻¹ * D * P := by rw [hD]; group
        rw [← heq] at hdet
        rcases mul_self_eq_one_iff.1 hdet with h | h
        · left
          have hD1 : D = 1 := Subtype.ext (Matrix.ext fun i j => by
            fin_cases i <;> fin_cases j <;> simp [h01, h10, h, ← heq])
          rw [hρg, hD1, mul_one, inv_mul_cancel]
        · right
          have hD1 : D = -1 := Subtype.ext (Matrix.ext fun i j => by
            fin_cases i <;> fin_cases j <;> simp [h01, h10, h, ← heq])
          rw [hρg, hD1, mul_neg, mul_one, neg_mul, inv_mul_cancel]
      refine Or.inr (Or.inr ⟨hcentral, Set.eq_singleton_iff_unique_mem.2
        ⟨⟨1, conjRep_one_eq ρ⟩, ?_⟩⟩)
      rintro _ ⟨A, rfl⟩
      refine MonoidHom.ext fun g => ?_
      rcases hcentral g with h | h <;> rw [conjRep_apply_eq, h] <;> simp
  · exact Or.inl hρ

end FarTopology.SkeinFloer
