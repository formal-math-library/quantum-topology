/-
Walker's correction term of two handlebodies is unique.
-/
import Canon.Lemmas.Walker.Frames.Existence
import Canon.Lemmas.Walker.Perturbation.CentralMoved
import Canon.Lemmas.Walker.Turning.Central

/-!
# The correction term of two handlebodies

Let the representations of two free groups be restricted to a surface group `Γ` and let the first
ones be moved by an isotopy compatible with the stratification.  The Lagrangian subspaces of the
normal vectors have continuous arguments, for all times and all logarithms, and so Walker's
correction term is unique.  It is `0` at the characters with trivial square.

## Main results

* `ComparisonTheorems.Walker.exists_isArgument_movedRestrictions`
* `ComparisonTheorems.Walker.IsCorrectionTerm.unique`
* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_zero_of_sq_eq_one`
-/

open Function Set
open Matrix (specialUnitaryGroup)
open scoped Real

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G G₁ G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₁] [Group G₂]
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- The Lagrangian subspaces of the moved representations of a free group have a continuous
argument, along continuous families of times and logarithms. -/
theorem exists_isArgument_movedRestrictions (hΦ : IsStratifiedIsotopy Φ)
    (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) {j : Γ →* G}
    (hj : Surjective j) (x : FreeGroupBasis (Fin g) G) {S : Type*} [TopologicalSpace S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {τ : S → ℝ} (hτ : Continuous τ)
    {y : S → Fin g → ℝ} (hy : Continuous y) :
    ∃ T, IsArgument (evenTerms c) (oddTerms c) (fun s => basisLogarithm x (j.comp p) (y s))
      (fun s => normalVectors (movedRestrictions p j (Φ (τ s)))
        (character (basisLogarithm x (j.comp p) (y s)))) T := by
  obtain ⟨N, hNi, hN, hNc⟩ := exists_normalMap hΦ hp hj x
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms c
  let η : S → G →* Circle := fun s => x.lift fun i => Circle.exp (2 * π * y s i)
  have hη (s) : character (basisLogarithm x (j.comp p) (y s)) = (η s).comp (j.comp p) :=
    character_basisLogarithm x _ _
  rw [ha, hb] at hR ⊢
  obtain ⟨V, hV⟩ := exists_hasMatrix B (v := fun s => basisLogarithm x (j.comp p) (y s))
    (L := fun s => normalVectors (movedRestrictions p j (Φ (τ s)))
      (character (basisLogarithm x (j.comp p) (y s)))) (N := fun s => N (τ s) (η s))
    (fun k => (continuous_basisLogarithm x _ _).comp hy) (fun s => by rw [hη, hN])
    (fun s => hNi _ _) (fun z γ => continuous_comp_character x (h := fun t χ => N t χ z γ)
      (hNc z γ) hτ (η := η) fun i => by
        have h1 (s) : η s (x i) = Circle.exp (2 * π * y s i) := by simp [η]
        simp only [h1]
        fun_prop)
    (fun s z => isCrossed_of_mem_normalVectors) fun s z => hermitianForm_self_eq_zero (by
      rintro _ ⟨σ, rfl⟩
      change Φ (τ s) (σ.comp j) (p _) = 1
      rw [hR, map_one])
  exact exists_isArgument hV

/-- **The correction term of two handlebodies is unique.** -/
theorem IsCorrectionTerm.unique (hΦ : IsStratifiedIsotopy Φ) {c : FreeGroupBasis (Fin (2 * g)) F}
    {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {χ : F →* Circle} {r r' : ℝ}
    (h : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ r)
    (h' : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ
      r') : r = r' := by
  obtain ⟨T₁, hT₁⟩ := exists_isArgument_movedRestrictions hΦ c hp hR hj₁ x₁
    (S := ℝ × (Fin g → ℝ)) continuous_fst continuous_snd
  obtain ⟨T₂, hT₂⟩ := exists_isArgument_movedRestrictions (Φ := fun _ => 1) .one c hp hR hj₂ x₂
    (τ := fun _ => 0) continuous_const continuous_id
  exact h.unique_of_isArgument h' (hj₁.comp hp) (hj₂.comp hp)
    (by rw [MonoidHom.comp_apply, hR, map_one]) (by rw [MonoidHom.comp_apply, hR, map_one])
    (by rw [hΦ.zero]; rfl) subset_rfl hT₁ hT₂

/-- **The correction term vanishes at characters with trivial square**, as at the trivial one. -/
theorem IsCorrectionTerm.eq_zero_of_sq_eq_one (hΦ : IsStratifiedIsotopy Φ)
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ r)
    (hχ : χ ^ 2 = 1) : r = 0 := by
  obtain ⟨T₁, hT₁⟩ := exists_isArgument_movedRestrictions hΦ c hp hR hj₁ x₁
    (S := ℝ × (Fin g → ℝ)) continuous_fst continuous_snd
  have h0 : movedRestrictions p j₁ (Φ 0) =
      range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp (j₁.comp p) := by
    rw [hΦ.zero]
    rfl
  obtain ⟨v₁, -, -, hv₁, rfl, -⟩ := id h
  obtain ⟨y₁, rfl⟩ := mem_range_basisLogarithm x₁ (q := j₁.comp p) (hj₁.comp hp)
    fun r => h0.subset (hv₁ r)
  refine h.eq_zero_of_isArgument (x₂ := x₂) (q₂ := j₂.comp p) (hj₁.comp hp) (hj₂.comp hp)
    (by rw [MonoidHom.comp_apply, hR, map_one]) (by rw [MonoidHom.comp_apply, hR, map_one]) h0 hT₁
    hχ fun s => ?_
  -- the isotopy does not move normal vectors at central characters
  have h1 (s) : movedRestrictions p j₁ (Φ s) = (fun ρ => ρ.comp p) '' (Φ s ''
      range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) := by
    rw [← range_comp, ← range_comp]
    rfl
  have h2 : character (basisLogarithm x₁ (j₁.comp p) y₁) =
      ((x₁.lift fun i => Circle.exp (2 * π * y₁ i)).comp j₁).comp p :=
    character_basisLogarithm x₁ _ _
  rw [h2] at hχ ⊢
  have h3 : ∀ γ, (((x₁.lift fun i => Circle.exp (2 * π * y₁ i)).comp j₁) γ : ℂ) ^ 2 = 1 :=
    hp.forall.2 fun γ => congrArg ((↑) : Circle → ℂ) (DFunLike.congr_fun hχ γ)
  rw [h1, h1, normalVectors_image_comp hp, normalVectors_image_comp hp,
    normalVectors_image_of_sq_eq_one hΦ s h3, normalVectors_image_of_sq_eq_one hΦ 0 h3]

end ComparisonTheorems.Walker
