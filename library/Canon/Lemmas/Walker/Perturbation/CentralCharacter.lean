/-
The representations of two handlebodies meet cleanly at the central ones.
-/
import Canon.Lemmas.Walker.Passage.Characters
import Canon.Lemmas.Walker.Perturbation.Side

/-!
# Clean meetings at central representations

At a character `χ` with `χ² = 1` the normal vectors are the homomorphisms to the complex numbers.
If no real homomorphism comes from both handlebodies, as for a rational homology sphere, then the
representations of the two handlebodies meet cleanly there, without any perturbation.

## Main results

* `ComparisonTheorems.Walker.isRegularAt_range`
* `ComparisonTheorems.Walker.meetCleanly_of_sq_eq_one`
-/

open Function Matrix Set

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂] {χ : Γ →* Circle}

/-- The representations that come from a free group have complex normal spaces. -/
theorem isRegularAt_range (x : FreeGroupBasis (Fin g) G) {j : Γ →* G} (hj : Surjective j)
    (hχ : abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) :
    IsRegularAt (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ := by
  simpa using isRegularAt_image_range x hj (Φ := fun _ => 1) .one 0 hχ

/-- A crossed homomorphism for a character with trivial square is a homomorphism. -/
theorem IsCrossed.exists_addMonoidHom {y : Γ → ℂ} (hy : IsCrossed χ y)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1) : ∃ f : Additive Γ →+ ℂ, ∀ γ, f (Additive.ofMul γ) = y γ :=
  ⟨{  toFun := fun γ => y γ.toMul
      map_zero' := hy.apply_one
      map_add' := fun γ δ => (hy γ.toMul δ.toMul).trans (by rw [hχ, one_mul]) }, fun _ => rfl⟩

/-- At a character with trivial square the normal vectors of the representations that come from
another group are homomorphisms of that group. -/
theorem exists_addMonoidHom_of_mem_normalVectors {j : Γ →* G} (hj : Surjective j)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (h : abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) {z : Γ → ℂ}
    (hz : z ∈ normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ) :
    ∃ f : Additive G →+ ℂ, ∀ γ, f (Additive.ofMul (j γ)) = z γ := by
  obtain ⟨χ', rfl⟩ := exists_comp_eq_of_abelianRep_mem (p := MonoidHom.id Γ) surjective_id hj h
  rw [← image_univ] at hz
  obtain ⟨y, hy, rfl⟩ := (normalVectors_image_comp hj univ χ').subset hz
  obtain ⟨f, hf⟩ := (isCrossed_of_mem_normalVectors hy).exists_addMonoidHom (hj.forall.2 hχ)
  exact ⟨f, fun γ => hf _⟩

/-- **Clean meetings at central representations.**  If no real homomorphism comes from both free
groups, the two sets of representations meet cleanly at the characters with trivial square. -/
theorem meetCleanly_of_sq_eq_one (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (h₁ : abelianRep χ ∈ range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
    (h₂ : abelianRep χ ∈ range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) :
    MeetCleanly (range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) χ := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz₁, hz₂⟩
    obtain ⟨f₁, hf₁⟩ := exists_addMonoidHom_of_mem_normalVectors hj₁ hχ h₁ hz₁
    obtain ⟨f₂, hf₂⟩ := exists_addMonoidHom_of_mem_normalVectors hj₂ hχ h₂ hz₂
    have hr := hj (Complex.reAddGroupHom.comp f₁) (Complex.reAddGroupHom.comp f₂) fun γ =>
      congrArg Complex.re ((hf₁ γ).trans (hf₂ γ).symm)
    have hi := hj (Complex.imAddGroupHom.comp f₁) (Complex.imAddGroupHom.comp f₂) fun γ =>
      congrArg Complex.im ((hf₁ γ).trans (hf₂ γ).symm)
    exact ⟨0, funext fun γ => (zero_mul _).trans ((hf₁ γ).symm.trans
      (Complex.ext (w := 0) (DFunLike.congr_fun hr _) (DFunLike.congr_fun hi _))).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(isRegularAt_range x₁ hj₁ h₁).coboundary_mem c,
      (isRegularAt_range x₂ hj₂ h₂).coboundary_mem c⟩

end ComparisonTheorems.Walker
