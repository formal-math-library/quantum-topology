import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Quotient
import Canon.Published3.TensorCat.NegligibleIdeal

/-!
# The negligible ideal of interpolation data

The charged sums at the last point are a trace on the category of interpolation data. Its negligible
morphisms are closed under tensor products with identities, so they are the negligible ideal of the
trace, and the model is the quotient by this ideal.

## Main results

* `Published3.Links.Interpolation.negligibleHom_eq`, `Published3.Links.Interpolation.negligible_eq`:
  the ideals are equal.
* `Published3.Links.Interpolation.model_eq`: the quotients are equal.
-/

open CategoryTheory MonoidalCategory StatementNotions

namespace Published3.Links.Interpolation

variable (D : Interpolation)

/-- **Negligible morphisms.**  The negligible morphisms at the last point are the members of the
negligible ideal of the charged sums. -/
theorem negligibleHom_eq (X Y : D.Cat) :
    Interpolation.negligibleHom X Y = (negligibleIdeal (fun X : D.Cat => Interpolation.value X)
      Interpolation.value_comp_comm).hom X Y := by
  ext f
  refine ⟨fun hf W Z g => D.negligible.whiskerRight_mem (D.negligible.whiskerLeft_mem W hf) Z g,
    fun hf g => ?_⟩
  have h := hf (𝟙_ _) (𝟙_ _) (((ρ_ _).hom ≫ (λ_ Y).hom ≫ g) ≫ (λ_ X).inv ≫ (ρ_ _).inv)
  have e : (𝟙_ D.Cat ◁ f) ▷ 𝟙_ D.Cat ≫ ((ρ_ _).hom ≫ (λ_ Y).hom ≫ g) ≫ (λ_ X).inv ≫ (ρ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ X).hom ≫ f ≫ g) ≫ (λ_ X).inv ≫ (ρ_ _).inv := by
    simp
  rw [e, Interpolation.value_comp_comm] at h
  simpa using h

/-- **Negligible ideals.**  The negligible ideal at the last point is that of the charged sums. -/
theorem negligible_eq :
    D.negligible = negligibleIdeal (fun X : D.Cat => Interpolation.value X)
      Interpolation.value_comp_comm :=
  TensorIdeal.ext' (negligibleHom_eq D)

/-- **Quotients.**  The model is the quotient by the negligible ideal of the charged sums, as a
linear monoidal category. -/
theorem model_eq :
    D.Model = (negligibleIdeal (fun X : D.Cat => Interpolation.value X)
      Interpolation.value_comp_comm).Quotient :=
  congrArg TensorIdeal.Quotient (negligible_eq D)

end Published3.Links.Interpolation
