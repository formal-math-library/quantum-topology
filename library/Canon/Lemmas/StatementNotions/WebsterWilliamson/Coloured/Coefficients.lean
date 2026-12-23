import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory

/-!
# Coefficients of the powers of a class

Let the powers of the class of a character on the source of a smooth map, up to the exponent
`n - 1`, be a basis of the cohomology of the source over that of the target. Then every class on the
source has coefficients. The highest coefficient is the direct image for a bundle of projective
spaces.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.powerSum`: the combinations of the powers.
* `WebsterWilliamson.QuotientStack.FlagTheory.coefficient`: the coefficients of a class.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.coefficient_map`: the coefficients are natural.
-/

open CategoryTheory

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R) {S S' : QuotientStack k}
  {φ : Map S S'} (hφ : φ.IsSmooth) (χ : Character S) {n : ℕ}

/-- The combination of the powers of the class of a character with given coefficients. -/
def powerSum (n : ℕ) : (Fin n → T.H S') →ₗ[R] T.H S :=
  ∑ i : Fin n, (T.mul χ ^ (i : ℕ)) ∘ₗ T.pull hφ ∘ₗ LinearMap.proj i

theorem powerSum_apply (y : Fin n → T.H S') :
    T.powerSum hφ χ n y = ∑ i : Fin n, (T.mul χ ^ (i : ℕ)) (T.pull hφ (y i)) := by
  simp [powerSum]

/-- The powers of a class remain a basis on the source of a map that does not change the
cohomology. -/
theorem bijective_powerSum_of_comp_eq {U : QuotientStack k} {ψ : Map U S} (hψ : ψ.IsSmooth)
    {θ : Map U S'} (hθ : θ.IsSmooth) (h : φ.comp ψ = θ) {χ' : Character U}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : U.Group A),
      χ.value A (ψ.onGroup A g) = χ'.value A g) (h₁ : Function.Bijective (T.pull hψ))
    (h₂ : Function.Bijective (T.powerSum hφ χ n)) :
    Function.Bijective (T.powerSum hθ χ' n) := by
  convert h₁.comp h₂
  funext y
  rw [Function.comp_apply, powerSum_apply, powerSum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((T.pull_mul_pow hψ hχ i _).trans
    (congrArg _ (T.pull_pull_of_eq hφ hψ hθ h _))).symm

variable {T hφ χ} (h : Function.Bijective (T.powerSum hφ χ n))

/-- The coefficient of a power of the class of a character. -/
def coefficient (i : Fin n) : T.H S →ₗ[R] T.H S' :=
  LinearMap.proj i ∘ₗ (LinearEquiv.ofBijective _ h).symm.toLinearMap

theorem coefficient_powerSum (i : Fin n) (y : Fin n → T.H S') :
    coefficient h i (T.powerSum hφ χ n y) = y i :=
  congrFun ((LinearEquiv.ofBijective _ h).symm_apply_apply y) i

theorem coefficient_of_eq {n' : ℕ} (hn : n = n') (h' : Function.Bijective (T.powerSum hφ χ n'))
    (i : Fin n) : coefficient h i = coefficient h' (Fin.cast hn i) := by
  subst hn
  rfl

/-- The coefficients are natural for additive maps that commute with inverse images and with the
product with the class. -/
theorem coefficient_map {U U' : QuotientStack k} {ψ : Map U U'} {hψ : ψ.IsSmooth} {χ' : Character U}
    (h' : Function.Bijective (T.powerSum hψ χ' n)) (f : T.H S →+ T.H U) (f' : T.H S' →+ T.H U')
    (hf : ∀ y, f (T.pull hφ y) = T.pull hψ (f' y)) (hf' : ∀ x, f (T.mul χ x) = T.mul χ' (f x))
    (i : Fin n) (x : T.H S) : coefficient h' i (f x) = f' (coefficient h i x) := by
  obtain ⟨y, rfl⟩ := h.2 x
  have hp (m : ℕ) (x : T.H S) : f ((T.mul χ ^ m) x) = (T.mul χ' ^ m) (f x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hf']
  rw [coefficient_powerSum, powerSum_apply, map_sum, ← coefficient_powerSum h' i fun i ↦ f' (y i),
    powerSum_apply]
  simp only [hp, hf]

end WebsterWilliamson.QuotientStack.FlagTheory
