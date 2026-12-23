/-
Homomorphisms out of the skein algebra of tangles.
-/
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# Homomorphisms out of the skein algebra of tangles

When the parameter satisfies `A + A⁻¹ = 1`, the skein algebra of tangles of a thickened surface
has a homomorphism to the ground ring that sends the class of every stated boundary tangle to
`1`: the skein relation `T₊ = A T₀ + A⁻¹ T∞` is respected because `A + A⁻¹ = 1`, and the trivial
loop relation `T ⊔ O = -(A² + A⁻²) T` because then `A² + A⁻² = -1`.

## Main results

* `Skein.TangleSkein.exists_algHom_mk_eq_one`: the homomorphism that is `1` on every tangle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.TangleSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The constant augmentation.**  If `A + A⁻¹ = 1` in the ground ring, there is a homomorphism
of algebras from the skein algebra of tangles to the ground ring that sends the class of every
stated boundary tangle to `1`. -/
theorem exists_algHom_mk_eq_one (o : Manifold.Orientation I S) (X : Set S) (L : Type*)
    {R : Type*} [CommRing R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ f : TangleSkein o X L R A →ₐ[R] R,
      ∀ T : StatedTangle I X L, f (TangleSkein.mk o X L R A T) = 1 := by
  obtain ⟨φ, hsingle⟩ : ∃ φ : (StatedTangle.Class I X L →₀ R) →ₗ[R] R,
      ∀ (c : StatedTangle.Class I X L) (r : R), φ (Finsupp.single c r) = r :=
    ⟨Finsupp.linearCombination R (fun _ => (1 : R)), fun c r => by
      simp [Finsupp.linearCombination_single]⟩
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hsq : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = -1 := by
    have h2 : ((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) + ((A⁻¹ : Rˣ) : R)) = 1 := by
      rw [hA, one_mul]
    linear_combination h2 - 2 * hAA
  have hsub : ∀ (c₁ c₂ c₃ : StatedTangle.Class I X L) (r₂ r₃ : R),
      φ (Finsupp.single c₁ 1 - r₂ • Finsupp.single c₂ 1 - r₃ • Finsupp.single c₃ 1) =
        1 - r₂ - r₃ := by
    intro c₁ c₂ c₃ r₂ r₃
    simp only [map_sub, map_smul, hsingle, smul_eq_mul, mul_one]
  have hadd : ∀ (c₁ c₂ : StatedTangle.Class I X L) (r : R),
      φ (Finsupp.single c₁ 1 + r • Finsupp.single c₂ 1) = 1 + r := by
    intro c₁ c₂ r
    simp only [map_add, map_smul, hsingle, smul_eq_mul, mul_one]
  have hker : TangleSkein.relSubmodule o X L R A ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Tp, T0, Ti, -, rfl⟩ | ⟨T, T', -, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact (hsub _ _ _ _ _).trans (by linear_combination -hA)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact (hadd _ _ _).trans (by linear_combination hsq)
  let f₀ : TangleSkein o X L R A →ₗ[R] R := (TangleSkein.relSubmodule o X L R A).liftQ φ hker
  have hmk : ∀ T : StatedTangle I X L, f₀ (TangleSkein.mk o X L R A T) = 1 := fun T =>
    hsingle _ 1
  have hmul : ∀ x y : TangleSkein o X L R A, f₀ (x * y) = f₀ x * f₀ y := by
    intro x y
    refine induction_on (p := fun x => f₀ (x * y) = f₀ x * f₀ y) o X L R A x (fun T₁ => ?_)
      (by rw [zero_mul, map_zero, zero_mul])
      (fun x₁ x₂ h₁ h₂ => by rw [add_mul, map_add, h₁, h₂, map_add, add_mul])
      (fun r x₁ h₁ => by
        rw [smul_mul_assoc, map_smul, h₁, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
    refine induction_on (p := fun y => f₀ (mk o X L R A T₁ * y) = f₀ (mk o X L R A T₁) * f₀ y)
      o X L R A y (fun T₂ => ?_) (by rw [mul_zero, map_zero, mul_zero])
      (fun y₁ y₂ h₁ h₂ => by rw [mul_add, map_add, h₁, h₂, map_add, mul_add])
      (fun r y₁ h₁ => by
        rw [mul_smul_comm, map_smul, h₁, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
    rw [mk_mul_mk, hmk, hmk, hmk, mul_one]
  exact ⟨AlgHom.ofLinearMap f₀ (by rw [one_def, hmk]) hmul, hmk⟩

end Skein.TangleSkein
