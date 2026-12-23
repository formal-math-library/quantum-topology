import Canon.Manifold.TwoFormPower
import Canon.Lemmas.Manifold.WedgeAt
import Canon.Lemmas.Manifold.Dolbeault.TwoFormPower
import Canon.Manifold.HolomorphicSymplecticForm.Sanity

/-!
# Tests for the powers of a 2-form

`σ^0 = 1`, `σ^1 = σ`, and `σ^2` is twice the Pfaffian expression
`σ(a,b) σ(c,d) - σ(a,c) σ(b,d) + σ(a,d) σ(b,c)`; powers multiply by adding exponents, and for
`dz₁ ∧ dz₂ + dz₃ ∧ dz₄` the square is `2` on the standard basis and the cube is zero.
-/

namespace Manifold.TwoFormPowerSanity

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The power of exponent zero is `1`. -/
theorem twoFormPower_zero (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (x : X)
    (v : Fin (2 * 0) → E) : twoFormPower σ 0 x v = 1 := rfl

/-- The first power is the form. -/
theorem twoFormPower_one (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (x : X)
    (u v : E) :
    twoFormPower σ 1 x ![u, v] = (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![u, v] := by
  change wedgeAt (E := E) (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ))
    ((show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).restrictScalars ℝ) ![u, v] = _
  generalize (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) = s
  simp only [wedgeAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (0 + 2)))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  have hswap : s (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = -s ![u, v] :=
    s.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide)
  simp [finSumFinEquiv, Function.comp_def]
  change (2 : ℂ)⁻¹ * s ![u, v] + -((2 : ℂ)⁻¹ * s (![u, v] ∘ Equiv.swap (0 : Fin 2) 1)) = _
  rw [hswap]
  ring

/-- The square of a form is twice its Pfaffian expression. -/
theorem twoFormPower_two (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (x : X)
    (a b c d : E) :
    twoFormPower σ 2 x ![a, b, c, d] =
      2 * ((show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, b] *
            (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![c, d] -
          (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, c] *
            (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b, d] +
          (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, d] *
            (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b, c]) := by
  refine (wedgeAt_two_two (E := E) (twoFormPower σ 1 x)
    ((show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).restrictScalars ℝ) a b c d).trans ?_
  have h := twoFormPower_one σ x
  have hg : ∀ u v : E, ((show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).restrictScalars ℝ) ![u, v] =
      (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![u, v] := fun _ _ => rfl
  simp only [hg]
  erw [h a b, h a c, h a d, h b c, h b d, h c d]
  ring

/-- The power of exponent zero on the line is `1`. -/
theorem twoFormPower_zero_line :
    ∀ (σ : (x : ℂ) → TangentSpace 𝓘(ℂ, ℂ) x [⋀^Fin 2]→L[ℂ] ℂ) (x : ℂ)
      (v : Fin (2 * 0) → ℂ), twoFormPower σ 0 x v = 1 :=
  twoFormPower_zero

/-- The formula for the square on `ℂ⁴`. -/
theorem twoFormPower_two_four :
    ∀ (σ : (x : (ℂ × ℂ) × (ℂ × ℂ)) →
        TangentSpace 𝓘(ℂ, (ℂ × ℂ) × (ℂ × ℂ)) x [⋀^Fin 2]→L[ℂ] ℂ)
      (x a b c d : (ℂ × ℂ) × (ℂ × ℂ)),
      twoFormPower σ 2 x ![a, b, c, d] =
        2 * ((show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, b] *
              (show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![c, d] -
            (show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, c] *
              (show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b, d] +
            (show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![a, d] *
              (show ((ℂ × ℂ) × (ℂ × ℂ)) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b, c]) :=
  twoFormPower_two

/-- The first power on the plane is the form. -/
theorem twoFormPower_one_plane :
    ∀ (σ : (x : ℂ × ℂ) → TangentSpace 𝓘(ℂ, ℂ × ℂ) x [⋀^Fin 2]→L[ℂ] ℂ) (x u v : ℂ × ℂ),
      twoFormPower σ 1 x ![u, v] = (show (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![u, v] :=
  twoFormPower_one

section Standard

open HolomorphicSymplecticFormSanity

/-- For `σ = dz₁ ∧ dz₂ + dz₃ ∧ dz₄` on `ℂ⁴` the square has the value `2` on the standard basis and
the cube vanishes. -/
theorem twoFormPower_standard (x : Fin 4 → ℂ) :
    twoFormPower (fun _ : Fin 4 → ℂ => wedge2 0 1 + wedge2 2 3) 2 x
        ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 2 ∧
      twoFormPower (fun _ : Fin 4 → ℂ => wedge2 0 1 + wedge2 2 3) 3 = 0 := by
  refine ⟨(twoFormPower_two _ x _ _ _ _).trans ?_,
    twoFormPower_eq_zero_of_finrank_lt _ (by simp)⟩
  simp [wedge2_apply]

end Standard

/-- The powers multiply by adding exponents. -/
theorem twoFormPower_mul (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) (j k : ℕ) :
    castDegree (Nat.mul_add 2 j k).symm (wedgeForms (twoFormPower σ j) (twoFormPower σ k)) =
      twoFormPower σ (j + k) :=
  twoFormPower_add σ j k

end

end Manifold.TwoFormPowerSanity
