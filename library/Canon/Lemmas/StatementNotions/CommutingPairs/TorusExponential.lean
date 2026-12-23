/-
Exponentials of tangent vectors of a torus, and tori with conjugate Lie algebras.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.CommutingPairs.Points
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Conjugation of tori and their exponentials

The value of a function at the exponential of a tangent vector of a torus is the sum of the
exponential series of the vector, for the convolution product, at this function.  So conjugate
vectors of two tori have conjugate exponentials.  A torus is determined by its Lie algebra, so a
torus whose Lie algebra is conjugate into that of another torus is conjugate into it.

## Main results

* `StatementNotions.CommutingPairs.conj_torusPoints_eq`: conjugate exponentials.
* `StatementNotions.CommutingPairs.exists_conj_torusPoints_eq`: conjugation of tori.
-/

noncomputable section

open AffineGroup WithConv
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {X Λ : Type*} [AddCommGroup X]
  [AddCommGroup Λ] {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- The convolution powers of a tangent vector of a torus. -/
theorem characterForm_pow_single (l : X →+ ℂ) (n : ℕ) (x : X) (z : ℂ) :
    (toConv (characterForm l) ^ n).ofConv (.single x z) = z * l x ^ n := by
  induction n generalizing z with
  | zero => simp [LinearMap.convOne_apply]
  | succ n ih =>
    rw [pow_succ, LinearMap.convMul_apply]
    simp [AddMonoidAlgebra.comul_single, ih, characterForm_single, pow_succ, mul_left_comm]

/-- The value of a function at the exponential of a tangent vector of a torus is a series. -/
theorem hasSum_torusPoints (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X) {l : X →+ ℂ}
    {τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ} (hτ : ∀ x, τ.hom (.single x 1) = Complex.exp (l x))
    (f : H) : HasSum (fun n : ℕ ↦
      (toConv (PointDerivation.toForm ℂ H (torusLie φ l)) ^ n).ofConv f / n.factorial)
        ((torusPoints φ τ).hom f) := by
  have h1 (n : ℕ) : (toConv (PointDerivation.toForm ℂ H (torusLie φ l)) ^ n).ofConv f =
      (toConv (characterForm l) ^ n).ofConv (φ f) :=
    congrArg (fun ψ : WithConv (H →ₗ[ℂ] ℂ) ↦ ψ.ofConv f)
      (map_pow (formPullback φ) (toConv (characterForm l)) n).symm
  simp only [h1]
  change HasSum _ (τ.hom (φ f))
  induction φ f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa [add_div] using ha.add hb
  | single x z =>
    have h2 := (NormedSpace.expSeries_div_hasSum_exp (l x)).mul_left z
    have h3 : AddMonoidAlgebra.single x z = z • (.single x 1 : AddMonoidAlgebra ℂ X) := by simp
    rw [h3, map_smul, hτ, Complex.exp_eq_exp_ℂ]
    simpa [characterForm_pow_single, mul_div_assoc] using h2

/-- Conjugate vectors of two tori have conjugate exponentials. -/
theorem conj_torusPoints_eq {g : Points ℂ H ℂ} {l : X →+ ℂ} {l₀ : Λ →+ ℂ}
    (h : PointDerivation.adjoint g.hom (torusLie φ l) = torusLie φ₀ l₀)
    {τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ} {τ₀ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hτ : ∀ x, τ.hom (.single x 1) = Complex.exp (l x))
    (hτ₀ : ∀ x, τ₀.hom (.single x 1) = Complex.exp (l₀ x)) :
    g * torusPoints φ τ * g⁻¹ = torusPoints φ₀ τ₀ := by
  refine Points.ext fun f ↦ ?_
  have h1 := hasSum_torusPoints (φ.comp (pointConjugationHom g.hom)) hτ f
  rw [show torusLie (φ.comp (pointConjugationHom g.hom)) l = torusLie φ₀ l₀ from h] at h1
  exact (apply_conj g _ f).trans (h1.unique (hasSum_torusPoints φ₀ hτ₀ f))

/-- A torus whose Lie algebra is conjugate into that of another torus is conjugate into it. -/
theorem exists_conj_torusPoints_eq [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hφ₀ : Function.Surjective φ₀) {g : Points ℂ H ℂ}
    (h : ∀ x, PointDerivation.adjoint g.hom (PointDerivation.map φ x) ∈
      (PointDerivation.map φ₀).range) (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    ∃ τ₀, g * torusPoints φ τ * g⁻¹ = torusPoints φ₀ τ₀ := by
  let ψ := φ.comp (pointConjugationHom g.hom)
  have hle : LinearMap.range (PointDerivation.map ψ).toLinearMap ≤
      LinearMap.range (PointDerivation.map φ₀).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact h x
  obtain ⟨τ₀, hτ₀⟩ := (mem_range_torusPointHom_iff hφ₀ (g * torusPoints φ τ * g⁻¹)).2 fun f hf ↦ by
    have h1 : f ∈ RingHom.ker (ψ : H →ₐ[ℂ] AddMonoidAlgebra ℂ X) := by
      rw [ker_eq_generatedIdeal_range_map, mem_generatedIdeal] at hf ⊢
      exact fun D hD ↦ hf D (Algebra.adjoin_mono (Set.image_mono hle) hD)
    exact (apply_conj g _ f).trans ((congrArg τ.hom h1).trans (map_zero _))
  exact ⟨τ₀, hτ₀.symm⟩

end StatementNotions.CommutingPairs

end
