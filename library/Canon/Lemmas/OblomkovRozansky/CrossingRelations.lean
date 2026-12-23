/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ImageBottom
import Canon.Lemmas.OblomkovRozansky.ProductPresentations
import Canon.Lemmas.OblomkovRozansky.StabilisationTimesCrossing

/-!
# The steps of the relations between negative crossings

A stabilisation of a presented image times a negative crossing resolves the forms on the next
image once the equation of the crossing presents its fibre and a transfer is given. A stabilisation
of an image resolves the forms on it, so it may replace a product that does, before the next
crossing.

## Main results

* `OblomkovRozansky.exists_isResolvedBy_bottomScalar`.
* `OblomkovRozansky.exists_isResolvedBy_step`.
* `OblomkovRozansky.nonempty_iso_stabilisation`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {row : ι → (configurationSpace n 2).leftInvariants}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
  {p₀ : ℕ} {Z W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {l : List ι}
  {r : (configurationSpace n 2).ring →ₐ[ℂ] (configurationSpace n 2).leftInvariants}
  {X Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- A stabilisation resolves the forms on its zeros with the scalar action of its bottom. -/
theorem exists_isResolvedBy_bottomScalar
    (hX : IsKoszulStabilisation (fun a => (row a : (configurationSpace n 2).Point → ℂ)) χ
      (fun s => χ₀ s) p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n 2 μ) = μ) (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hpres : IsInvariantPresentation (configurationSpace n 2) Z row l r) :
    X.IsResolvedBy ((configurationSpace n 2).locusAction Z (bottomScalar χ₀ p₀))
      ((configurationSpace n 2).locusOperator Z 0) := by
  obtain ⟨ρ, hρ, h⟩ :=
    hX.exists_isResolvedBy hχ hχ₀G hχG hpres (potential_mem_leftInvariants n)
  rwa [show ρ = bottomScalar χ₀ p₀ from MonoidHom.ext fun x => LinearMap.ext fun v => hρ x.1 x.2 v]
    at h

/-- **The step of the relations**: a stabilisation of a presented image times a negative crossing
resolves the forms on the next image. -/
theorem exists_isResolvedBy_step {j : Fin (n - 1)}
    (hX : IsKoszulStabilisation (fun a => (row a : (configurationSpace n 2).Point → ℂ)) χ
      (fun s => χ₀ s) p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n 2 μ) = μ) (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hpres : IsInvariantPresentation (configurationSpace n 2) Z row l r)
    (hrowY : ∀ a, ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g →
      (row a).1 w = (row a).1 w')
    (hY : IsNegativeCrossing j Y)
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j)
    (hW : ∀ w ∈ W, potential n w = 0) {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
    (htransfer : ∀ ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ,
      (∀ x v, ρ x v =
        (χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
          ((x.2 : ℤ) : ℂ) ^ p₀ * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
          (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v) →
      ∃ f : (configurationSpace n 2).LocusForms W ℂ →ₗ[ℂ]
          (proj13 n).locusInvariants (equationLocus Z j) ρ,
        IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
          ((proj13 n).locusInvariantsAction (equationLocus Z j) ρ)
          ((configurationSpace n 2).locusOperator W 0)
          ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj X Y) ∧
      C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
        ((configurationSpace n 2).locusOperator W 0) :=
  exists_isResolvedBy_image_of_stabilisation hX hχ hχG hχ₀G hY hZY hX₀ hX₁
    (isRelativePresentation_leftFactor hpres.isRelativePresentation hrowY hZY parabolicGraph_free)
    (isRelativePresentation_fibreDual hZY) hPe hW htransfer

/-- A product resolving the forms on an image with the action of a stabilisation of it is
isomorphic to the stabilisation. -/
theorem nonempty_iso_stabilisation {C S : MixedFactorization (configurationSpace n 2)
      (potential n)}
    (hC : Nonempty (C ≅ convolutionObj X Y))
    (hres : C.IsResolvedBy ((configurationSpace n 2).locusAction Z (bottomScalar χ₀ p₀))
      ((configurationSpace n 2).locusOperator Z 0))
    (hS : IsKoszulStabilisation (fun a => (row a : (configurationSpace n 2).Point → ℂ)) χ
      (fun s => χ₀ s) p₀ S)
    (hχ : ∀ a μ, χ a (scalingElement n 2 μ) = μ) (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hpres : IsInvariantPresentation (configurationSpace n 2) Z row l r)
    (hZ : ∀ z ∈ Z, potential n z = 0) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj (convolutionObj X Y) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj S) :=
  nonempty_iso_of_isResolvedBy_image hZ hC ⟨Iso.refl S⟩ hres
    (exists_isResolvedBy_bottomScalar hS hχ hχG hχ₀G hpres)

end OblomkovRozansky
