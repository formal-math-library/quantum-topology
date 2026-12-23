/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingProduct
import Canon.Lemmas.OblomkovRozansky.ProductIdentification

/-!
# A product with a crossing resolves the forms on its image

Combined with a transfer from the forms on the image, the general step of the relations gives
that the convolution of a stabilisation with a crossing resolves the forms on the image. An
isomorphism of the left factor up to homotopy is kept by the convolution with a third.

## Main results

* `OblomkovRozansky.exists_isResolvedBy_image_mul_crossing`.
* `OblomkovRozansky.nonempty_iso_convolutionObj_left`.
-/

noncomputable section

open CategoryTheory MatrixFactorization TensorProduct EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} {j : Fin (n - 1)}
  {X Y : MixedFactorization (configurationSpace n 2) (potential n)} {ι : Type} [Fintype ι]
  [LinearOrder ι]
  {Z W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The potential pulled back by `π₁₃` vanishes on the fibre over the graph closure. -/
theorem potential_proj13_eq_zero
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    {z : (configurationSpace n 3).Point} (hz : z ∈ equationLocus Z j) :
    potential n ((proj13 n).toMorphism.toFun z) = 0 := by
  obtain ⟨hz, h⟩ := (mem_equationLocus hX₁).1 hz
  exact (outerPotential_eq_mul hX₀ hX₁ hz).trans (mul_eq_zero_of_right _ h)

/-- **A stabilisation times a crossing resolves the forms on the image**, given a transfer of
these to the fixed forms on the fibre. -/
theorem exists_isResolvedBy_image_mul_crossing
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    {hX : X.LeftTrivial} {Φ : X.carrier ≃ₗ[ℂ] (Finset ι → ℂ)}
    {rowX : ι → (configurationSpace n 2).leftInvariants} (hMX : X.IsKoszulModel hX Φ rowX)
    (hDX : ∀ v, KoszulAugmentation.block hX Φ ∅ ∅
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ v) = 0)
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    (hY : IsKoszulStabilisation (crossingRow j) (crossingRowWeight j) χ₀ (lowerCount n + 1) Y)
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hP : IsRelativePresentation (configurationSpace n 3)
      ((proj23 n).preimageLocus (parabolicGraph j)) (fibreProduct Z j)
      fun a => pullInvariant (proj12 n) (rowX a).2)
    (hPd : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (dualLocus Z j)
      fun _ : Fin 1 => fibreDual j)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j)
    (hW : ∀ w ∈ W, potential n w = 0) {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
    (htransfer : ∀ ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ,
      (∀ x v, ρ x v =
        KoszulAugmentation.bottomAction hMX (restrictTorus n (proj12 n).copies x.1, x.2) 1 *
          (crossingTop j χ₀ (restrictTorus n (proj23 n).copies x.1) : ℂ) *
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
        ((configurationSpace n 2).locusOperator W 0) := by
  obtain ⟨C, ρ, hC, hρ, hres⟩ :=
    exists_isResolvedBy_mul_crossing hZY hX₀ hX₁ hMX hDX hY hχ₀ hP hPd hPe
  obtain ⟨f, hf⟩ := htransfer ρ hρ
  exact ⟨C, hC, isResolvedBy_image hW (fun z hz => potential_proj13_eq_zero hX₀ hX₁ hz) hres hf⟩

/-- The convolution with a fixed right factor keeps isomorphisms up to homotopy. -/
theorem nonempty_iso_convolutionObj_left
    {X X' : MixedFactorization (configurationSpace n 2) (potential n)}
    (Y : MixedFactorization (configurationSpace n 2) (potential n))
    (h : Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj X')) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj (convolutionObj X Y) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj (convolutionObj X' Y)) :=
  h.map fun e => (convolution n).mapIso
    (Iso.prod e (Iso.refl ((CategoryTheory.Quotient.functor homotopic).obj Y)))

end OblomkovRozansky
