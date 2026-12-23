/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity
import Canon.Lemmas.OblomkovRozansky.PushResolution
import Canon.Lemmas.OblomkovRozansky.StabilisationResolution
import Canon.OblomkovRozansky.Convolution

/-!
# Products identified with factorisations of images

A factorisation resolving the fixed forms on a fibre product resolves the forms on the image as
soon as these map to the fixed forms by an acyclic map. So two convolutions, or a convolution and
a stabilisation, that resolve the forms on one image with one action are isomorphic up to
homotopy.

## Main results

* `OblomkovRozansky.isResolvedBy_image`.
* `OblomkovRozansky.nonempty_iso_of_isResolvedBy_image`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ}
  {W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
  {C C' X Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- A resolution of the fixed forms on a subset of `𝒳_3` lifts to the forms on the image. -/
theorem isResolvedBy_image (hW : ∀ w ∈ W, potential n w = 0)
    {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
    (hF : ∀ z ∈ F, potential n ((proj13 n).toMorphism.toFun z) = 0)
    {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}
    (h : C.IsResolvedBy ((proj13 n).locusInvariantsAction F ρ)
      ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)))
    {f : (configurationSpace n 2).LocusForms W ℂ →ₗ[ℂ] (proj13 n).locusInvariants F ρ}
    (hf : IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
      ((proj13 n).locusInvariantsAction F ρ) ((configurationSpace n 2).locusOperator W 0)
      ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f) :
    C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
      ((configurationSpace n 2).locusOperator W 0) :=
  h.lift (potential_mem_leftInvariants n)
    ((proj13 n).isSemilinearFactor_fixedEnd_of_comp (potential_mem_leftInvariants n) _
      (BorelSpace.isSemilinearFactor_locusOperator_zero _ hF))
    (BorelSpace.isSemilinearFactor_locusOperator_zero _ hW)
    (BorelSpace.Projection.locusInvariantsAction_smul _) (BorelSpace.locusAction_smul ψ) hf

/-- Factorisations isomorphic to ones resolving the forms on one image with one action are
isomorphic up to homotopy. -/
theorem nonempty_iso_of_isResolvedBy_image (hW : ∀ w ∈ W, potential n w = 0)
    (eX : Nonempty (C ≅ X)) (eY : Nonempty (C' ≅ Y))
    (hC : C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
      ((configurationSpace n 2).locusOperator W 0))
    (hC' : C'.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
      ((configurationSpace n 2).locusOperator W 0)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj Y) :=
  let ⟨e⟩ := eX
  let ⟨e'⟩ := eY
  (hC.nonempty_iso hC' (potential_mem_leftInvariants n)
    (BorelSpace.isSemilinearFactor_locusOperator_zero _ hW)
    (BorelSpace.locusAction_smul ψ)).map fun i =>
    (CategoryTheory.Quotient.functor homotopic).mapIso e.symm ≪≫ i ≪≫
      (CategoryTheory.Quotient.functor homotopic).mapIso e'

end OblomkovRozansky
