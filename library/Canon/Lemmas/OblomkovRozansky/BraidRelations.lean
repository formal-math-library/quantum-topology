/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPairRelations
import Canon.Lemmas.OblomkovRozansky.LocusVanishingCongr
import Canon.Lemmas.OblomkovRozansky.PathImages

/-!
# The relations between positive crossings from resolutions of images

Two crossings of disjoint pairs commute as both products resolve the forms on one image with one
action. For the cubic relation each product of two is replaced by a stabilisation of its image,
and the two products of three resolve the forms on the image of one side.

Route: the relations come from resolutions of the forms on the images and the uniqueness of such
resolutions, in place of the row operations of Oblomkov and Rozansky.

## Main results

* `OblomkovRozansky.nonempty_iso_of_isResolvedBy_congr`.
* `OblomkovRozansky.nonempty_iso_cubic_of_steps`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ} {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
  {W W' : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {C C' X Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- Products resolving the forms on images with the same vanishing functions are isomorphic. -/
theorem nonempty_iso_of_isResolvedBy_congr (hW' : ∀ w ∈ W', potential n w = 0)
    (h : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ W, a z = 0) ↔ ∀ z ∈ W', a z = 0)
    (eX : Nonempty (C ≅ X)) (eY : Nonempty (C' ≅ Y))
    (hC : C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
      ((configurationSpace n 2).locusOperator W 0))
    (hC' : C'.IsResolvedBy ((configurationSpace n 2).locusAction W' ψ)
      ((configurationSpace n 2).locusOperator W' 0)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj Y) :=
  nonempty_iso_of_isResolvedBy_image hW' eX eY
    (hC.map (BorelSpace.isAcyclicMap_locusCongr h (potential n) ψ)) hC'

/-- Crossings of disjoint pairs of strands commute once both products resolve the forms on their
images with the bottom of the pair. -/
theorem nonempty_iso_far_of_resolutions {i j : Fin (n - 1)}
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    {P Q C C' : MixedFactorization (configurationSpace n 2) (potential n)}
    (eC : Nonempty (C ≅ convolutionObj P Q)) (eC' : Nonempty (C' ≅ convolutionObj Q P))
    (hC : C.IsResolvedBy
      ((configurationSpace n 2).locusAction (pathLocus i.val [j.val])
        (bottomScalar (farBottomCharacter i j) (lowerCount n + 2)))
      ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val]) 0))
    (hC' : C'.IsResolvedBy
      ((configurationSpace n 2).locusAction (pathLocus j.val [i.val])
        (bottomScalar (farBottomCharacter j i) (lowerCount n + 2)))
      ((configurationSpace n 2).locusOperator (pathLocus j.val [i.val]) 0)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj (convolutionObj P Q) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj (convolutionObj Q P)) := by
  rw [farBottomCharacter_comm j i] at hC'
  exact nonempty_iso_of_isResolvedBy_congr (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    (fun a _ => by rw [pathLocus_far_comm hij]) eC eC' hC hC'

/-- **The cubic relation from its steps**: the pairs are isomorphic to factorisations `S`, `S'`,
whose products with the third crossings resolve the forms on the image of one side. -/
theorem nonempty_iso_cubic_of_steps {i j : Fin (n - 1)}
    {P Q S S' C C' : MixedFactorization (configurationSpace n 2) (potential n)}
    (eS : Nonempty (((CategoryTheory.Quotient.functor homotopic).obj (convolutionObj P Q) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj S))
    (eS' : Nonempty (((CategoryTheory.Quotient.functor homotopic).obj (convolutionObj Q P) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj S'))
    (eC : Nonempty (C ≅ convolutionObj S P)) (eC' : Nonempty (C' ≅ convolutionObj S' Q))
    (hC : C.IsResolvedBy
      ((configurationSpace n 2).locusAction (pathLocus i.val [j.val, i.val])
        (bottomScalar (tripleBottomCharacter i) (lowerCount n + 3)))
      ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val, i.val]) 0))
    (hC' : C'.IsResolvedBy
      ((configurationSpace n 2).locusAction (pathLocus i.val [j.val, i.val])
        (bottomScalar (tripleBottomCharacter i) (lowerCount n + 3)))
      ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val, i.val]) 0)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj
        (convolutionObj (convolutionObj P Q) P) :
          LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor homotopic).obj
        (convolutionObj (convolutionObj Q P) Q)) := by
  obtain ⟨a⟩ := nonempty_iso_convolutionObj_left P eS
  obtain ⟨b⟩ := nonempty_iso_convolutionObj_left Q eS'
  obtain ⟨c⟩ := nonempty_iso_of_isResolvedBy_image
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw) eC eC' hC hC'
  exact ⟨a ≪≫ c ≪≫ b.symm⟩

end OblomkovRozansky
