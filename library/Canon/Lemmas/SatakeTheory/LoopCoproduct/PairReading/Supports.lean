/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftImageVanishing
import Canon.Lemmas.LanglandsSatake.Fibre.SwapPairLevels
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductWindows
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairSupports

/-!
# The module in which the cohomology of convolutions is read

The cohomology of a convolution `A ⋆ B` is read in the exterior product of the lifts of `A` and `B`
to windows. This module is holonomic and lives on the products of loops and lattices of every level
from that of both objects on.

## Main results

* `SatakeTheory.exists_supports_windowPair`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] standardDModuleDerived smooth_graphAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)

/-- **The exterior product of the lifts of two objects** is holonomic and lives on the products of
loops and lattices of every level from that of both objects on. -/
theorem exists_supports_windowPair (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ L N b, n ≤ L → L ≤ N → L ≤ b →
      IsHolonomicDModule (((externalProduct _ _).obj (windowObj ρ P A b (N + b))).obj
        (windowObj ρ P B 0 b)) ∧
      ∀ V : (loopFactors ρ N b).left.Opens,
        Disjoint (V : Set (loopFactors ρ N b).left) (windowPart ρ L N b) →
          IsZeroOn (((externalProduct _ _).obj (windowObj ρ P A b (N + b))).obj
            (windowObj ρ P B 0 b)) V := by
  refine ⟨max (satakeLevel ρ P A) (satakeLevel ρ P B), fun L N b hn hN hb => ?_⟩
  have hA := (hasSatakeLevel_satakeLevel ρ P A).mono ((le_max_left _ _).trans hn)
  have hB := (hasSatakeLevel_satakeLevel ρ P B).mono ((le_max_right _ _).trans hn)
  refine ⟨isHolonomicDModule_externalProduct (smooth_graphAmbient_prod ρ b (N + b) 0 b)
    (isHolonomicDModule_graphLift ρ (hA.2 _ (hN.trans (Nat.le_add_right N b))).1.1)
    (isHolonomicDModule_graphLift ρ (hB.2 _ hb).1.1), fun V hV O hO => ?_⟩
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (windowPart ρ L N b).compl (differentialOperatorSheaf (loopFactors ρ N b))))
  exact (isZeroOn_homology_of_isZero_restrict (holonomicOn_windowPart ρ hA hB hN hb).2 0).of_iso
    ((singleFunctorCompHomologyFunctorIso _ 0).app _) O fun x hx => Set.disjoint_left.1 hV (hO hx)

end SatakeTheory

end
