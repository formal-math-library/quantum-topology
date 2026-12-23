/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairFactorKunneth
import Canon.Lemmas.SatakeTheory.PairData.PointSlice

/-!
# The Gysin maps of a slice of the family of pairs

The family of pairs is a product with the line, in a way that carries each slice to a slice, so the
Gysin maps of its slices are bijective on the classes of holonomic modules.

## Main results

* `SatakeTheory.LoopCoproduct.bijective_gysinClass_pairs`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement ClassicalLanglands.ProperComparison LanglandsSatake Abelian
open scoped Polynomial
open Polynomial (X C)

noncomputable section

namespace SatakeTheory.LoopCoproduct

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  zariskiTopologyPoints smooth_line smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b c : ℕ) (s : k)
  [Smooth ((graphAmbient ρ b c ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 b).hom]

/-- Following by the cut of the slice of pairs is bijective. -/
theorem bijective_comp_cut_pairs {M : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))} (hM : IsHolonomicDModule M) (n : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule _)
      ((modulePullback (pairRetraction ρ b c (X : k[X]) (Polynomial.aeval s))).obj M) n =>
        x.comp (cut (pairParameter ρ b c (X - C s : k[X])) _) rfl := by
  obtain ⟨v⟩ := nonempty_structureModule_iso_externalProduct (graphAmbient ρ b c ⨯ baseOver k k[X])
    (graphAmbient ρ 0 b)
  exact bijective_comp_of_source_iso v _
    (bijective_comp_cut_pairRetraction ρ b c s hM (Iso.refl _) rfl n)

variable [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom]
  {p : (graphAmbient ρ b c ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 b ⟶
    graphAmbient ρ b c ⨯ graphAmbient ρ 0 b}
  (hp : p = pairRetraction ρ b c (X : k[X]) (Polynomial.aeval s))
  {f : Γ(((graphAmbient ρ b c ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 b).left, ⊤)}
  (hf : f = pairParameter ρ b c (X - C s : k[X]))
  [(sliceImage p f).Additive] [PreservesFiniteLimits (sliceImage p f)]
  [PreservesFiniteColimits (sliceImage p f)] [PreservesFiniteLimits (modulePullback p)]
  [PreservesFiniteColimits (modulePullback p)]

include hp hf in
/-- **The Gysin map of the slice of pairs is bijective** on the functions. -/
theorem bijective_gysinClass_pairs
    (r : structureModule ((graphAmbient ρ b c ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 b) ⟶
      (modulePullback p).obj (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)))
    [IsIso r] : Function.Bijective (gysinClass (sliceImage p f) ((Ext.mk₀ r).comp
      (cut f ((modulePullback p).obj (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))))
        (zero_add 1)) (N := structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) (m := 0)
          (add_zero 1)) := by
  have h : IsHolonomicDModule (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) :=
    isHolonomicDModule_structureModule
  refine bijective_gysinClass_slice p f r ?_ ?_
  · subst hp
    exact bijective_comp_mapExactFunctor_pairRetraction ρ b c s h h r 0
  · subst hp hf
    exact bijective_comp_cut_pairs ρ b c s h 0

end SatakeTheory.LoopCoproduct

end
