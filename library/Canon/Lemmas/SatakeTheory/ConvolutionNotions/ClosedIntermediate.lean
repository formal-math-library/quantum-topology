/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness

/-!
# Intermediate extensions of closed subvarieties

The intermediate extension of the structure sheaf of a closed smooth irreducible subvariety is the
direct image of its functions.

## Main results

* `ClassicalLanglands.IsIntermediateExtensionOfStructure.nonempty_iso_pushforwardDModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K M : SheafOfModules.{u} R} {W : Opens X}

/-- A map over an open that holds every point is a map. -/
def homOfOver (hW : ⊤ ≤ W) (s : K.over W ⟶ M.over W) : K ⟶ M where
  val :=
    { app := fun V => ModuleCat.ofHom (Y := M.val.obj V)
        { toFun := overApp (V := V.unop) s (le_top.trans hW)
          map_add' := overApp_add (V := V.unop) s (le_top.trans hW)
          map_smul' := overApp_smul (V := V.unop) s (le_top.trans hW) }
      naturality := fun {V V'} f => by
        ext x
        exact (overApp_map (V := V.unop) (V' := V'.unop) s (le_top.trans hW) (le_top.trans hW)
          f.unop.le x).symm }

/-- Sheaves of modules isomorphic over an open that holds every point are isomorphic. -/
def isoOfOver (hW : ⊤ ≤ W) (e : K.over W ≅ M.over W) : K ≅ M where
  hom := homOfOver hW e.hom
  inv := homOfOver hW e.inv
  hom_inv_id := by
    ext V x
    exact congr(($(e.hom_inv_id)).val.app (op (Over.mk (homOfLE (le_top.trans hW)))) x)
  inv_hom_id := by
    ext V x
    exact congr(($(e.inv_hom_id)).val.app (op (Over.mk (homOfLE (le_top.trans hW)))) x)

end SheafOfModules

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] [IrreducibleSpace Z.left]
  (f : Z ⟶ X) [IsClosedImmersion f.left]

/-- **The intermediate extension of a closed subvariety is the direct image of its functions.** -/
theorem IsIntermediateExtensionOfStructure.nonempty_iso_pushforwardDModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range f.left) M) :
    Nonempty (M ≅ (ClassicalLanglands.pushforwardDModule f).obj (structureModule Z)) := by
  obtain ⟨e⟩ := nonempty_iso_over_pushforward f hM
  exact ⟨SheafOfModules.isoOfOver (top_le_coborderRange_of_isClosedImmersion f) e⟩

end ClassicalLanglands

end
