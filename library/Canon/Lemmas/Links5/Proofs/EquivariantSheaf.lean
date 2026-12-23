/-
The two equivalences of equivariant modules with sheaves on the quotient stack of a representation
variety.
-/
import Canon.Lemmas.Links5.Proofs.EquivariantSheaf.Fibers
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.QuasiCoherent
import Canon.Published5.EquivariantEquivalence

/-!
# Sheaves of equivariant modules on a character stack: the two versions agree

The factorization homology of surfaces uses the functor `Canon.EquivariantModule.toSheaf` from
equivariant modules on a representation variety to sheaves on its quotient stack, and the
equivalence `Canon.EquivariantModule.equivalenceQCoh`.  `Published5.EquivariantModule.toSheaf` is
the functor of the source.  Its sheaves are defined on all torsors, those of the other functor only
on the trivial torsors.  The two functors agree after restriction to the trivial torsors, and this
restriction is an equivalence.

## Main definitions

* `Links5.EquivariantSheaf.toSheafIso`: the two functors agree.
* `Links5.EquivariantSheaf.equivalenceQCohIso`: the two equivalences agree.

## Main results

* `Links5.EquivariantSheaf.isEquivalence_restriction`: the two categories of sheaves are equivalent.
-/

open CategoryTheory Published5

universe u

noncomputable section

namespace Links5.EquivariantSheaf

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- The sheaf of an equivariant module on the quotient stack, restricted to the trivial torsors, is
the sheaf on the trivial torsors of the same equivariant module. -/
def toSheafIso : EquivariantModule.toSheaf ⋙ restriction k H Γ ≅
    moduleFunctor k H Γ ⋙ Canon.EquivariantModule.toSheaf k H Γ :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ (PresheafOfModules.isoMk
      (fun X => LinearEquiv.toModuleIso
        (X₁ := Fiber (EquivariantModule.toSheaf.obj M) (pointOf X.unop.unop))
        (X₂ := fiber M X.unop.unop)
        (LinearEquiv.ofBijective _ (bijective_sectionsToFiber M X.unop.unop)))
      fun _ _ f => ModuleCat.hom_ext (LinearMap.ext (sectionsToFiber_map M f.unop.unop))))
    fun α => Canon.CharacterStackPoint.qcoh_hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext (sectionsToFiber_app α))

/-- The restriction of quasi-coherent sheaves to the trivial torsors is an equivalence. -/
instance isEquivalence_restriction : (restriction k H Γ).IsEquivalence :=
  have : (EquivariantModule.toSheaf ⋙ restriction k H Γ).IsEquivalence :=
    Functor.isEquivalence_of_iso toSheafIso.symm
  Functor.isEquivalence_of_comp_left EquivariantModule.toSheaf _

/-- The equivalence of equivariant modules with sheaves on the quotient stack, restricted to the
trivial torsors, is the equivalence with sheaves on the trivial torsors. -/
def equivalenceQCohIso : EquivariantModule.equivalenceQCoh.functor ⋙ restriction k H Γ ≅
    moduleFunctor k H Γ ⋙ (Canon.EquivariantModule.equivalenceQCoh k H Γ).functor :=
  toSheafIso

end Links5.EquivariantSheaf
