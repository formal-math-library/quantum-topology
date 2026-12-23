import Canon.ClassicalLanglands.DModule.IntermediateExtension

/-!
# Components of the conditions on D-modules

The conditions that a D-module is coherent, holonomic or an intermediate extension are
conjunctions. These are their parts that do not speak of generators or charts.

## Main results

* `ClassicalLanglands.IsHolonomicDModule.isQuasicoherent`
* `ClassicalLanglands.IsIntermediateExtensionOfStructure.isHolonomic`
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

section Coherent

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A coherent D-module is quasi-coherent. -/
theorem IsCoherentDModule.isQuasicoherent (h : IsCoherentDModule M) : isQuasicoherentDModule X M :=
  h.1

/-- A holonomic D-module is coherent. -/
theorem IsHolonomicDModule.isCoherent (h : IsHolonomicDModule M) : IsCoherentDModule M :=
  h.1

/-- A holonomic D-module is quasi-coherent. -/
theorem IsHolonomicDModule.isQuasicoherent (h : IsHolonomicDModule M) :
    isQuasicoherentDModule X M :=
  h.isCoherent.isQuasicoherent

end Coherent

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Y : Set X.left} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The clauses of an intermediate extension that do not speak of charts. -/
private theorem clauses (h : IsIntermediateExtensionOfStructure X Y M) :
    IsHolonomicDModule M ∧ IsZeroOn M ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X N →
        IsZeroOn N ⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩ →
          (∀ f : N ⟶ M, f = 0) ∧ ∀ g : M ⟶ N, g = 0 :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- An intermediate extension is holonomic. -/
theorem IsIntermediateExtensionOfStructure.isHolonomic
    (h : IsIntermediateExtensionOfStructure X Y M) : IsHolonomicDModule M :=
  (clauses h).1

/-- An intermediate extension vanishes off the closure of the subvariety. -/
theorem IsIntermediateExtensionOfStructure.isZeroOn
    (h : IsIntermediateExtensionOfStructure X Y M) :
    IsZeroOn M ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩ :=
  (clauses h).2.1

/-- An intermediate extension has no maps from or to modules on the boundary. -/
theorem IsIntermediateExtensionOfStructure.eq_zero
    (h : IsIntermediateExtensionOfStructure X Y M)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
    (hN0 : IsZeroOn N ⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩) :
    (∀ f : N ⟶ M, f = 0) ∧ ∀ g : M ⟶ N, g = 0 :=
  (clauses h).2.2 N hN hN0

end SatakePackage.ClassicalLanglands
