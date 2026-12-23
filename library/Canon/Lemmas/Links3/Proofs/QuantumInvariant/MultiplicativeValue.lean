import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The Reshetikhin–Turaev invariant of manifolds that need not be connected

In the proofs the Reshetikhin–Turaev invariant of a closed oriented three-manifold is the product of
the surgery values of the manifolds in a decomposition of it as a disjoint union.  This is the
official invariant, which is the product over the connected components.

## Main results

* `Published3.Links.MultiplicativeValues.isMultiplicativeReshetikhinTuraevValue_iff`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published3.Links.MultiplicativeValues

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- **The Reshetikhin–Turaev invariant**: for a modular category and its twist, and for a closed
oriented manifold, `Canon.IsMultiplicativeReshetikhinTuraevValue` is the official invariant. -/
theorem isMultiplicativeReshetikhinTuraevValue_iff (D : k) (M : BordismB.ClosedOrientedManifold 3)
    (z : k) :
    Canon.IsMultiplicativeReshetikhinTuraevValue k C D M.toOther z ↔
      ReshetikhinTuraev.IsInvariant k (TensorCat.otherTwist C) D M.carrier M.orientation z := by
  classical
  have hmod : TensorCat.IsModular k (TensorCat.otherTwist C) :=
    TensorCat.isModular_of_otherModular k
  have hsimple (X : C) (hX : Simple X) : IsSimpleObject k X :=
    have h : IsSimpleObject k (Canon.SimpleClass.mk X).rep :=
      Canon.HasScalarEnd_o.bijective_smul_id
    h.of_iso (Canon.SimpleClass.rep_mk X).some
  constructor
  · intro h
    exact (ReshetikhinTuraev.isInvariant_iff_multiplicativeValue h.1 hmod hsimple M z).2 h
  · intro h
    refine (ReshetikhinTuraev.isInvariant_iff_multiplicativeValue ?_ hmod hsimple M z).1 h
    have h' := TensorCat.otherSphericalDim_eq k (TensorCat.isRibbon_otherTwist C) hmod.1
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at h'
    exact h.2.1.trans h'.symm

end Published3.Links.MultiplicativeValues
