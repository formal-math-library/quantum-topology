import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.HigherCategory.SegalSpace.ObjectSpace
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback

/-!
# Evaluation of symmetric monoidal functors at an object

For symmetric monoidal complete `n`-fold Segal spaces the space of objects is the underlying
`∞`-groupoid. We define evaluation of functors at an object, with values in that space, and the
full sub-`∞`-groupoid of fully dualisable objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace GammaSpace

variable {n : ℕ}

/-- Evaluation at an object `x` of `P`, as a map from the space of maps `P ⟶ C` to the space of
objects of `C`.

-/
noncomputable def evalObject (P C : GammaSpace n) (x : P.Object) :
    mapSpace P C ⟶ C.objectSpace :=
  { app := fun a ↦ ↾fun φ ↦ (φ.app (SegalGamma.mk 1, op (MultiSimplex.zero n))).app a
      ((P.objectSpace.map (SimplexCategory.const a.unop ⦋0⦌ 0).op x),
        SSet.stdSimplex.objEquiv.symm (𝟙 a.unop))
    naturality := fun a b f ↦ by
      ext φ
      refine Eq.trans ?_ ((φ.app (SegalGamma.mk 1, op (MultiSimplex.zero n))).naturality_apply f _)
      refine congrArg ((φ.app (SegalGamma.mk 1, op (MultiSimplex.zero n))).app b) (Prod.ext ?_ ?_)
      · show P.objectSpace.map (SimplexCategory.const b.unop ⦋0⦌ 0).op x = _
        exact Functor.map_comp_apply P.objectSpace (SimplexCategory.const a.unop ⦋0⦌ 0).op f x
      · exact congrArg SSet.stdSimplex.objEquiv.symm
          ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm) }

/-- The full sub-`∞`-groupoid of fully dualisable objects in the underlying `∞`-groupoid: the
union of the components of the space of objects that consist of them.


-/
def fullyDualizableGroupoid (C : GammaSpace n) : C.objectSpace.Subcomplex :=
  componentsSubcomplex _ {c | ∃ x : C.Object, SSet.π₀.mk x = c ∧ C.IsFullyDualizable x}

end GammaSpace

/-- An `n`-uple simplicial space is an `∞`-groupoid when it is essentially constant: each
degeneracy out of the space of objects is a weak equivalence.

-/
def MultiSimplicialSpace.IsEssentiallyConstant {n : ℕ} (X : MultiSimplicialSpace n) : Prop :=
  ∀ k : MultiSimplex n, IsWeakEquivalence (X.map (MultiSimplex.toZero k).op)

end Canon
