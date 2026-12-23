import Canon.Lemmas.Supplements.CobordismAction.Proofs.RigidBraidedObjects
import Canon.Lemmas.Supplements.PresentableMorita.Basic
import Canon.Lemmas.Supplements.PresentableMorita.Chains
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion
import Canon.Lemmas.Supplements.PresentableMorita.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualPart

/-!
# Rigid braided categories as pointed (∞,3)-categories with adjoints

Lurie's (∞,3)-categories `D` and `E` (On the classification of topological field theories, pp.
107-109) have as objects the (∞,3)-categories with adjoints, resp. those with a base object, and as
1-morphisms correspondences.  We take those with one object and one 1-morphism.  These are braided
categories `C` in which all objects have duals.

A correspondence `C × Dᵒᵖ → Spaces` is a functor from presheaves on `C` to presheaves on `D` that
preserves colimits.  So a braided category is given by its presheaves, an algebra with two
compatible multiplications among presentable infinity-categories, and `D` is the part with duals of
the Morita category of these algebras.  In `E` there are points: a bimodule `M` has an object `m`,
and a map `F` from `M` to `N` has an arrow from `n` to `F m`, an element of the correspondence.

## Main definitions

* `Supplements.PresentableMorita`: the Morita categories, with their parts with duals `D` and `E`
  and the functor `π` that forgets the base objects.
* `Supplements.PresheafObjects`: presheaves on the rigid braided categories, as objects.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat HigherFusion
  CobordismLurie.DualizablePart
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- Algebras with two compatible multiplications among presentable infinity-categories, with and
without points, and their Morita categories. -/
abbrev PresentableMorita (S : PrLModel) (T : CatInfty.{1} ⟶ CatInfty.{1}) :=
  PointedMorita S.proj (S.pointsProj T) 2

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}}

namespace PresentableMorita

variable (P : PresentableMorita S T)

/-- The source's `E`, a symmetric monoidal (∞,3)-category with duals.  Its objects are
(∞,3)-categories with adjoints, one object and one 1-morphism, the object being the base; its
1-morphisms are correspondences with an element over the base objects. -/
abbrev E : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3 := dualPartGamma P.source

/-- The source's `D`, a symmetric monoidal (∞,3)-category with duals.  Its objects are
(∞,3)-categories with adjoints, one object and one 1-morphism; its 1-morphisms are
correspondences. -/
abbrev D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3 := dualPartGamma P.target

/-- The functor that forgets the base objects. -/
abbrev π : P.E ⟶ P.D := dualPartMap P.functor

/-- The completion of the algebras with points. -/
abbrev completion : P.pointedFold ⟶ P.source.obj (1 : ℕ) := P.sourceCompletion.app (1 : ℕ)

end PresentableMorita

/-- The point at the identity of `(1, 1)` of a chain with one member over a vertex. -/
def memberPoint {V W X : SSet.{u}} (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V) (x : X _⦋0⦌)
    (z : (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) : W _⦋0⦌ :=
  (SSet.evalAt W (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
    ((z.1.app (op ⦋0⦌) ((SSet.stdSimplex.obj₀Equiv.symm 0,
      nerveEquiv.symm (op (Over.mk (𝟙 _)))), SSet.stdSimplex.obj₀Equiv.symm 0)).1.1)

/-- A rigid braided category as a vertex of the nerve. -/
abbrev RigidBraided.vertex (C : RigidBraided) : (nerve RigidBraided) _⦋0⦌ :=
  nerveEquiv.symm C

/-- Presheaves on the rigid braided categories, as algebras with points: each category is naturally
a full subcategory of its algebra, and the algebra is the free cocompletion of the category. -/
structure PresheafObjects (P : PresentableMorita S T) where
  /-- The algebras. -/
  r : nerve RigidBraided ⟶ P.pointedFold.core
  /-- The categories, as strict diagrams, up to equivalence. -/
  M : (nerve RigidBraided).Elements ⥤ NUpleSimplicialSpace.{1} 3
  /-- They are the rigid braided categories. -/
  a : M ⟶ firstObject RigidBraided ⋙ liftedDiagram
  /-- Their objects are points of the algebras. -/
  b : M ⟶ chainLifts (r ▷ _ ≫ P.values) (S.pointsProj T)
  isWeakEquivalence_a x K : IsWeakEquivalence ((a.app x).app K)
  isComponentEquivalence_b x K : IsComponentEquivalence ((b.app x).app K)
  isFull_b x (K : Fin 3 → SimplexCategory)
    (z : (((chainLifts (r ▷ _ ≫ P.values) (S.pointsProj T)).obj x).obj (op K)) _⦋0⦌)
    (hz : ∀ f : ![⦋1⦌, ⦋1⦌, ⦋0⦌] ⟶ K,
      SSet.π₀.mk ((((chainLifts (r ▷ _ ≫ P.values) (S.pointsProj T)).obj x).map f.op).app _ z) ∈
        Set.range (SSet.mapπ₀ ((b.app x).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))) :
    SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((b.app x).app (op K)))
  isFreeCocompletion (C : RigidBraided) (v : S.V _⦋0⦌)
    (hv : v = (r ▷ _ ≫ P.values).app _ (C.vertex, NDelta.pt ![⦋1⦌, ⦋1⦌])) :
    IsFreeCocompletion.{0} (SSet.opFunctor.map (fullSubcomplex
      (fibre (S.pointsProj T) v : SSet.{1})
      {p | ∃ z : ((M.obj ⟨op ⦋0⦌, C.vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌,
        memberPoint _ _ C.vertex (((b.app _).app _).app _ z) = p.1}).ι)

end Supplements

end
