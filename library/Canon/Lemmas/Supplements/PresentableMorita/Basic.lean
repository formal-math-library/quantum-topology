import Canon.Lemmas.InfinityCat.Straightening.LeftPart
import Canon.Lemmas.Supplements.MoritaObjects.Basic

/-!
# Morita categories of algebras with points

Let `q` be a symmetric monoidal infinity-category with good relative tensor products, and let `w`
give each of its objects an infinity-category of points.  The composite algebras of `q` form an
(∞,n+1)-category, and so do those with points: an algebra or a bimodule has a point, and a map of
bimodules comes with an arrow between the points.

## Main definitions

* `Supplements.IsPointing q w`: the conditions on `q` and `w`.
* `Supplements.PointedMorita q w n`: both Morita categories and the functor that forgets the
  points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat InfinityFoundations

noncomputable section

namespace Supplements

variable {V W : SSet.{u}}

/-- The symmetric monoidal infinity-category `q` has good relative tensor products, and `w` gives
points: over a family of objects these are families of points of its members. -/
structure IsPointing (q : V ⟶ NFin.{u}) (w : W ⟶ V) : Prop where
  isSymmetricMonoidal : InfinityCat.IsSymmetricMonoidal q
  hasGoodRelativeTensorProducts : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r
  isCoCartesianFibration : IsCoCartesianFibration w
  isSymmetricMonoidal_comp : InfinityCat.IsSymmetricMonoidal (w ≫ q)
  isPointedObjects : IsPointedObjects q ((Straightening.leftPart w).ι ≫ w ≫ q)
    ((Straightening.leftPart w).ι ≫ w)

/-- The chains of maps to `W` each of whose members consists of `w`-coCartesian edges. -/
def coCartesianMembers (w : W ⟶ V) (n : ℕ) (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    (((gammaAmbient W n).obj m).obj (op K)).Subcomplex :=
  ⨅ i : (SSet.stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌,
    (SSet.Subcomplex.range ((ihom (NDelta.over.{u} ((initFunctor n).obj K))).map
      ((ihom (gammaUnder.{u}.obj (op m))).map (Straightening.leftPart w).ι ▷
        NDelta.{u} n))).preimage (SSet.evalAt _ i)

/-- The composite algebras of `q`, those with points in `W`, and the Morita categories of both.
In the last direction, that of the maps of bimodules, the points are joined by arrows of `W`.  All
this is determined up to equivalence: both kinds of algebras by their embeddings, and the Morita
categories as completions. -/
structure PointedMorita (q : V ⟶ NFin.{u}) (w : W ⟶ V) (n : ℕ) where
  /-- The composite algebras. -/
  plain : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)
  /-- They are maps into the powers of `V`. -/
  plainι : plain ⟶ gammaAmbient V n
  /-- The composite algebras with points. -/
  pointed : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)
  /-- They are maps into the powers of `W`. -/
  pointedι : pointed ⟶ gammaAmbient W n
  /-- The map that forgets the points. -/
  forget : pointed ⟶ plain
  /-- The Morita category of the algebras with points. -/
  source : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)
  /-- The Morita category of the algebras. -/
  target : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)
  /-- The functor that forgets the points. -/
  functor : source ⟶ target
  /-- The completion of the algebras with points. -/
  sourceCompletion : pointed ⋙ underlyingSegal (n + 1) ⟶ source
  /-- The completion of the algebras. -/
  targetCompletion : plain ⋙ underlyingSegal (n + 1) ⟶ target
  isEmbedding_plainι : IsAlgGammaEmbedding q plainι
  forget_ι : forget ≫ plainι = pointedι ≫ gammaAmbientMap w n
  isEmbedding_pointedι (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    Mono ((pointedι.app m).app (op K)) ∧ SSet.Subcomplex.range ((pointedι.app m).app (op K)) =
      (SSet.Subcomplex.range ((plainι.app m).app (op K))).preimage
        (((gammaAmbientMap w n).app m).app (op K)) ⊓ coCartesianMembers w n m K
  comp_functor : sourceCompletion ≫ functor = Functor.whiskerRight forget _ ≫ targetCompletion
  isCompletion_source k : IsCompletion (sourceCompletion.app k)
  isCompletion_target k : IsCompletion (targetCompletion.app k)

namespace PointedMorita

variable {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)

/-- The fold Segal space of composite algebras with points. -/
abbrev pointedFold : NUpleSimplicialSpace.{u} (n + 1) :=
  (underlyingSegal (n + 1)).obj (P.pointed.obj (1 : ℕ))

/-- The fold Segal space of composite algebras. -/
abbrev plainFold : NUpleSimplicialSpace.{u} (n + 1) :=
  (underlyingSegal (n + 1)).obj (P.plain.obj (1 : ℕ))

/-- The map that forgets the points. -/
abbrev forgetFold : P.pointedFold ⟶ P.plainFold :=
  (underlyingSegal (n + 1)).map (P.forget.app (1 : ℕ))

/-- The family of the diagrams in `V` that algebras are. -/
def values : P.pointedFold.core ⊗ NDelta.{u} n ⟶ V :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (((underlyingSegalCounit (n + 1)).app _).app _ ≫
    (P.pointedι.app (1 : ℕ)).app _ ≫ algValue w n _)

end PointedMorita

end Supplements

end
