import Canon.HigherCat.Core
import Canon.HigherCat.Duals
import Canon.HigherCat.MoritaGamma
import Canon.HigherCat.PointedMorita
import Canon.HigherCat.Truncation
import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Canon.Lemmas.InfinityCat.SpacesTimes.MemberProduct

/-!
# The Morita categories of spaces, with and without pointings

Pointed spaces under product are the pointed objects of spaces under product.  The composite
algebras with three compatible multiplications in pointed spaces map to those in spaces, and so do
the completions, the Morita categories.

## Main definitions

* `InfinityCat.PointedTimes`: pointed spaces under product.
* `Supplements.algValue`: the diagram of spaces that an algebra gives.
* `Supplements.MoritaPair`: Morita categories of spaces with the functor that forgets points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat InfinityFoundations

noncomputable section

namespace InfinityCat

/-- Pointed spaces under product: the families of spaces with a point of their product. -/
abbrev PointedTimes : SSet.{u + 1} := classifiedFibration SpacesTimes.memberProduct.{u}

/-- The functor that forgets the points. -/
abbrev PointedTimes.forget : PointedTimes.{u} ⟶ SpacesTimes.{u} := classifiedFibration.proj _

/-- The projection to pointed finite sets. -/
abbrev PointedTimes.proj : PointedTimes.{u} ⟶ NFin.{u + 1} := forget ≫ SpacesTimes.proj

/-- Every object `J` of `Δⁿ` has a constant map to `I`, to its first vertex. -/
def NDelta.toOver {n : ℕ} (I : Fin n → SimplexCategory) : NDelta.{u} n ⟶ NDelta.over.{u} I :=
  nerveMap (Functor.op
    { obj := fun J => Over.mk (Y := J) (fun i => (J.shape i).const (I i) 0 : J ⟶ DeltaN.of.{u} I)
      map := fun {J J'} f => Over.homMk f rfl })

end InfinityCat

namespace Supplements

/-- A map `ι` embeds `Y` as the composite algebras among all maps into the powers of `q`. -/
def IsAlgGammaEmbedding {V : SSet.{u}} (q : V ⟶ NFin.{u}) {n : ℕ}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (ι : Y ⟶ gammaAmbient V n) : Prop :=
  ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory),
    Mono ((ι.app m).app (op K)) ∧
      SSet.Subcomplex.range ((ι.app m).app (op K)) =
        (algLevel (deltaPower.proj q n m) ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map (deltaPower q n m).ι).app (op K))

/-- A map of simplicial sets acts on the maps into their powers by composition. -/
def gammaAmbientMap {V W : SSet.{u}} (f : V ⟶ W) (n : ℕ) : gammaAmbient V n ⟶ gammaAmbient W n :=
  Functor.whiskerLeft gammaUnder.{u}.rightOp (Functor.whiskerRight
    (MonoidalClosed.internalHom.flip.map f) (tensorRight (NDelta.{u} n) ⋙ algAmbient n))

/-- The diagram with values in `B` that a map into the powers of `V` gives: its restriction to the
constant maps, at the first vertex of its chain and at `⟨1⟩`, followed by `P`. -/
def algValue {V B : SSet.{u}} (P : V ⟶ B) (n : ℕ) (K : Fin (n + 1) → SimplexCategory) :
    ((gammaAmbient V n).obj (1 : ℕ)).obj (op K) ⟶ (ihom (NDelta.{u} n)).obj B :=
  SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫
    (MonoidalClosed.pre (NDelta.toOver _)).app _ ≫ (ihom _).map (fst _ _ ≫
      SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ P)

/-- Morita categories of algebras with `n` compatible multiplications in pointed spaces and in
spaces, with the functor that forgets the points. -/
structure MoritaPair (n : ℕ) where
  /-- The composite algebras in pointed spaces. -/
  pointed : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)
  /-- The composite algebras in spaces. -/
  plain : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)
  /-- The composite algebras in pointed spaces are maps to the powers of these. -/
  pointedι : pointed ⟶ gammaAmbient PointedTimes.{0} n
  /-- The composite algebras in spaces are maps to the powers of these. -/
  plainι : plain ⟶ gammaAmbient SpacesTimes.{0} n
  /-- The map of composite algebras that forgets the points. -/
  forget : pointed ⟶ plain
  /-- The Morita category of pointed spaces. -/
  source : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)
  /-- The Morita category of spaces. -/
  target : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)
  /-- The functor that forgets the points. -/
  functor : source ⟶ target
  /-- The Morita category of pointed spaces is a completion. -/
  sourceCompletion : pointed ⋙ underlyingSegal (n + 1) ⟶ source
  /-- The Morita category of spaces is a completion. -/
  targetCompletion : plain ⋙ underlyingSegal (n + 1) ⟶ target
  isEmbedding_pointedι : IsAlgGammaEmbedding PointedTimes.proj pointedι
  isEmbedding_plainι : IsAlgGammaEmbedding SpacesTimes.proj plainι
  forget_ι : forget ≫ plainι = pointedι ≫ gammaAmbientMap PointedTimes.forget n
  comp_functor : sourceCompletion ≫ functor = Functor.whiskerRight forget _ ≫ targetCompletion
  isCompletion_source k : IsCompletion (sourceCompletion.app k)
  isCompletion_target k : IsCompletion (targetCompletion.app k)

namespace MoritaPair

variable {n : ℕ} (P : MoritaPair n)

/-- The (∞,n)-category of algebras in pointed spaces: the maps of bimodules are discarded. -/
abbrev E : SegalGamma ⥤ NUpleSimplicialSpace.{1} n :=
  P.source ⋙ NUpleSimplicialSpace.truncation n 1

/-- The (∞,n)-category of algebras in spaces: the maps of bimodules are discarded. -/
abbrev D : SegalGamma ⥤ NUpleSimplicialSpace.{1} n :=
  P.target ⋙ NUpleSimplicialSpace.truncation n 1

/-- The functor that forgets the points. -/
abbrev π : P.E ⟶ P.D := Functor.whiskerRight P.functor _

/-- The cells of algebras, bimodules and so on in pointed spaces. -/
abbrev pointedCells : NUpleSimplicialSpace.{1} n :=
  (NUpleSimplicialSpace.truncation n 1).obj (P.pointed.obj (1 : ℕ))

/-- The cells of algebras, bimodules and so on in spaces. -/
abbrev plainCells : NUpleSimplicialSpace.{1} n :=
  (NUpleSimplicialSpace.truncation n 1).obj (P.plain.obj (1 : ℕ))

/-- The map of cells that forgets the points. -/
abbrev forgetCells : P.pointedCells ⟶ P.plainCells :=
  (NUpleSimplicialSpace.truncation n 1).map (P.forget.app _)

/-- The fold Segal space that underlies the composite algebras in pointed spaces. -/
abbrev pointedFold : NUpleSimplicialSpace.{1} n :=
  (NUpleSimplicialSpace.truncation n 1).obj ((underlyingSegal (n + 1)).obj (P.pointed.obj (1 : ℕ)))

/-- The fold Segal space that underlies the composite algebras in spaces. -/
abbrev plainFold : NUpleSimplicialSpace.{1} n :=
  (NUpleSimplicialSpace.truncation n 1).obj ((underlyingSegal (n + 1)).obj (P.plain.obj (1 : ℕ)))

/-- The map that forgets the points. -/
abbrev forgetFold : P.pointedFold ⟶ P.plainFold :=
  (NUpleSimplicialSpace.truncation n 1).map ((underlyingSegal (n + 1)).map (P.forget.app (1 : ℕ)))

/-- The underlying fold Segal space maps to all composite algebras. -/
abbrev foldCounit : P.pointedFold ⟶ P.pointedCells :=
  (NUpleSimplicialSpace.truncation n 1).map ((underlyingSegalCounit (n + 1)).app _)

/-- The completion of the algebras in pointed spaces. -/
abbrev completion : P.pointedFold ⟶ P.E.obj (1 : ℕ) :=
  (NUpleSimplicialSpace.truncation n 1).map (P.sourceCompletion.app (1 : ℕ))

/-- The family of the diagrams of spaces that algebras in pointed spaces are. -/
def values : P.pointedCells.core ⊗ NDelta.{1} n ⟶ SimplicialNerve Kan.{0} :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry ((P.pointedι.app (1 : ℕ)).app _ ≫
    algValue (PointedTimes.forget ≫ SpacesTimes.memberProduct) n _)

end MoritaPair

end Supplements

end
