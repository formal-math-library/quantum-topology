import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsTheory.UnitSection.TupleChains

/-!
# The trivial chains with roots over all operations

Every tuple of points over an operation of the factorisation operad carries the chain of trivial
bundles with the roots of square one, compatibly with maps to parts and of algebras.  So forgetting
the bundles and roots has a section.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `SatakeTheory.tupleRoots`: the trivial chain with roots over a tuple;
* `SatakeTheory.trivialChains`: the trivial chains as a functor;
* `SatakeTheory.trivialChains_comp_toTuples`: their tuples.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement InfinityCat HopfAlgebra
  LanglandsTheory LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint.Sanity
  LanglandsTheory.UnitSection

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Over identities the map of chains of trivial bundles is the identity. -/
theorem trivialChainMap_id {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{u + 1})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    (h : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)) :
    trivialChainMap H ρ x hx (𝟙 ρ) (𝟙 R) x hx h = ChainPoint.Hom.id (trivialChain H ρ x hx) := by
  refine ChainPoint.Hom.ext' rfl rfl fun m => ?_
  dsimp only [trivialChain, trivialPoint, trivialChainMap, ChainPoint.Hom.id]
  with_reducible refine trivialMap_comp (ChainPoint.functionsTestHom_comp _ _ _ ?e)
  exact Category.id_comp _

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

/-- The trivial chain with roots over a tuple. -/
@[reducible]
def tupleRoots (ρ : FactorisationOperation.{u + 1}) {R : CommAlgCat.{u} k}
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    (hH : IsReductive k H) : RootedChainPoint.{u, u + 1} k H X :=
  trivialRoots ρ x hx hH

/-- The map of trivial chains with roots over one of trivial chains. -/
def tupleRootsMap {ρ σ : FactorisationOperation.{u + 1}} {R S : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
    {y : Label σ → (testScheme S ⟶ X)} {hy : IsClusterDisjoint X (colour σ) y}
    (c : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H σ y hy)) :
    tupleRoots ρ x hx hH ⟶ tupleRoots σ y hy hH :=
  trivialRootsMap ρ x hx hH σ y hy c

/-- The map of trivial chains with roots over a map of tuples. -/
def operationRootsMap {p q : OperationWithAlgebra k} (f : p ⟶ q) {x : OperationTuple X p}
    {y : OperationTuple X q} (h : OperationTuple.map X f x = y) :
    tupleRoots p.1 x.1 x.2 hH ⟶ tupleRoots q.1 y.1 y.2 hH :=
  tupleRootsMap hH (trivialChainMap H p.1 x.1 x.2 f.1 f.2 y.1 y.2 fun i =>
    (congrFun (congrArg Subtype.val h) i).symm)

/-- The map over an identity. -/
theorem operationRootsMap_id {p : OperationWithAlgebra k} (x : OperationTuple X p)
    (h : OperationTuple.map X (𝟙 p) x = x) :
    operationRootsMap hH (𝟙 p) h = 𝟙 (tupleRoots p.1 x.1 x.2 hH) := by
  refine RootedChainPoint.Hom.ext' (trivialChainMap_id (H := H) p.1 x.1 x.2 _) fun h h' a => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  rfl

/-- The maps compose. -/
theorem operationRootsMap_comp {p q r : OperationWithAlgebra k} (f : p ⟶ q) (g : q ⟶ r)
    {x : OperationTuple X p} {y : OperationTuple X q} {z : OperationTuple X r}
    (hf : OperationTuple.map X f x = y) (hg : OperationTuple.map X g y = z)
    (hfg : OperationTuple.map X (f ≫ g) x = z) :
    operationRootsMap hH (f ≫ g) hfg = operationRootsMap hH f hf ≫ operationRootsMap hH g hg := by
  refine RootedChainPoint.Hom.ext' (trivialChainMap_comp_operations (H := H) (X := X) _ _ _ _ _ _
    f.1 g.1 f.2 g.2 _ _ _) fun h h' a => ?_
  exact (RootedChainPoint.Hom.comp_root (operationRootsMap hH f hf) (operationRootsMap hH g hg) h'
    h'.of_comp (RootSet.isComap_comap _ _) a).symm

variable (X) in
/-- **The trivial chains with the roots of square one**, over the tuples of all operations. -/
def trivialChains : (operationTupleFunctor X).Elements ⥤ RootedChainPoint.{u, u + 1} k H X where
  obj e := tupleRoots e.1.1 e.2.down.1 e.2.down.2 hH
  map f := operationRootsMap hH f.1 (congrArg ULift.down f.2)
  map_id e := operationRootsMap_id hH e.2.down _
  map_comp f g := operationRootsMap_comp hH f.1 g.1 _ _ _

/-- The tuples of the trivial chains. -/
theorem trivialChains_comp_toTuples : trivialChains X hH ⋙ RootedChainPoint.toChain k H X ⋙
    ChainPoint.toTuples X (hopfGroup k H) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

end SatakeTheory

end
