import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian

/-!
# The unit roots as a section over the tuples, for the trivial group

For the trivial group every tuple carries the chain whose bundles are the discs and whose roots
are the unit lines, compatibly with restriction.  So the local Hecke spaces over the operations
have a section over the tuples, and pulling back along it undoes the pullback of crystals on
tuples over base colours.

## Main results

* `SatakeTheory.TrivialGroup.unitRootChains`: the chain with unit roots, as a functor of the tuple;
* `SatakeTheory.TrivialGroup.unitSection`: the section of `automorphicPoints.toTuples`;
* `SatakeTheory.TrivialGroup.automorphicPullback_unitRestriction`: restriction along the section is
  a retraction on the crystals of base colours.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.TrivialGroup

open FactorisationOperation TrivialGroupChain

attribute [local instance] subsingleton_sectionsOn

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {a b : (operationTupleFunctor X).Elements} (f : a ⟶ b)

/-- The trivial group has no point derivations. -/
local instance : Subsingleton (HopfAlgebra.PointDerivation k k) :=
  subsingleton_pointDerivation

/-- The chain with trivial bundles of a tuple. -/
abbrev tupleChain (a : (operationTupleFunctor X).Elements) :
    ChainPoint.{u, u + 1} X (hopfGroup k k) :=
  chain a.1.1 a.2.down.1 a.2.down.2

/-- The morphism of chains of a restriction of tuples. -/
def tupleChainMap : ChainPoint.Hom (tupleChain a) (tupleChain b) where
  operation := f.1.1
  map := f.1.2
  points_eq i := (congrFun (congrArg (fun z => z.down.1) f.2) i).symm
  torsor _ := mapOver _
  naturality {n n'} h := by
    refine (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).trans
      (Eq.trans ?_ (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).symm)
    exact ChainPoint.functionsTestHom_congr
      ((Category.comp_id f.1.2).trans (Category.id_comp f.1.2).symm)

/-- A morphism of trivial chains is its map of discs at every node. -/
theorem torsor_hom_eq (g : ChainPoint.Hom (tupleChain a) (tupleChain b))
    (n : ChainNode (tupleChain b).operation) :
    (g.torsor n).hom = functionsTestHom X
      (ChainPoint.liftDiscHom g.operation g.map g.points_eq n) :=
  ((Category.comp_id _).symm.trans (g.torsor n).isPullback.w).trans (Category.id_comp _)

/-- Morphisms of trivial chains agree when their operations and maps of algebras do. -/
theorem tupleChain_hom_ext {g g' : ChainPoint.Hom (tupleChain a) (tupleChain b)}
    (ho : g.operation = g'.operation) (hm : g.map = g'.map) : g = g' := by
  refine ChainPoint.Hom.ext' ho hm fun n => ?_
  refine (congrArg (· ≫ _) (torsor_hom_eq g n)).trans (Eq.trans ?_ (torsor_hom_eq g' n).symm)
  exact ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans hm)

/-- The map of unit lines of a map of algebras. -/
def rootHom {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    ModuleCat.of R R →ₛₗ[φ.hom.toRingHom] ModuleCat.of S S :=
  φ.hom.toRingHom.toSemilinearMap

variable {P Q T : ChainPoint.{u, u + 1} X (hopfGroup k k)}

/-- The unit lines span along a map of algebras. -/
theorem span_range_rootHom {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    Submodule.span S (Set.range (rootHom φ)) = ⊤ :=
  top_unique fun y _ => (mul_one y) ▸ Submodule.smul_mem _ (y : S)
    (Submodule.subset_span ⟨(1 : R), map_one φ.hom⟩)

/-- The maps of unit lines square to the maps of relative determinants. -/
theorem isRootSquare_rootHom (g : ChainPoint.Hom P Q) {D : RootSet P.operation}
    {D' : RootSet Q.operation} (h : RootSet.IsComap g.operation D D') :
    ∀ x y, ChainPoint.IsRunPushed g h (square P D (x ⊗ₜ y))
      (square Q D' (rootHom g.map x ⊗ₜ rootHom g.map y)) := fun x y =>
  (isRunPushed_iff g h).2 ((runEquiv_square Q D' _ _).trans
    ((map_mul g.map.hom x y).symm.trans (congrArg g.map.hom (runEquiv_square P D x y).symm)))

/-- The morphism of unit roots of a morphism of chains. -/
def rootedMap (g : ChainPoint.Hom P Q) : RootedChainPoint.Hom (rootedOf P) (rootedOf Q) where
  chain := g
  root {_ _} _ := rootHom g.map
  span_root {_ _} _ := span_range_rootHom g.map
  root_square {_ _} h := isRootSquare_rootHom g h
  root_mul {_ _ _ _ _ _} _ _ _ _ _ x y := map_mul g.map.hom x y

/-- The unit roots of the identity. -/
theorem rootedMap_id (P : ChainPoint.{u, u + 1} X (hopfGroup k k)) :
    rootedMap (ChainPoint.Hom.id P) = RootedChainPoint.Hom.id (rootedOf P) :=
  RootedChainPoint.Hom.ext' rfl fun {D D'} _ h' x => by
    obtain rfl := RootSet.isComap_id_iff.1 h'
    rfl

/-- The unit roots of a composite. -/
theorem rootedMap_comp (g : ChainPoint.Hom P Q) (g' : ChainPoint.Hom Q T) :
    rootedMap (ChainPoint.Hom.comp g g') =
      RootedChainPoint.Hom.comp (rootedMap g) (rootedMap g') :=
  RootedChainPoint.Hom.ext' rfl fun _ _ _ => rfl

/-- The chain with unit roots of a tuple. -/
abbrev unitRoots (a : (operationTupleFunctor X).Elements) : RootedChainPoint.{u, u + 1} k k X :=
  rootedOf (tupleChain a)

/-- A restriction to itself gives the identity of the trivial chain. -/
theorem tupleChainMap_id (a : (operationTupleFunctor X).Elements) :
    tupleChainMap (𝟙 a) = ChainPoint.Hom.id (tupleChain a) :=
  tupleChain_hom_ext rfl rfl

/-- Restrictions compose to the composite of trivial chains. -/
theorem tupleChainMap_comp {c : (operationTupleFunctor X).Elements} (g : b ⟶ c) :
    tupleChainMap (f ≫ g) = ChainPoint.Hom.comp (tupleChainMap f) (tupleChainMap g) :=
  tupleChain_hom_ext rfl rfl

variable (X) in
/-- **The chain with unit roots**, as a functor of the tuple. -/
def unitRootChains : (operationTupleFunctor X).Elements ⥤ RootedChainPoint.{u, u + 1} k k X where
  obj := unitRoots
  map f := rootedMap (tupleChainMap f)
  map_id a := (congrArg rootedMap (tupleChainMap_id a)).trans (rootedMap_id _)
  map_comp f g := (congrArg rootedMap (tupleChainMap_comp f g)).trans (rootedMap_comp _ _)

variable (X) in
/-- The chain with unit roots keeps the operation and the algebra. -/
theorem unitRootChains_toBase :
    unitRootChains X ⋙ RootedChainPoint.toBase k k X =
      CategoryOfElements.π (operationTupleFunctor X) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable (X) in
/-- **The unit section** of the local Hecke spaces over the tuples. -/
def unitSection : (operationTuples X).left ⟶ (automorphicPoints k k X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (unitRootChains X))
    (by
      refine pullback.condition.trans ?_
      refine (congrArg (pullback.snd _ _ ≫ ·)
        (congrArg nerveMap (unitRootChains_toBase X)).symm).trans ?_
      rfl)

variable (X) in
/-- The unit section lies over the operations and the algebras. -/
theorem unitSection_hom :
    unitSection X ≫ (automorphicPoints k k X).hom = (operationTuples X).hom :=
  by exact pullback.lift_fst _ _ _

/-- Forgetting the unit roots gives back the tuple. -/
theorem unitRootChains_toTuples :
    unitRootChains X ⋙ RootedChainPoint.toChain k k X ⋙ ChainPoint.toTuples X (hopfGroup k k) =
      𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable (X) in
/-- The tuple of the unit section is the tuple. -/
theorem unitSection_toTuples : unitSection X ≫ automorphicPoints.toTuples k k X = 𝟙 _ := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
  · unfold unitSection automorphicPoints.toTuples
    erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  · unfold unitSection automorphicPoints.toTuples
    erw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd_assoc]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun F => pullback.snd _ _ ≫ nerveMap F) unitRootChains_toTuples).trans
        (Category.comp_id _))

variable (X) [CharZero k]

omit [IsProper X.hom] [CharZero k] in
/-- The maps of dg points of a section and of its retraction compose to the identity. -/
theorem dgPointsOverMap_comp_eq_id {W W' : SSet.{u + 1}} {a : W ⟶ animatedAlgebras k}
    {a' : W' ⟶ animatedAlgebras k} (g : W ⟶ W') (g' : W' ⟶ W) (h : g ≫ a' = a)
    (h' : g' ≫ a = a') (e : g ≫ g' = 𝟙 W) :
    dgPointsOverMap g h ≫ dgPointsOverMap g' h' = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [dgPointsOverMap, Category.assoc, Category.id_comp]
  · erw [pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, e, Category.comp_id]
  · erw [pullback.lift_snd, pullback.lift_snd]

/-- Restriction of sheaves on the local Hecke spaces along the unit section. -/
def unitRestriction : localHeckeSheaves k k X ⟶
    sheafFamily (operationTuples.toOperation X) (operationTuples.toAlgebras X) :=
  sheafFamily.pullback (unitSection X)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (unitSection_hom X)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (unitSection_hom X)))

/-- Restriction along the unit section lies over the operators. -/
theorem unitRestriction_proj :
    unitRestriction X ≫ sheafFamily.proj (operationTuples.toOperation X)
        (operationTuples.toAlgebras X) =
      sheafFamily.proj (automorphicPoints.toOperation k k X)
        (automorphicPoints.toAlgebras k k X) :=
  sheafFamily.pullback_proj _ _ _

/-- **Restriction along the unit section undoes the pullback of crystals on tuples**: on base
colours it is the inclusion. -/
theorem automorphicPullback_unitRestriction :
    automorphicPullback k X ≫ unitRestriction X = (tupleSheaves X).ι := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.1.2.1) ?_).trans (Category.id_comp _))
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)))
    refine Eq.trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans (Category.comp_id _))
      (Category.id_comp _).symm
    exact dgPointsOverMap_comp_eq_id (unitSection X) (automorphicPoints.toTuples k k X) _ _
      (unitSection_toTuples X)

end SatakeTheory.TrivialGroup

end
