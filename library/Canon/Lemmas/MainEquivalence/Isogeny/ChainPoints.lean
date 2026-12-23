import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps

/-!
# Chains of modifications along a map of groups

A homomorphism of groups takes a point with a chain of modifications to one for the second group:
the bundles at the nodes are the induced ones.

## Main definitions

* `MainEquivalence.InducedBundles`: bundles induced from those of a point with a chain.
* `MainEquivalence.InducedBundles.map`: the map of induced points over a map of points.
* `MainEquivalence.chainFunctor`: the functor of points with chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (φ) in
/-- Bundles induced from those of a point with a chain, with their restrictions. -/
structure InducedBundles (A : ChainPoint.{u, w} X (hopfGroup k H₁)) where
  /-- The induced bundle at a node. -/
  torsor (n : ChainNode A.operation) : SchemeTorsor (hopfGroup k H₂)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)))
  /-- The restriction of induced bundles. -/
  restrict {n n' : ChainNode A.operation} (h : n ≤ n') : SchemeTorsor.MapOver
    (functionsTestHom X (ChainNode.discHom A.disjoint h)) (torsor n') (torsor n)
  restrict_refl (n : ChainNode A.operation) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : ChainNode A.operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom
  /-- The map to the induced bundle. -/
  along (n : ChainNode A.operation) : TorsorMapAlong φ (A.torsor n) (torsor n)
  restrict_along {n n' : ChainNode A.operation} (h : n ≤ n') :
    (A.restrict h).hom ≫ (along n).hom = (along n').hom ≫ (restrict h).hom

namespace InducedBundles

variable {A B C : ChainPoint.{u, w} X (hopfGroup k H₁)}

variable (φ A) in
/-- Induced bundles exist. -/
theorem nonempty [Algebra.FiniteType k H₂] : Nonempty (InducedBundles φ A) := by
  choose T t using fun n => exists_torsorMapAlong φ (A.torsor n)
  let v (n) := (t n).some
  refine ⟨⟨T, fun h => mapAlong (v _) (v _) (A.restrict h), fun n => ?_, fun h h' => ?_, v,
    fun h => (hom_mapAlong (v _) (v _) (A.restrict h)).symm⟩⟩
  · exact hom_mapAlong_of_eq_id (v n) (A.restrict (le_refl n)) (A.restrict_refl n)
  · exact hom_mapAlong_comp (v _) (v _) (v _) (A.restrict_trans h h')

variable (T : InducedBundles φ A) (S : InducedBundles φ B) (U : InducedBundles φ C)

/-- The point with the induced bundles. -/
@[reducible] def chain : ChainPoint.{u, w} X (hopfGroup k H₂) :=
  ⟨A.operation, A.algebra, A.points, A.disjoint, T.torsor, T.restrict, T.restrict_refl,
    T.restrict_trans⟩

/-- The maps of induced bundles at the nodes. -/
def mapTorsor (f : ChainPoint.Hom A B) (n : ChainNode B.operation) :
    SchemeTorsor.MapOver
      (functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n))
      (S.torsor n) (T.torsor (n.lift f.operation)) :=
  mapAlong (S.along n) (T.along (n.lift f.operation)) (f.torsor n)

@[reassoc]
theorem along_mapTorsor (f : ChainPoint.Hom A B) (n : ChainNode B.operation) :
    (S.along n).hom ≫ (mapTorsor T S f n).hom =
      (f.torsor n).hom ≫ (T.along (n.lift f.operation)).hom :=
  hom_mapAlong _ _ _

theorem mapTorsor_natural (f : ChainPoint.Hom A B) {n n' : ChainNode B.operation} (h : n ≤ n') :
    (S.restrict h).hom ≫ (mapTorsor T S f n).hom =
      (mapTorsor T S f n').hom ≫ (T.restrict (ChainNode.lift_monotone f.operation h)).hom :=
  comp_eq_comp_along (S.along n') (T.along (n.lift f.operation)) (S.along n)
    (T.along (n'.lift f.operation)) (S.restrict_along h).symm (along_mapTorsor T S f n)
    (along_mapTorsor T S f n') (T.restrict_along _).symm (f.naturality h)

/-- The map of induced points over a map of points. -/
def map (f : ChainPoint.Hom A B) : ChainPoint.Hom T.chain S.chain where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor := mapTorsor T S f
  naturality := mapTorsor_natural T S f

/-- The identity goes to the identity. -/
theorem map_id : map T T (ChainPoint.Hom.id A) = ChainPoint.Hom.id T.chain :=
  ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self (A := T.chain) _ _).trans
    (hom_ext_along (T.along n) (m := mapTorsor T T (ChainPoint.Hom.id A) n)
      (n := T.restrict (ChainNode.lift_id n).le)
      ((along_mapTorsor T T _ n).trans (T.restrict_along _)))

/-- Composites go to composites. -/
theorem map_comp (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C) :
    map T U (f.comp g) = (map T S f).comp (map S U g) :=
  ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self (A := T.chain) _ _).trans
    (hom_ext_along (U.along n) (m := mapTorsor T U (f.comp g) n)
      (n := ((map T S f).comp (map S U g)).torsor n) ((along_mapTorsor T U _ n).trans
        (((CommSq.mk (along_mapTorsor S U g n).symm).horiz_comp
          ⟨(along_mapTorsor T S f _).symm⟩).horiz_comp ⟨T.restrict_along _⟩).w))

end InducedBundles

variable (φ) [Algebra.FiniteType k H₂]

/-- The chosen induced bundles of a point with a chain. -/
def induced (A : ChainPoint.{u, w} X (hopfGroup k H₁)) : InducedBundles φ A :=
  (InducedBundles.nonempty φ A).some

variable (X) in
/-- **Chains of modifications along a map of groups.** -/
def chainFunctor :
    ChainPoint.{u, w} X (hopfGroup k H₁) ⥤ ChainPoint.{u, w} X (hopfGroup k H₂) where
  obj A := (induced φ A).chain
  map f := InducedBundles.map (induced φ _) (induced φ _) f
  map_id A := InducedBundles.map_id (induced φ A)
  map_comp f g := InducedBundles.map_comp (induced φ _) (induced φ _) (induced φ _) f g

end MainEquivalence
