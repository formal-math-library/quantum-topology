import Canon.LanglandsStatement.GlobalChain
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps

/-!
# Chains of modifications on the curve along a map of groups

A homomorphism of groups takes a point with a chain of modifications on the curve to one for the
second group: the bundles at the nodes are the induced ones.

## Main definitions

* `MainEquivalence.InducedGlobalBundles`: bundles induced from those of a chain on the curve.
* `MainEquivalence.InducedGlobalBundles.map`: the map of induced chains over a map of chains.
* `MainEquivalence.globalChainFunctor`: the functor of points with chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (φ) in
/-- Bundles induced from those of a chain on the curve, with their restrictions. -/
structure InducedGlobalBundles (A : GlobalChain.{u, w} X (hopfGroup k H₁)) where
  /-- The induced bundle at a node. -/
  torsor (n : GlobalNode A.operation) : SchemeTorsor (hopfGroup k H₂) (n.domain A.points)
  /-- The restriction of induced bundles. -/
  restrict {n n' : GlobalNode A.operation} (h : n ≤ n') :
    SchemeTorsor.MapOver (GlobalNode.restrictDomain A.points h) (torsor n') (torsor n)
  restrict_refl (n : GlobalNode A.operation) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : GlobalNode A.operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom
  /-- The map to the induced bundle. -/
  along (n : GlobalNode A.operation) : TorsorMapAlong φ (A.torsor n) (torsor n)
  restrict_along {n n' : GlobalNode A.operation} (h : n ≤ n') :
    (A.restrict h).hom ≫ (along n).hom = (along n').hom ≫ (restrict h).hom

namespace InducedGlobalBundles

variable {A B C : GlobalChain.{u, w} X (hopfGroup k H₁)}

variable (φ A) in
/-- Induced bundles exist. -/
theorem nonempty [Algebra.FiniteType k H₂] : Nonempty (InducedGlobalBundles φ A) := by
  choose T t using fun n => exists_torsorMapAlong φ (A.torsor n)
  let v (n) := (t n).some
  refine ⟨⟨T, fun h => mapAlong (v _) (v _) (A.restrict h), fun n => ?_, fun h h' => ?_, v,
    fun h => (hom_mapAlong (v _) (v _) (A.restrict h)).symm⟩⟩
  · exact hom_mapAlong_of_eq_id (v n) (A.restrict (le_refl n)) (A.restrict_refl n)
  · exact hom_mapAlong_comp (v _) (v _) (v _) (A.restrict_trans h h')

variable (T : InducedGlobalBundles φ A) (S : InducedGlobalBundles φ B)
  (U : InducedGlobalBundles φ C)

/-- The chain of the induced bundles. -/
@[reducible] def chain : GlobalChain.{u, w} X (hopfGroup k H₂) :=
  ⟨A.operation, A.algebra, A.points, T.torsor, T.restrict, T.restrict_refl, T.restrict_trans⟩

/-- The maps of induced bundles at the nodes. -/
def mapTorsor (f : GlobalChain.Hom A B) (n : GlobalNode B.operation) :
    SchemeTorsor.MapOver (GlobalChain.liftDomain f.operation f.map f.points_eq n)
      (S.torsor n) (T.torsor (n.lift f.operation)) :=
  mapAlong (S.along n) (T.along (n.lift f.operation)) (f.torsor n)

@[reassoc]
theorem along_mapTorsor (f : GlobalChain.Hom A B) (n : GlobalNode B.operation) :
    (S.along n).hom ≫ (mapTorsor T S f n).hom =
      (f.torsor n).hom ≫ (T.along (n.lift f.operation)).hom :=
  hom_mapAlong _ _ _

theorem mapTorsor_natural (f : GlobalChain.Hom A B) {n n' : GlobalNode B.operation} (h : n ≤ n') :
    (S.restrict h).hom ≫ (mapTorsor T S f n).hom =
      (mapTorsor T S f n').hom ≫ (T.restrict (GlobalNode.lift_monotone f.operation h)).hom :=
  comp_eq_comp_along (S.along n') (T.along (n.lift f.operation)) (S.along n)
    (T.along (n'.lift f.operation)) (S.restrict_along h).symm (along_mapTorsor T S f n)
    (along_mapTorsor T S f n') (T.restrict_along _).symm (f.naturality h)

/-- The map of induced chains over a map of chains. -/
def map (f : GlobalChain.Hom A B) : GlobalChain.Hom T.chain S.chain where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor := mapTorsor T S f
  naturality := mapTorsor_natural T S f

/-- The identity goes to the identity. -/
theorem map_id : map T T (GlobalChain.Hom.id A) = GlobalChain.Hom.id T.chain :=
  GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
    (hom_ext_along (T.along n) (m := mapTorsor T T (GlobalChain.Hom.id A) n)
      (n := T.restrict (GlobalNode.lift_id n).le)
      ((along_mapTorsor T T _ n).trans (T.restrict_along _)))

/-- Composites go to composites. -/
theorem map_comp (f : GlobalChain.Hom A B) (g : GlobalChain.Hom B C) :
    map T U (f.comp g) = (map T S f).comp (map S U g) :=
  GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
    (hom_ext_along (U.along n) (m := mapTorsor T U (f.comp g) n)
      (n := ((map T S f).comp (map S U g)).torsor n) ((along_mapTorsor T U _ n).trans
        (((CommSq.mk (along_mapTorsor S U g n).symm).horiz_comp
          ⟨(along_mapTorsor T S f _).symm⟩).horiz_comp ⟨T.restrict_along _⟩).w))

end InducedGlobalBundles

variable (φ) [Algebra.FiniteType k H₂]

/-- The chosen induced bundles of a chain on the curve. -/
def inducedGlobal (A : GlobalChain.{u, w} X (hopfGroup k H₁)) : InducedGlobalBundles φ A :=
  (InducedGlobalBundles.nonempty φ A).some

variable (X) in
/-- **Chains of modifications on the curve along a map of groups.** -/
def globalChainFunctor :
    GlobalChain.{u, w} X (hopfGroup k H₁) ⥤ GlobalChain.{u, w} X (hopfGroup k H₂) where
  obj A := (inducedGlobal φ A).chain
  map f := InducedGlobalBundles.map (inducedGlobal φ _) (inducedGlobal φ _) f
  map_id A := InducedGlobalBundles.map_id (inducedGlobal φ A)
  map_comp f g := InducedGlobalBundles.map_comp (inducedGlobal φ _) (inducedGlobal φ _)
    (inducedGlobal φ _) f g

end MainEquivalence
