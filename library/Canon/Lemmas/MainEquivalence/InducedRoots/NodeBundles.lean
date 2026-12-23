import Canon.Lemmas.MainEquivalence.InducedRoots.InducedForm
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart

/-!
# Sections of bundles of representations at the nodes of a chain

## Main definitions

* `MainEquivalence.NodeBundle`: the sections of the bundle of a representation at a node.
* `MainEquivalence.bundleRange`: the sections around the points, as ones off the points.
* `MainEquivalence.deepRange`: their multiples by a power of the ideal of the points.
* `MainEquivalence.nodePart`: adjoint sections of an induced chain with values in a part of the Lie
  algebra.

## Main results

* `MainEquivalence.nodeRestrict_nodePart`, `MainEquivalence.nodePush_nodePart`: these maps commute
  with restriction and with morphisms of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)

namespace MainEquivalence

section Node

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {W : FDComod.{u, u} k H}

variable (A W) in
/-- The sections of the bundle of a representation at a node, on its disc. -/
abbrev NodeBundle (n : ChainNode A.operation) : Type u :=
  BundleSections W (n.disc A.points) (A.torsor n)

instance (n : ChainNode A.operation) : Module A.algebra (NodeBundle A W n) :=
  BundleSections.moduleAlgebra (D := n.disc A.points)

instance (n : ChainNode A.operation) (L : Set (Label A.operation)) :
    Module A.algebra (NodeBundle A W (n.around L)) :=
  BundleSections.moduleAlgebra (D := (n.around L).disc A.points)

variable (A W) in
/-- The sections of the bundle of a representation off the points. -/
abbrev OuterBundle (hA : (colour A.operation).isHecke = true) : Type u :=
  NodeBundle A W (topNode hA)

instance (hA : (colour A.operation).isHecke = true) : Module A.algebra (OuterBundle A W hA) :=
  BundleSections.moduleAlgebra (D := (topNode hA).disc A.points)

variable {n N N' : ChainNode A.operation} {m M : ChainNode B.operation}

/-- The restriction of sections to the disc of another node. -/
def bundleRestrict (h : n ≤ N) : NodeBundle A W n →ₗ[A.algebra] NodeBundle A W N where
  toFun := BundleSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h)
  map_add' := map_add _
  map_smul' := (BundleSections.pullbackₛₗ (ChainNode.discHom A.disjoint h)
    (A.restrict h)).map_smulₛₗ

/-- The map of sections of a morphism of chains. -/
def bundlePush (f : ChainPoint.Hom A B) (h : n ≤ m.lift f.operation) :
    NodeBundle A W n →ₛₗ[f.map.hom.toRingHom] NodeBundle B W m where
  toFun := BundleSections.pullback (imageHom f h) (imageOver f h)
  map_add' := map_add _
  map_smul' := (BundleSections.pullbackₛₗ (imageHom f h) (imageOver f h)).map_smulₛₗ

theorem bundleRestrict_bundleRestrict (h : n ≤ N) (h' : N ≤ N') (s : NodeBundle A W n) :
    bundleRestrict h' (bundleRestrict h s) = bundleRestrict (h.trans h') s :=
  BundleSections.pullback_pullback (A.restrict h) (A.restrict h') (A.restrict (h.trans h'))
    (A.restrict_trans h h') s

theorem bundlePush_bundleRestrict (f : ChainPoint.Hom A B) (hn : n ≤ N) (hm : m ≤ M)
    (h : n ≤ m.lift f.operation) (h' : N ≤ M.lift f.operation) (s : NodeBundle A W n) :
    bundlePush f h' (bundleRestrict hn s) = bundleRestrict hm (bundlePush f h s) := by
  have h'' : n ≤ M.lift f.operation := hn.trans h'
  refine (BundleSections.pullback_pullback (h := imageHom f h'') (A.restrict hn) (imageOver f h')
    (imageOver f h'') ?_ s).trans (BundleSections.pullback_pullback (h := imageHom f h'')
      (imageOver f h) (B.restrict hm) (imageOver f h'') ?_ s).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (A.restrict_trans hn h'))
  · change (B.restrict hm).hom ≫ (f.torsor m).hom ≫ (A.restrict h).hom =
      (f.torsor M).hom ≫ (A.restrict h'').hom
    rw [← Category.assoc, f.naturality, Category.assoc, A.restrict_trans]

variable (W) in
/-- The sections of a bundle around the points, as ones off the points. -/
def bundleRange (hA : (colour A.operation).isHecke = true) (n : ChainNode A.operation) :
    Submodule A.algebra (OuterBundle A W hA) :=
  LinearMap.range (bundleRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅))

variable (A W) in
/-- The sections of a bundle on the disc around all points. -/
abbrev BundleAround (n : ChainNode A.operation) : Type u :=
  BundleSections W (A.discOn Set.univ) (A.torsor (n.around Set.univ))

instance (n : ChainNode A.operation) : Module A.algebra (BundleAround A W n) :=
  BundleSections.moduleAlgebra (D := A.discOn Set.univ)

instance (n : ChainNode A.operation) : IsScalarTower A.algebra
    (functionsFunctor.obj (A.discOn Set.univ)) (BundleAround A W n) :=
  BundleSections.instIsScalarTower (D := A.discOn Set.univ)

variable (W) in
/-- The multiples by a power of the ideal of the points, as sections off the points. -/
def deepRange (hA : (colour A.operation).isHecke = true) (n : ChainNode A.operation) (e : ℕ) :
    Submodule A.algebra (OuterBundle A W hA) :=
  ((A.graphsSumIdeal Set.univ ^ e • (⊤ : Submodule (functionsFunctor.obj (A.discOn Set.univ))
    (BundleAround A W n))).restrictScalars A.algebra).map
      (bundleRestrict (A := A) (n := n.around Set.univ) (le_topNode hA n ∅))

end Node

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) (S : InducedBundles φ B) {W : FDComod.{u, u} k H₁}

instance (n : ChainNode A.operation) : Module A.algebra (NodeSections T.chain n) :=
  DiscSections.moduleAlgebra (D := n.disc A.points)

instance (hA : (colour A.operation).isHecke = true) :
    Module A.algebra (OuterSections T.chain hA) :=
  DiscSections.moduleAlgebra (D := (topNode hA).disc A.points)

instance (hA : (colour A.operation).isHecke = true) :
    Module T.chain.algebra (OuterSections T.chain hA) :=
  DiscSections.moduleAlgebra (D := (topNode hA).disc A.points)

/-- Adjoint sections of an induced bundle with values in a part of the Lie algebra. -/
def nodePart (n : ChainNode A.operation)
    (ι : W ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom) :
    NodeBundle A W n →ₗ[A.algebra] NodeSections T.chain n where
  toFun := inducedMap (T.along n) ι
  map_add' := map_add _
  map_smul' r s := (inducedMap (T.along n) ι).map_smul ((n.disc A.points).baseHom r) s

variable (ι : W ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom) {n N : ChainNode A.operation}
  {m : ChainNode B.operation}

theorem nodeRestrict_nodePart (h : n ≤ N) (x : NodeBundle A W n) :
    nodeRestrict (A := T.chain) h (nodePart T n ι x) = nodePart T N ι (bundleRestrict h x) :=
  pullback_inducedMap (T.along n) (T.along N) (A.restrict h) (T.restrict h) (T.restrict_along h) ι x

theorem nodePush_nodePart (f : ChainPoint.Hom A B) (h : n ≤ m.lift f.operation)
    (x : NodeBundle A W n) : nodePush (A := T.chain) (B := S.chain) (InducedBundles.map T S f) h
      (nodePart T n ι x) = nodePart S m ι (bundlePush f h x) := by
  refine pullback_inducedMap (T.along n) (S.along m) (imageOver f h)
    (imageOver (InducedBundles.map T S f) h) ?_ ι x
  change ((f.torsor m).hom ≫ (A.restrict h).hom) ≫ (T.along n).hom =
    (S.along m).hom ≫ (InducedBundles.mapTorsor T S f m).hom ≫ (T.restrict h).hom
  rw [Category.assoc, T.restrict_along, InducedBundles.along_mapTorsor_assoc]

end MainEquivalence
