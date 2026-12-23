import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateSpace
import Canon.Lemmas.MainEquivalence.Kunneth.BundleExtensions

/-!
# Chains of modifications with roots for a second group

If bundles of a second group that belong to those of a chain of modifications have the same relative
determinants, then square roots of these make a chain with roots of the second group from one of the
first.

## Main definitions

* `MainEquivalence.rootedBundles`: the chain of the bundles with the same roots.
* `MainEquivalence.rootedBundlesMap`: the map over a map of chains with roots.
* `MainEquivalence.bundleFunctor`: the chains that belong to a chain and a point of affine space.
* `MainEquivalence.rootedColourBundles`: the chains over operations with a colour as output.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral FactorisationOperation
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  (d : DetExtension.{u, w} 𝓔)

/-- The square of a line, for the bundles of the second group. -/
def ChainBundles.square {A : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    (T : ChainBundles 𝓔 A a) {D : RootSet A.operation} {M : ModuleCat.{u} A.algebra}
    (sq : A.SquareMap D M) : T.chain.SquareMap D M :=
  (d.runDet T D).toLinearMap ∘ₗ sq

open ChainBundles

section Rooted

variable {A B C : RootedChainPoint.{u, w} k H₁ X} {a : R ⟶ A.chain.algebra}
  {b : R ⟶ B.chain.algebra} {c : R ⟶ C.chain.algebra} (T : ChainBundles 𝓔 A.chain a)
  (S : ChainBundles 𝓔 B.chain b) (U : ChainBundles 𝓔 C.chain c)

/-- **The chain of the bundles with the same roots.** -/
@[reducible] def rootedBundles : RootedChainPoint.{u, w} k H₂ X where
  chain := T.chain
  root := A.root
  invertible := A.invertible
  square D := square d T (A.square D)
  square_bijective D := (d.runDet T D).bijective.comp (A.square_bijective D)
  mul h := A.mul h
  mul_bijective h := A.mul_bijective h
  square_mul h x₁ y₁ x₂ y₂ := (d.isRunComposite_iff T h).2 (A.square_mul h x₁ y₁ x₂ y₂)
  mul_mul h₁₂ h h₂₃ h' := A.mul_mul h₁₂ h h₂₃ h'
  mul_swap h h' := A.mul_swap h h'

/-- The map of the chains of bundles over a map of chains with roots. -/
@[reducible] def rootedBundlesMap (f : RootedChainPoint.Hom A B) (hf : a ≫ f.chain.map = b) :
    RootedChainPoint.Hom (rootedBundles d T) (rootedBundles d S) where
  chain := map T S f.chain hf
  root h := f.root h
  span_root h := f.span_root h
  root_square h x y := (d.isRunPushed_iff T S f.chain hf h).2 (f.root_square h x y)
  root_mul h₁ h₂ h₃ h h' x y := f.root_mul h₁ h₂ h₃ h h' x y

theorem rootedBundlesMap_id (h : a ≫ (RootedChainPoint.Hom.id A).chain.map = a) :
    rootedBundlesMap d T T (RootedChainPoint.Hom.id A) h =
      RootedChainPoint.Hom.id (rootedBundles d T) :=
  RootedChainPoint.Hom.ext' (map_id T h) fun _ _ _ => rfl

theorem rootedBundlesMap_comp (f : RootedChainPoint.Hom A B) (g : RootedChainPoint.Hom B C)
    (hf : a ≫ f.chain.map = b) (hg : b ≫ g.chain.map = c) (h : a ≫ (f.comp g).chain.map = c) :
    rootedBundlesMap d T U (f.comp g) h =
      (rootedBundlesMap d T S f hf).comp (rootedBundlesMap d S U g hg) :=
  RootedChainPoint.Hom.ext' (map_comp T S U f.chain g.chain hf hg h) fun _ _ _ => rfl

end Rooted

section Colours

variable {B B' : RootedColourChain.{u, w} k H₁ X} {b : R ⟶ B.point.chain.algebra}
  {b' : R ⟶ B'.point.chain.algebra}

/-- The chain of the bundles over an operation with a colour as output, with the same roots. -/
@[reducible] def rootedColourBundles (S : ChainBundles 𝓔 B.point.chain b) :
    RootedColourChain.{u, w} k H₂ X :=
  ⟨B.operation, rootedBundles d S, B.operation_eq⟩

/-- The map of these chains over a map of chains with roots. -/
@[reducible] def rootedColourBundlesMap (S : ChainBundles 𝓔 B.point.chain b)
    (S' : ChainBundles 𝓔 B'.point.chain b') (h : B ⟶ B')
    (hb : b ≫ (RootedColourChain.Hom.point h).chain.map = b') :
    rootedColourBundles d S ⟶ rootedColourBundles d S' :=
  ⟨RootedColourChain.Hom.operation (B := B) (C := B') h,
    rootedBundlesMap d S S' (RootedColourChain.Hom.point h) hb,
    RootedColourChain.Hom.operation_eq (B := B) (C := B') h⟩

end Colours

section Coordinates

variable {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)

/-- A point of affine space as a map of algebras. -/
def affinePoint {A : CommAlgCat.{u} k} (z : Fin n → A) : R ⟶ A :=
  CommAlgCat.ofHom ((MvPolynomial.aeval z).comp (e.symm : R →ₐ[k] MvPolynomial (Fin n) k))

omit [IsAlgClosed k] in
theorem affinePoint_comp {A B : CommAlgCat.{u} k} (z : Fin n → A) (f : A ⟶ B) :
    affinePoint e z ≫ f = affinePoint e fun i => f.hom (z i) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := k) z f.hom) (e.symm x))

omit [IsAlgClosed k] in
/-- The points of affine space of chains move along maps. -/
theorem affinePoint_elements {A B : (chainCoordinates k H₁ X n).Elements} (f : A ⟶ B) :
    affinePoint e A.2.down ≫ (RootedChainPoint.Hom.chain f.1).map = affinePoint e B.2.down := by
  have h : (fun i => (RootedChainPoint.Hom.chain f.1).map.hom (A.2.down i)) = B.2.down :=
    congrArg ULift.down f.2
  rw [affinePoint_comp, h]

/-- **The chains of the bundles that belong to a chain and a point of affine space.** -/
def bundleFunctor (d : DetExtension.{u, u + 1} 𝓔) :
    (chainCoordinates k H₁ X n).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X where
  obj A := rootedBundles d (chainBundles 𝓔 A.1.chain (affinePoint e A.2.down))
  map {A B} f := rootedBundlesMap d (chainBundles 𝓔 A.1.chain (affinePoint e A.2.down))
    (chainBundles 𝓔 B.1.chain (affinePoint e B.2.down)) f.1 (affinePoint_elements e f)
  map_id A := rootedBundlesMap_id d (chainBundles 𝓔 A.1.chain (affinePoint e A.2.down)) _
  map_comp f g := rootedBundlesMap_comp d _ _ _ f.1 g.1 _ _ _

end Coordinates

end MainEquivalence
