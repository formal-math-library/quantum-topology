import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# Chains over one operation along a map of groups

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Chains of modifications on the curve over one operation, with roots of the first
line, give such chains for the second group.  The bundles at their cuts are the induced ones, and
the roots and the points are kept.

## Main definitions

* `MainEquivalence.inducedTuples`: bundles with a root and a tuple of points along a map of groups.
* `MainEquivalence.inducedCut`: the bundles at the cuts of induced chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- **Bundles with a root and a tuple of points along a map of groups.** -/
def inducedTuples (σ : Type u) [Fintype σ] :
    ((squareRootGerbe L₁).prod (pointsStack X σ)).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L₂).prod (pointsStack X σ)).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((ClassicalPrestack.fiberProductFst _ _).comp (squareRootGerbeMap (bunHopfMap X φ) i))
    (ClassicalPrestack.fiberProductSnd _ _)

variable {ρ : ModuleOperation.{u + 1}} (D : GlobalCut ρ)

/-- The map from the image of the bundle with its root at a cut to that of the induced chain. -/
def toInducedRoot (a : (rootedCurveFibre L₁ ρ).obj) :
    (squareRootGerbeMap (bunHopfMap X φ) i).obj ((rootFunctor L₁ D).obj a) ⟶
      (rootFunctor L₂ D).obj ((curveFibreMap i ρ).obj a) where
  point := fromBunImage ((inducedGlobal φ a.1.chain).cutAlong _)
  root := AddMonoidHom.id _
  root_smul r x := transportModule_smul_self _ r x
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square _ _ := rfl

/-- It commutes with maps of chains. -/
theorem map_comp_toInducedRoot {a b : (rootedCurveFibre L₁ ρ).obj} (f : a ⟶ b) :
    (squareRootGerbeMap (bunHopfMap X φ) i).map (rootHom f D) ≫ toInducedRoot i D b =
      toInducedRoot i D a ≫ rootHom ((curveFibreMap i ρ).map f) D := by
  let T := inducedGlobal φ a.1.chain
  let S := inducedGlobal φ b.1.chain
  let T' := T.cutAlong (cutAt ((forgetCurveRoots L₁ ρ).obj a) D)
  let S' := S.cutAlong (cutAt ((forgetCurveRoots L₁ ρ).obj b) D)
  have e := cutAt_lift ((forgetCurveRoots L₁ ρ).map f) D
  have h := (rootedGlobalMap i T S f.1).root_point e
  have h' := congrArg (bunMapAlong T' S') (f.1.root_point e)
  exact SquareRootPoint.Hom.ext ((map_comp_fromBunImage T' S' (rootHom f D).point).trans
    (congrArg (fromBunImage _ ≫ ·) (h.trans
      ((T.cutMap_map S f.1.chain (congrArg Subtype.val e).le).trans h'.symm)).symm)) rfl

/-- **The bundles with roots at the cuts of induced chains** are the images of the given ones. -/
def inducedRootMap : (rootFunctor L₁ D).comp (squareRootGerbeMap (bunHopfMap X φ) i) ⟶
    (curveFibreMap i ρ).comp (rootFunctor L₂ D) where
  app a := toInducedRoot i D a
  naturality _ _ f := map_comp_toInducedRoot i D f
  isHomLift' _ := IsHomLift.of_fac' _ _ _ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The bundles with roots and points at the cuts of induced chains** are the images of the given
ones. -/
def inducedCut : (cutTuple L₁ D).comp (inducedTuples i _) ⟶
    (curveFibreMap i ρ).comp (cutTuple L₂ D) :=
  prodLiftMap (inducedRootMap i D)
    (𝟙 ((forgetCurveRoots L₁ ρ).comp (tupleFunctor X (hopfGroup k H₁) ρ)))

end MainEquivalence
