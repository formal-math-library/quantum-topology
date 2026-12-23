import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.MainEquivalence.Isogeny.BundlePointHomotopy
import Canon.Lemmas.MainEquivalence.Isogeny.HeckeChains

/-!
# Bundles with roots along an isogeny

An isogeny takes a bundle with a square root of a line to its image, and a chain of Hecke actions to
one with an induced bundle.  For chains over the module without labels alone these are isomorphic.

## Main definitions

* `MainEquivalence.fromRootImage`: the isomorphism of the image of a bundle with a root and the
  induced bundle with this root.
* `MainEquivalence.bunRootsAlong`: the comparison for chains over the module without labels.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

section Roots

variable {A B : RootedGlobalChain.{u, w} L₁} (T : InducedGlobalBundles φ A.chain)
  (S : InducedGlobalBundles φ B.chain)

/-- The isomorphism of the image of a bundle with a root and the induced bundle with this root. -/
def fromRootImage (c : GlobalCut A.chain.operation) :
    SquareRootPoint.image (bunHopfMap X φ) i (A.rootPoint c) ⟶
      (rootedGlobalChain i T).rootPoint c where
  point := fromBunImage (T.cutAlong c)
  root := AddMonoidHom.id (A.root c)
  root_smul _ _ := rfl
  span_range_root := by
    refine (congrArg (Submodule.span _) ?_).trans Submodule.span_univ
    exact Set.range_id
  map_square _ _ := rfl

/-- It commutes with maps of chains. -/
theorem map_comp_fromRootImage (f : RootedGlobalChain.Hom A B) {D : GlobalCut A.chain.operation}
    {c : GlobalCut B.chain.operation} (h : D = c.lift f.chain.operation) :
    SquareRootPoint.imageMap (bunHopfMap X φ) i (f.root h) ≫ fromRootImage i S c =
      fromRootImage i T D ≫ (rootedGlobalMap i T S f).root h :=
  SquareRootPoint.Hom.ext
    ((congrArg (fun t => (bunHopfMap X φ).map t ≫ fromBunImage (S.cutAlong c))
      (f.root_point h)).trans ((map_comp_fromBunImage (T.cutAlong D) (S.cutAlong c)
        (GlobalChain.cutMap f.chain (congrArg Subtype.val h).le)).trans
          (congrArg (fromBunImage (T.cutAlong D) ≫ ·)
            (T.cutMap_map S f.chain (congrArg Subtype.val h).le).symm)))
    rfl

end Roots

variable [Algebra.FiniteType k H₁] (hφ : DetTransfer.{u, u + 1} φ)
  {χ : RatioFamily.{u, u + 1} L₂} (hχ : IsDetRatio χ)

/-- The map of the bundles with roots of a chain over the module without labels. -/
def fromBunRootsImage (c : HeckeChain (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))
    (h : HeckeChain.IsBunLevel _ _ c)
    (h' : HeckeChain.IsBunLevel χ hχ ((heckeChainFunctor hφ i hχ).obj c)) :
    SquareRootPoint.image (bunHopfMap X φ) i (HeckeChain.rootPoint _ _ c h) ⟶
      HeckeChain.rootPoint χ hχ ((heckeChainFunctor hφ i hχ).obj c) h' :=
  match c, h, h' with
  | .left A, _, _ => fromRootImage i (inducedGlobal φ A.chain) (GlobalCut.start A.chain.operation)
  | .right (.inl B), h, _ => (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  | .right (.inr s), h, _ => (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- It commutes with maps of chains. -/
theorem map_comp_fromBunRootsImage
    {c c' : HeckeChain (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ)} (f : c ⟶ c')
    (h : HeckeChain.IsBunLevel _ _ c) (h' : HeckeChain.IsBunLevel _ _ c')
    (g : HeckeChain.IsBunLevel χ hχ ((heckeChainFunctor hφ i hχ).obj c))
    (g' : HeckeChain.IsBunLevel χ hχ ((heckeChainFunctor hφ i hχ).obj c')) :
    SquareRootPoint.imageMap (bunHopfMap X φ) i (HeckeChain.rootMap _ _ f h h') ≫
        fromBunRootsImage i hφ hχ c' h' g' =
      fromBunRootsImage i hφ hχ c h g ≫
        HeckeChain.rootMap χ hχ ((heckeChainFunctor hφ i hχ).map f) g g' := by
  rcases c with A | B | s
  · rcases c' with A' | B | s
    · exact map_comp_fromRootImage i (inducedGlobal φ A.chain) (inducedGlobal φ A'.chain) f _
    · exact (HeckeChain.isEmpty_colours h'.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours h'.2).2.elim s.1.root
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- **Bundles with roots of chains over the module without labels, along an isogeny.** -/
def bunRootsAlong : HeckeChain.bunRoots (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) ⋙
      (squareRootGerbeMap (bunHopfMap X φ) i).toFunctor ⟶
    bunLevelFunctor (heckeChainFunctor_toBase hφ i hχ) ⋙ HeckeChain.bunRoots χ hχ where
  app c := fromBunRootsImage i hφ hχ c.obj c.property
    (isBunLevel_obj (heckeChainFunctor_toBase hφ i hχ) c.property)
  naturality c c' f := map_comp_fromBunRootsImage i hφ hχ f.hom c.property c'.property _ _

/-- It is constant on algebras. -/
theorem map_fromBunRootsImage
    (c : HeckeChain (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))
    (h : HeckeChain.IsBunLevel _ _ c)
    (h' : HeckeChain.IsBunLevel χ hχ ((heckeChainFunctor hφ i hχ).obj c)) :
    HEq ((squareRootGerbe L₂).p.map (fromBunRootsImage i hφ hχ c h h'))
      (𝟙 ((squareRootGerbe L₂).p.obj
        (SquareRootPoint.image (bunHopfMap X φ) i (HeckeChain.rootPoint _ _ c h)))) := by
  rcases c with A | B | s
  · rfl
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

end MainEquivalence
