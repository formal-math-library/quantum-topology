import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Kunneth.ChartCoordinates
import Canon.Lemmas.MainEquivalence.Kunneth.CoordinateBundles
import Canon.Lemmas.MainEquivalence.Kunneth.CutRoots
import Canon.Lemmas.MainEquivalence.Kunneth.HeckeBundles
import Canon.Lemmas.MainEquivalence.Transformations.Proofs.PointMaps

/-!
# Products with the roots of a chart

Let a family of bundles with a square root of a line, over a polynomial algebra, give a chart of
affine space for a second group.  Products with its members make a chain of Hecke actions for a
first group with a point of affine space into a chain for the product of the groups.  Over the
module without labels this is the product of roots with the chart, so half-twisted crystals on
bundles pull back to their inverse images along this product.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.map_pointArrow`: the algebras under the map of a point to its
  pushforwards.
* `MainEquivalence.exists_fromTimesRoot`: the comparison with the product of roots.
* `MainEquivalence.areNaturallyEquivalent_timesRoot`: half-twisted crystals on bundles.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- The map of algebras under the map of a point to a pushforward. -/
theorem map_pointArrow (b : X.obj) (z : (schemePointsPrestack (pointSpec b)).obj)
    {f : X.p.obj b ⟶ z.1} (hf : z.2 = (algSpec (CommRingCat.of k)).map f.op) :
    X.p.map (pointArrow b z) = f ≫ eqToHom ((pointMorphism b).w_obj z).symm := by
  have key : ∀ (s : (X.mapsFrom b).Elements)
      (z : ((Scheme.schemePoints (CommRingCat.of k)).obj (pointSpec b)).Elements)
      (_ : (sliceToScheme X (𝟙 (pointSpec b))).obj s = z) (f : X.p.obj b ⟶ z.1)
      (_ : z.2 = (algSpec (CommRingCat.of k)).map f.op) (h : z.1 = X.p.obj s.1),
      X.p.map s.2.down = f ≫ eqToHom h := by
    rintro s _ rfl f hf h
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact congrArg Quiver.Hom.unop ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      ((Category.comp_id _).symm.trans hf))
  exact key _ _ (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec b))) z) f hf _

end SatakeTheory.CoarseFunctor.Frame

open MonoidalCategory CartesianMonoidalCategory ClassicalLanglands HopfAlgebra InfinityCat
  LanglandsSpectral Limits SSet SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori
open SatakeTheory.CoarseFunctor.Frame (pointMorphism pointArrow pointArrow_naturality map_pointArrow)

namespace MainEquivalence

/-- A natural transformation over identities, to a functor with groupoids as fibres, has an inverse
over identities. -/
theorem exists_natTrans_of_heq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} {p : D ⥤ E} (τ : F ⟶ G)
    (hp : ∀ {a b : D} (f : a ⟶ b), IsIso (p.map f) → IsIso f)
    (hτ : ∀ c, HEq (p.map (τ.app c)) (𝟙 (p.obj (F.obj c))))
    (hFG : ∀ c, p.obj (F.obj c) = p.obj (G.obj c)) :
    ∃ ν : G ⟶ F, ∀ c, HEq (p.map (ν.app c)) (𝟙 (p.obj (G.obj c))) := by
  have key {A B : E} (h : A = B) {f : A ⟶ B} (hf : HEq f (𝟙 A)) :
      IsIso f ∧ ∀ g : B ⟶ A, f ≫ g = 𝟙 A → HEq g (𝟙 B) := by
    subst h
    obtain rfl := eq_of_heq hf
    exact ⟨inferInstance, fun g hg => heq_of_eq ((Category.id_comp g).symm.trans hg)⟩
  have (c : C) : IsIso (τ.app c) := hp _ (key (hFG c) (hτ c)).1
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  refine ⟨inv τ, fun c => (key (hFG c) (hτ c)).2 _ ?_⟩
  rw [← p.map_comp, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app, p.map_id]

section Points

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {r : X.obj} {n : ℕ}
  (e : MvPolynomial (Fin n) k ≃ₐ[k] X.p.obj r) {A : CommAlgCat.{u} k}
  (z : ULift.{u + 1} (Fin n → A))

/-- The point of the spectrum of a polynomial algebra with given coordinates. -/
abbrev specTuple : (schemePointsPrestack (pointSpec r)).obj :=
  (coordinateElements (chartCoordinates e)).obj ⟨A, z⟩

/-- The map of algebras to a member of a family over affine space. -/
theorem map_pointArrow_specTuple : X.p.map (pointArrow r (specTuple e z)) =
    affinePoint e z.down ≫ eqToHom ((pointMorphism r).w_obj (specTuple e z)).symm :=
  map_pointArrow r (specTuple e z) rfl

end Points

variable {k H H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsMonHom (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))] [IsMonHom (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H))]
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory}
  (θ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F))
  (α : BasedFunctor.id _ ⟶ (prodLift (bunHopfMap X φ₁) (bunHopfMap X φ₂)).comp F)
  {r : (squareRootGerbe L₂).obj} {s : SquareRootPoint.root r}
  (hs : Submodule.span ((bunStack X (hopfGroup k H₂)).p.obj (SquareRootPoint.point r)) {s} = ⊤)
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] BunPoint.algebra (SquareRootPoint.point r))
  {χ₁ : RatioFamily.{u, u + 1} L₁} (hχ₁ : IsDetRatio χ₁) {χ₂ : RatioFamily.{u, u + 1} L}
  (hχ₂ : IsDetRatio χ₂)
  {d : DetExtension (hopfTransfer φ₁ φ₂ (BunPoint.torsor (SquareRootPoint.point r)))}
  (w : RatioRoot (rootExtension θ α hs) d χ₁ χ₂)

section Curve

variable {A B : RootedGlobalChain.{u, u + 1} L₁} {z : ULift.{u + 1} (Fin n → A.chain.algebra)}
  {y : ULift.{u + 1} (Fin n → B.chain.algebra)}

/-- The map of bundles with roots of a chain on the curve. -/
def curveToTimesRoot (h : IsBunElement (globalCoordinates χ₁ hχ₁ n) ⟨.left A, z⟩) :
    ((curveBundles (hopfTransfer φ₁ φ₂ (BunPoint.torsor (SquareRootPoint.point r))) A.chain
        (affinePoint e z.down)).rootedChain (rootExtension θ α hs)).rootPoint
          (GlobalCut.start A.chain.operation) ⟶
      (timesRoot θ (pointMorphism r)).obj
        ((coordinateRoots χ₁ hχ₁ (chartCoordinates e)).obj ⟨⟨.left A, z⟩, h⟩) :=
  CurveBundles.toProductRoot θ α hs _ _ (pointArrow r (specTuple (X := squareRootGerbe L₂) e z)) _
    (map_pointArrow_specTuple (X := squareRootGerbe L₂) e z).symm

/-- It commutes with maps of chains. -/
theorem curveToTimesRoot_natural {h : IsBunElement (globalCoordinates χ₁ hχ₁ n) ⟨.left A, z⟩}
    {h' : IsBunElement (globalCoordinates χ₁ hχ₁ n) ⟨.left B, y⟩}
    (f : (⟨⟨.left A, z⟩, h⟩ : (IsBunElement (globalCoordinates χ₁ hχ₁ n)).FullSubcategory) ⟶
      ⟨⟨.left B, y⟩, h'⟩) :
    CommSq ((CurveBundles.rootedMap (rootExtension θ α hs)
        (curveBundles _ A.chain (affinePoint e z.down))
        (curveBundles _ B.chain (affinePoint e y.down)) f.hom.1
        (affinePoint_comp_eq e f.hom.2)).root
          (GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1 _ _))
      (curveToTimesRoot θ α hs e hχ₁ h) (curveToTimesRoot θ α hs e hχ₁ h')
      ((timesRoot θ (pointMorphism r)).map
        ((coordinateRoots χ₁ hχ₁ (chartCoordinates e)).map f)) :=
  CurveBundles.toProductRoot_natural θ α hs _ _ f.hom.1 (affinePoint_comp_eq e f.hom.2)
    (GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1 _ _) _ rfl
    (pointArrow_naturality (X := squareRootGerbe L₂) r _)

end Curve

section Chains

variable {c c' : (globalCoordinates χ₁ hχ₁ n).Elements}
  (g : HeckeChain.IsBunLevel χ₂ hχ₂ ((heckeBundleFunctor e hχ₁ hχ₂ w).obj c))
  (g' : HeckeChain.IsBunLevel χ₂ hχ₂ ((heckeBundleFunctor e hχ₁ hχ₂ w).obj c'))

/-- The map of bundles with roots of a chain over the module without labels. -/
def toTimesRoot (h : IsBunElement _ c) :
    HeckeChain.rootPoint χ₂ hχ₂ ((heckeBundleFunctor e hχ₁ hχ₂ w).obj c) g ⟶
      (timesRoot θ (pointMorphism r)).obj
        ((coordinateRoots χ₁ hχ₁ (chartCoordinates e)).obj ⟨c, h⟩) :=
  match c, h, g with
  | ⟨.left _, _⟩, h, _ => curveToTimesRoot θ α hs e hχ₁ h
  | ⟨.right (.inl B), _⟩, h, _ => (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  | ⟨.right (.inr s), _⟩, h, _ => (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- It lies over the identity of the algebra. -/
theorem map_toTimesRoot (h : IsBunElement _ c) :
    HEq ((squareRootGerbe L).p.map (toTimesRoot θ α hs e hχ₁ hχ₂ w g h))
      (𝟙 ((squareRootGerbe L).p.obj
        (HeckeChain.rootPoint χ₂ hχ₂ ((heckeBundleFunctor e hχ₁ hχ₂ w).obj c) g))) := by
  rcases c with ⟨A | B | s, z⟩
  · exact CurveBundles.map_toProductRoot θ α hs _ _ _ _
      (map_pointArrow_specTuple (X := squareRootGerbe L₂) e z).symm
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- It commutes with maps of chains. -/
theorem toTimesRoot_natural (h : IsBunElement _ c) (h' : IsBunElement _ c')
    (f : (⟨c, h⟩ : (IsBunElement (globalCoordinates χ₁ hχ₁ n)).FullSubcategory) ⟶ ⟨c', h'⟩) :
    CommSq (HeckeChain.rootMap χ₂ hχ₂ ((heckeBundleFunctor e hχ₁ hχ₂ w).map f.hom) g g')
      (toTimesRoot θ α hs e hχ₁ hχ₂ w g h) (toTimesRoot θ α hs e hχ₁ hχ₂ w g' h')
      ((timesRoot θ (pointMorphism r)).map
        ((coordinateRoots χ₁ hχ₁ (chartCoordinates e)).map f)) := by
  rcases c with ⟨A | B | s, z⟩
  · rcases c' with ⟨A' | B | s, z'⟩
    · exact curveToTimesRoot_natural θ α hs e hχ₁ f
    · exact (HeckeChain.isEmpty_colours h'.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours h'.2).2.elim s.1.root
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

end Chains

/-- **Over the module without labels** the chains for the product of the groups are products of
roots with the chart. -/
theorem exists_fromTimesRoot :
    ∃ ν : coordinateRoots χ₁ hχ₁ (chartCoordinates e) ⋙
        (timesRoot θ (pointMorphism r)).toFunctor ⟶
          bunElementFunctor (heckeBundleFunctor_toBase e hχ₁ hχ₂ w) ⋙ HeckeChain.bunRoots χ₂ hχ₂,
      ∀ c, HEq ((squareRootGerbe L).p.map (ν.app c)) (𝟙 ((squareRootGerbe L).p.obj
        ((coordinateRoots χ₁ hχ₁ (chartCoordinates e) ⋙
          (timesRoot θ (pointMorphism r)).toFunctor).obj c))) := by
  let b := bunElementFunctor (heckeBundleFunctor_toBase e hχ₁ hχ₂ w)
  let τ : b ⋙ HeckeChain.bunRoots χ₂ hχ₂ ⟶ coordinateRoots χ₁ hχ₁ (chartCoordinates e) ⋙
      (timesRoot θ (pointMorphism r)).toFunctor :=
    { app := fun c => toTimesRoot θ α hs e hχ₁ hχ₂ w (b.obj c).property c.property
      naturality := fun c c' f =>
        (toTimesRoot_natural θ α hs e hχ₁ hχ₂ w _ _ c.property c'.property f).w }
  exact exists_natTrans_of_heq τ (fun f _ => isIso_of_isIso_map (X := squareRootGerbe L) f)
    (fun c => map_toTimesRoot θ α hs e hχ₁ hχ₂ w _ c.property) fun c =>
      (HeckeChain.base_rootPoint χ₂ hχ₂ _ _).trans ((congrArg Prod.snd (Functor.congr_obj
        (heckeBundleFunctor_toBase e hχ₁ hχ₂ w) c.obj)).trans
          ((HeckeChain.base_rootPoint χ₁ hχ₁ c.obj.1 c.property).symm.trans
            ((timesRoot θ (pointMorphism r)).w_obj
              ((coordinateRoots χ₁ hχ₁ (chartCoordinates e)).obj c)).symm))

variable [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Half-twisted crystals on bundles, pulled back to chains with a point of the chart**, are their
inverse images along the product of roots with the chart. -/
theorem areNaturallyEquivalent_timesRoot
    (hF : InnerFibration (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)) :
    AreNaturallyEquivalent
      (globalHeckeSheaves.ofBunSheaves χ₂ hχ₂ ≫ fibreMap
        (correspondenceFamily.pullback (moduleFamilyProj k)
          (dgPointsOverMap (globalCoordinateMap (heckeBundleFunctor_toBase e hχ₁ hχ₂ w))
            (globalCoordinateMap_toAlgebras _))
          (globalCoordinateMap_operations _) (pullback.lift_snd _ _ _))
        (correspondenceFamily.pullback_proj (moduleFamilyProj k) _ _ _) _)
      (((halfTwisted L).ι ≫ Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (timesRoot θ (pointMorphism r)))) ≫
          coordinateSheaves χ₁ hχ₁ (chartCoordinates e)) := by
  obtain ⟨ν, hν⟩ := exists_fromTimesRoot θ α hs e hχ₁ hχ₂ w
  exact areNaturallyEquivalent_coordinateSheaves (chartCoordinates e) _ ν hν hF

end MainEquivalence

end
