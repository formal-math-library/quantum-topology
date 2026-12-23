import Canon.Lemmas.MainEquivalence.Kunneth.FactorLines
import Canon.Lemmas.MainEquivalence.Kunneth.PairExtension
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCurveBundles

/-!
# Roots at the cuts of products with a fixed bundle

A bundle of a second group with a square root of a line, and a generator of this root, makes the
chains of modifications with roots for a first group into such chains for the product of the groups.
At each cut the bundle of the product with its root is the product of the two bundles with their
roots.

## Main definitions

* `MainEquivalence.rootExtension θ α hs`: the comparison of the lines at the cuts.
* `MainEquivalence.CurveBundles.toProductRoot`: the map to the product of the roots.

## Main results

* `MainEquivalence.CurveBundles.toProductRoot_natural`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₁]
  [Algebra.FiniteType k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  {X : Over (Spec (CommRingCat.of k))}

namespace BundlePair

variable {R A A' : CommAlgCat.{u} k} {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {a : R ⟶ A} {a' : R ⟶ A'} {E : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme A)}
  {E' : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme A')}
  {D : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
  {D' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A')} (T : BundlePair φ₁ φ₂ P a E D)
  {T' : BundlePair φ₁ φ₂ P a' E' D'}

/-- The maps to the factors agree on the algebras. -/
theorem agreeOnAlgebras {q : BunPoint X (hopfGroup k H₂)}
    (i : (bunStack X (hopfGroup k H₁)).toFinal.obj (⟨A, E⟩ : BunPoint X (hopfGroup k H₁)) ≅
      (bunStack X (hopfGroup k H₂)).toFinal.obj q)
    (hi : (base k).p.IsHomLift (𝟙 ((bunStack X (hopfGroup k H₁)).p.obj
      (⟨A, E⟩ : BunPoint X (hopfGroup k H₁)))) i.hom)
    (v : (⟨R, P⟩ : BunPoint X (hopfGroup k H₂)) ⟶ q)
    (h : a ≫ (show A ⟶ q.algebra from i.hom) = v.map) :
    AgreeOnAlgebras (p₁ := bunHopfMap X φ₁) (p₂ := bunHopfMap X φ₂)
      (b := (⟨A, D⟩ : BunPoint X (hopfGroup k H)))
      (a := ⟨(⟨A, E⟩ : BunPoint X (hopfGroup k H₁)), q, i, hi⟩)
      (fromBunImage (P := ⟨A, D⟩) T.toLeft) T.toRight v := by
  have e : a ≫ 𝟙 A ≫ 𝟙 A ≫ (show A ⟶ q.algebra from i.hom) = v.map := by
    rw [Category.id_comp, Category.id_comp, h]
  exact e

variable {T} in
/-- Maps of products over the second factor. -/
theorem isFactorMap {b : A ⟶ A'} (g : MapOver (X ◁ testHom b) D' D)
    (m : MapOver (X ◁ testHom b) E' E) (h : a ≫ b = a') (h₁ : g.hom ≫ T.left = T'.left ≫ m.hom)
    (h₂ : g.hom ≫ T.right = T'.right) :
    IsFactorMap (p₁ := bunHopfMap X φ₁) (p₂ := bunHopfMap X φ₂)
      (b := (⟨A, D⟩ : BunPoint X (hopfGroup k H))) (b' := (⟨A', D'⟩ : BunPoint X (hopfGroup k H)))
      (x := (⟨A, E⟩ : BunPoint X (hopfGroup k H₁))) (x' := (⟨A', E'⟩ : BunPoint X (hopfGroup k H₁)))
      (fromBunImage (P := ⟨A, D⟩) T.toLeft) T.toRight (fromBunImage (P := ⟨A', D'⟩) T'.toLeft)
      T'.toRight (⟨b, g⟩ : BunPoint.Hom (⟨A, D⟩ : BunPoint X (hopfGroup k H)) ⟨A', D'⟩)
      (⟨b, m⟩ : BunPoint.Hom (⟨A, E⟩ : BunPoint X (hopfGroup k H₁)) ⟨A', E'⟩) := by
  let f : BunPoint.Hom (⟨A, D⟩ : BunPoint X (hopfGroup k H)) ⟨A', D'⟩ := ⟨b, g⟩
  obtain rfl : mapAlong T'.toLeft T.toLeft g = m :=
    MapOver.ext (hom_ext_along T'.toLeft ((hom_mapAlong _ _ _).trans h₁))
  exact ⟨map_comp_fromBunImage (P := ⟨A, D⟩) (P' := ⟨A', D'⟩) T.toLeft T'.toLeft f,
    toRight_comp g h h₂⟩

end BundlePair

variable [IsMonHom (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))]
  [IsMonHom (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H))]
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  [IsSmoothProjectiveCurve X.hom]

/-- The bundles at the cuts as products, along maps of chains. -/
theorem isFactorMap_cutPair {R : CommAlgCat.{u} k}
    {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
    {A B : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
    (T : CurveBundles (hopfTransfer φ₁ φ₂ P) A a) (S : CurveBundles (hopfTransfer φ₁ φ₂ P) B b)
    (f : GlobalChain.Hom A B) (hf : a ≫ f.map = b) {D : GlobalCut A.operation}
    {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation) :
    IsFactorMap (p₁ := bunHopfMap X φ₁) (p₂ := bunHopfMap X φ₂) (fromBunImage (cutPair T D).toLeft)
      (cutPair T D).toRight (fromBunImage (cutPair S c).toLeft) (cutPair S c).toRight
      (GlobalChain.cutMap (T.map S f hf) h) (GlobalChain.cutMap f h) :=
  BundlePair.isFactorMap (b := f.map)
    (T := PairMaps.pullback (T.along D.1) (D.1.wholeCurve A.points D.2) (wholeCurve_domainPoint D))
    (T' := PairMaps.pullback (S.along c.1) (c.1.wholeCurve B.points c.2) (wholeCurve_domainPoint c))
    (((CurveBundles.mapTorsor T S f hf c.1).compOver (T.restrict h) rfl).restrict _
      (GlobalChain.fromCurve_cutMap f h))
    (((f.torsor c.1).compOver (A.restrict h) rfl).restrict _ (GlobalChain.fromCurve_cutMap f h)) hf
    (PairMaps.restrict_left _ _ (wholeCurve_domainPoint D) (wholeCurve_domainPoint c) _ _
      (PairMaps.compOver_left (T.along D.1) (T.along (c.1.lift f.operation)) (S.along c.1)
        (restrictDomain_domainPoint A a h) (liftDomain_domainPoint f hf c.1) rfl _ _))
    (PairMaps.restrict_right _ _ (wholeCurve_domainPoint D) (wholeCurve_domainPoint c) _ _
      (PairMaps.compOver_right (T.along D.1) (T.along (c.1.lift f.operation)) (S.along c.1)
        (restrictDomain_domainPoint A a h) (liftDomain_domainPoint f hf c.1) rfl _ _))

variable [IsAlgClosed k] [Algebra.FiniteType k H] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} {L : StackLine (bunStack X (hopfGroup k H))}
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory}
  (θ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F))
  (α : BasedFunctor.id _ ⟶ (prodLift (bunHopfMap X φ₁) (bunHopfMap X φ₂)).comp F)
  {r : SquareRootPoint L₂} {s : r.root}
  (hs : Submodule.span ((bunStack X (hopfGroup k H₂)).p.obj r.point) {s} = ⊤)

/-- **The comparison of the lines at the cuts**, for the square of a generator of a root. -/
abbrev rootExtension : LineExtension.{u, w} (hopfTransfer φ₁ φ₂ (BunPoint.torsor r.point)) L₁ L :=
  pairLineExtension (factorLine θ α) (P := BunPoint.torsor r.point) (span_square_eq_top hs)

namespace CurveBundles

variable {A B : RootedGlobalChain.{u, w} L₁} {a : BunPoint.algebra r.point ⟶ A.chain.algebra}
  {b : BunPoint.algebra r.point ⟶ B.chain.algebra}
  (T : CurveBundles (hopfTransfer φ₁ φ₂ (BunPoint.torsor r.point)) A.chain a)
  (S : CurveBundles (hopfTransfer φ₁ φ₂ (BunPoint.torsor r.point)) B.chain b)

section

variable (c : GlobalCut A.chain.operation) {q : SquareRootPoint L₂} (v : r ⟶ q)
  {i : (squareRootGerbe L₁).toFinal.obj (A.rootPoint c) ≅ (squareRootGerbe L₂).toFinal.obj q}
  (hi : (base k).p.IsHomLift (𝟙 ((squareRootGerbe L₁).p.obj (A.rootPoint c))) i.hom)
  (hv : a ≫ (show A.chain.algebra ⟶ BunPoint.algebra q.point from i.hom) =
    BunPoint.Hom.map v.point)

/-- **The map of a product with a fixed bundle** with its root to the product of the roots. -/
def toProductRoot : (T.rootedChain (rootExtension θ α hs)).rootPoint c ⟶
    (exteriorRoots θ).obj ⟨A.rootPoint c, q, i, hi⟩ :=
  toRootProduct θ α hs (P := ⟨A.rootPoint c, q, i, hi⟩) v
    (Q := (T.rootedChain (rootExtension θ α hs)).rootPoint c)
    (l := fromBunImage (cutPair T c).toLeft) (t := (cutPair T c).toRight)
    ((cutPair T c).agreeOnAlgebras i hi v.point hv) (AddMonoidHom.id _) (fun _ _ => rfl)
    Function.surjective_id fun x y =>
      ⟨(lineAlong (.refl _) (cutPair T c).toLeft).symm (A.square c x y),
        (lineAlong (.refl _) (cutPair T c).toLeft).apply_symm_apply _, rfl⟩

/-- It lies over the identity of the algebra. -/
theorem map_toProductRoot : HEq ((squareRootGerbe L).p.map (toProductRoot θ α hs T c v hi hv))
    (𝟙 ((squareRootGerbe L).p.obj ((T.rootedChain (rootExtension θ α hs)).rootPoint c))) :=
  (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq ((map_p_toPairImage α ((cutPair T c).agreeOnAlgebras
    i hi v.point hv)).trans (Category.comp_id _))).trans (eqToHom_heq_id_dom _ _ _))

end

/-- **It commutes with maps of chains** with roots. -/
theorem toProductRoot_natural (f : RootedGlobalChain.Hom A B) (hf : a ≫ f.chain.map = b)
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (h : D = c.lift f.chain.operation) {q q' : SquareRootPoint L₂} {v : r ⟶ q} {v' : r ⟶ q'}
    {i : (squareRootGerbe L₁).toFinal.obj (A.rootPoint D) ≅ (squareRootGerbe L₂).toFinal.obj q}
    {hi : (base k).p.IsHomLift (𝟙 ((squareRootGerbe L₁).p.obj (A.rootPoint D))) i.hom} {hv}
    {i' : (squareRootGerbe L₁).toFinal.obj (B.rootPoint c) ≅ (squareRootGerbe L₂).toFinal.obj q'}
    {hi' : (base k).p.IsHomLift (𝟙 ((squareRootGerbe L₁).p.obj (B.rootPoint c))) i'.hom} {hv'}
    (m : (⟨A.rootPoint D, q, i, hi⟩ : ((squareRootGerbe L₁).prod (squareRootGerbe L₂)).obj) ⟶
      ⟨B.rootPoint c, q', i', hi'⟩) (hm : m.fst = f.root h) (hm' : v ≫ m.snd = v') :
    CommSq ((T.rootedMap (rootExtension θ α hs) S f hf).root h) (toProductRoot θ α hs T D v hi hv)
      (toProductRoot θ α hs S c v' hi' hv') ((exteriorRoots θ).map m) := by
  refine toRootProduct_natural θ α hs _ m hm' (fun x => ?_) ?_
  · rw [hm]
    rfl
  · rw [hm, f.root_point h]
    exact isFactorMap_cutPair T S f.chain hf (congrArg Subtype.val h).le

end CurveBundles

end MainEquivalence

end
