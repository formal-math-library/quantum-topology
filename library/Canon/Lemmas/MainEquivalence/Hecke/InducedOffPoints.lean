import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.MainEquivalence.Hecke.OffPoints

/-!
# Induced bundles off moving points

A homomorphism of groups takes bundles off moving points to such bundles, and this commutes with the
restriction of bundles on the whole curve.

## Main definitions

* `SatakeTheory.MainEquivalence.offPointsMap`: the map of prestacks.
* `SatakeTheory.MainEquivalence.restrictInduced`: it commutes with restriction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G G' : Over (Spec k)} [GrpObj G] [GrpObj G']
  [IsSeparated X.hom] (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] {ι σ : Type u} [Fintype ι] (l : ι → σ)

/-- The functor on points that takes induced torsors. -/
def OffPoint.inducedFunctor : OffPoint X G l ⥤ OffPoint X G' l where
  obj A := ⟨A.algebra, A.points, inducedAlong π A.bundle⟩
  map m := ⟨m.map, m.points_eq, inducedMapOver π m.bundle⟩
  map_id _ := OffPoint.Hom.ext rfl (congrArg MapOver.hom
    (inducedMapOver_idMap (OffPoint.graphsComplementMap_id _)))
  map_comp m n := OffPoint.Hom.ext rfl (congrArg MapOver.hom (inducedMapOver_compOver n.bundle
    m.bundle (OffPoint.graphsComplementMap_comp _ _ _ _ _)))

/-- **Bundles off moving points along a homomorphism of groups**. -/
def offPointsMap : (offPoints X G l).toBasedCategory ⥤ᵇ (offPoints X G' l).toBasedCategory where
  toFunctor := OffPoint.inducedFunctor X π l
  w := rfl

variable {X l}

/-- The complement of the graphs of points over one algebra. -/
theorem graphsComplementMap_id_ι {R : CommAlgCat.{u} k} {x x' : ι → ((algSpec k).obj (op R) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map (𝟙 R).op ≫ x i) :
    graphsComplementMap ((algSpec k).map (𝟙 R).op) x x' h ≫ graphsComplementι x =
      graphsComplementι x' := by
  rw [graphsComplementMap_ι]
  simp

/-- The torsor induced from the restriction of a bundle is the restriction of the induced one. -/
def OffPoint.inducedRestriction (b : BunPoint X G) {x x' : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map (𝟙 b.algebra).op ≫ x i) :
    (OffPoint.inducedFunctor X π l).obj (restriction l b x) ⟶
      restriction l ((LanglandsTheory.BunPicard.inducedFunctor X π).obj b) x' where
  map := 𝟙 b.algebra
  points_eq i := h i
  bundle := (inducedMapOver π (MapOver.ofPullback b.torsor (graphsComplementι _))).lift
    (MapOver.ofPullback (inducedAlong π b.torsor) (graphsComplementι _)) _
    (graphsComplementMap_id_ι fun i => h (l i))

/-- It commutes with the inclusions. -/
@[reassoc]
theorem OffPoint.inducedRestriction_hom (b : BunPoint X G)
    {x x' : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map (𝟙 b.algebra).op ≫ x i) :
    (inducedRestriction (l := l) π b h).bundle.hom ≫
        (inducedMapOver π (MapOver.ofPullback b.torsor (graphsComplementι fun i => x (l i)))).hom =
      (inducedAlong π b.torsor).pullbackFst _ :=
  MapOver.lift_hom_fst _ _ _ (graphsComplementMap_id_ι fun i => h (l i))

/-- Morphisms over one map of algebras lie over one map of the complements. -/
theorem OffPoint.hom_proj_eq {A C : OffPoint X G l} {m n : A ⟶ C} (h : m.map = n.map) :
    m.bundle.hom ≫ A.bundle.proj = n.bundle.hom ≫ A.bundle.proj := by
  rw [m.bundle.isPullback.w, n.bundle.isPullback.w]
  simp only [h]

/-- Restrictions of maps of induced torsors commute with the inclusions. -/
theorem OffPoint.inducedMapOver_restrictionMap {b b' : BunPoint X G} (m : b ⟶ b')
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)} {x' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i) :
    (inducedMapOver π (restrictionMap (l := l) m h).bundle).hom ≫
        (inducedMapOver π (MapOver.ofPullback b.torsor (graphsComplementι fun i => x (l i)))).hom =
      (inducedMapOver π (MapOver.ofPullback b'.torsor (graphsComplementι fun i => x' (l i)))).hom ≫
        (inducedMapOver π m.torsor).hom := by
  have e : (restrictionMap (l := l) m h).bundle.compOver (MapOver.ofPullback b.torsor
      (graphsComplementι fun i => x (l i))) (graphsComplementMap_ι _ _ _ _) =
        (MapOver.ofPullback b'.torsor _).compOver m.torsor rfl :=
    MapOver.ext (restrictionMap_hom_fst m h)
  exact (congrArg MapOver.hom (inducedMapOver_compOver _ _ _)).symm.trans
    ((congrArg (fun z => (inducedMapOver π z).hom) e).trans
      (congrArg MapOver.hom (inducedMapOver_compOver _ _ _)))

/-- Maps to the fibres of `p` and `p'` commute with the map of the fibres. -/
theorem comp_eq_comp_of_square {C : Type*} [Category* C] {T T' I I' J J' : C} {u : T ⟶ I}
    {u' : T' ⟶ I'} {p : I ⟶ J} {p' : I' ⟶ J'} {f : T ⟶ J} {f' : T' ⟶ J'} {r : I' ⟶ I} {n : J' ⟶ J}
    {q : T' ⟶ T} (h : u ≫ p = f) (h' : u' ≫ p' = f') (hr : r ≫ p = p' ≫ n)
    (hq : q ≫ f = f' ≫ n) : (u' ≫ r) ≫ p = (q ≫ u) ≫ p := by
  rw [Category.assoc, hr, reassoc_of% h', Category.assoc, h, hq]

/-- **This is natural** in the bundle. -/
theorem OffPoint.inducedRestriction_naturality {b b' : BunPoint X G} (m : b ⟶ b')
    {x x₁ : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    {x' x₁' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    (h : ∀ i, x₁ i = (algSpec k).map (𝟙 b.algebra).op ≫ x i)
    (h' : ∀ i, x₁' i = (algSpec k).map (𝟙 b'.algebra).op ≫ x' i)
    (hx : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i)
    (hx₁ : ∀ i, x₁' i = (algSpec k).map m.map.op ≫ x₁ i) :
    (OffPoint.inducedFunctor X π l).map (restrictionMap m hx) ≫ inducedRestriction π b' h' =
      inducedRestriction π b h ≫
        restrictionMap ((LanglandsTheory.BunPicard.inducedFunctor X π).map m) hx₁ := by
  have hm : m.map ≫ 𝟙 b'.algebra = 𝟙 b.algebra ≫ m.map :=
    (Category.comp_id m.map).trans (Category.id_comp m.map).symm
  refine Hom.ext hm ((inducedMapOver π (MapOver.ofPullback b.torsor
    (graphsComplementι fun i => x (l i)))).isPullback.hom_ext ?_ (hom_proj_eq hm))
  refine (congrArg (· ≫ _) (comp_bundle_hom _ _)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (comp_bundle_hom _ _)).symm)
  exact comp_eq_comp_of_square (inducedRestriction_hom π b h) (inducedRestriction_hom π b' h')
    (inducedMapOver_restrictionMap π m hx)
    (restrictionMap_hom_fst ((LanglandsTheory.BunPicard.inducedFunctor X π).map m) hx₁)

variable (X l) [Fintype σ]

/-- Bundles with a tuple of points along a homomorphism of groups. -/
abbrev bunTupleMap : ((bunStack X G).prod (pointsStack X σ)).toBasedCategory ⥤ᵇ
    ((bunStack X G').prod (pointsStack X σ)).toBasedCategory :=
  ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp (bunStackMap X π))
    (ClassicalPrestack.fiberProductSnd _ _)

omit [IsSeparated X.hom] [Fintype σ] in
/-- The tuple of points does not change. -/
theorem tupleOver_bunTupleMap (P : ((bunStack X G).prod (pointsStack X σ)).obj) (i : σ) :
    tupleOver X G' ((bunTupleMap X π).obj P) i =
      (algSpec k).map (𝟙 P.fst.algebra).op ≫ tupleOver X G P i := by
  have h : ((bunTupleMap X π).obj P).iso = P.iso := Iso.ext
    ((prod_iso_hom_eq _).trans (prod_iso_hom_eq P).symm)
  change (algSpec k).map ((bunTupleMap X π).obj P).iso.inv.op ≫ _ = _
  rw [h]
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ tupleOver X G P i) ((algSpec k).map_id _).symm)

/-- **Restriction off moving points commutes with induction.** -/
def restrictInduced : (restrictToOffPoints X G l).comp (offPointsMap X π l) ⟶
    (bunTupleMap X π).comp (restrictToOffPoints (σ := σ) X G' l) where
  app P := OffPoint.inducedRestriction π P.fst (tupleOver_bunTupleMap X π P)
  naturality _ _ m := OffPoint.inducedRestriction_naturality π m.fst _ _ _ _
  isHomLift' P := IsHomLift.map (OffPoint.toAlgebra X G' l)
    (OffPoint.inducedRestriction π P.fst (tupleOver_bunTupleMap X π P))

end SatakeTheory.MainEquivalence

end
