/-
Restrictions of the transformations of morphisms of level diagrams with one colour.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelComposites
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelRestriction
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.LevelTransformations

/-!
# Restrictions of the transformations of morphisms of level diagrams

A map `[a'] → [a]` includes the chains of elements of `[a']` in those of `[a]`.  Over the former,
the transformation of diagrams that a morphism of level diagrams with one colour gives is that of
the restriction of the morphism.

## Main definitions and results

* `Supplements.pullbackTrans`: the transformations over the chains of elements of `[a']` that the
  morphisms of the restrictions of two level diagrams give.
* `Supplements.levelTrans_comp_restrictFunctor`: the restrictions of transformations.
* `Supplements.full_pullbackTrans`, `Supplements.faithful_pullbackTrans`: the transformations
  over the smaller shape determine the morphisms.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon InfinityCat
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictFunctor)

namespace Supplements

variable {k : Type w} [Field k]

section Places

variable {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)

/-- The places of chains of elements of `[a']` are carried to those of their images. -/
theorem chainPlaceFunctor_comp_base :
    chainPlaceFunctor.{u} a' ⋙ Place.base (ColourMap.id 1) θ.toOrderHom =
      (Over.map ((DeltaN.lift 1).map fun _ => θ)).op ⋙ chainPlaceFunctor a :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The places of the images of chains of elements of `[a']`. -/
theorem overFunctor_comp_chainPlaces : (NDelta.overFunctor.{u} 1).map (fun _ => θ) ≫ chainPlaces a =
    chainPlaces a' ≫ nerveMap (Place.base (ColourMap.id 1) θ.toOrderHom) := by
  ext ⟨n⟩ x
  exact (congrArg (x ⋙ ·) (chainPlaceFunctor_comp_base θ)).symm

end Places

section Shape

variable {m a : ℕ} {K K' : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a)) (g : K' ⟶ K)

/-- The morphism of places of the image of an edge. -/
theorem placeHom_map {s t : K' _⦋0⦌} (e : Edge s t) :
    placeHom P (e.map g) = placeHom (g ≫ P) e :=
  rfl

/-- The 2-cells of the diagram of a level diagram. -/
theorem comp_levelDiagram (L : LevelData k m (Fin (a + 1))) {x y z : K _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {h : Edge x z} (t : Edge.CompStruct e f h) : (levelDiagram P L).as.comp t =
      Place.arrowComp (LevelHom.idCompIso (LevelHom.id L)) (placeHom_comp P t) :=
  rfl

/-- The diagram of a level diagram over a part of the shape. -/
theorem restrictObj_levelDiagram (L : LevelData k m (Fin (a + 1))) :
    restrictObj g (levelDiagram P L) = levelDiagram (g ≫ P) L := by
  refine congrArg Diagrams.mk (Published2.DuskinNerve.Diagram.ext_heq (fun _ => rfl)
    (fun _ => HEq.rfl) fun t => ?_)
  refine (heq_of_eq (comp_levelDiagram P L (t.map g))).trans (HEq.trans ?_
    (heq_of_eq (comp_levelDiagram (g ≫ P) L t).symm))
  exact arrowComp_heq rfl rfl rfl HEq.rfl (placeHom_map P g _) (placeHom_map P g _) _ _

variable {L L' : LevelData k m (Fin (a + 1))}

/-- The 2-cells of the transformation of a morphism of level diagrams. -/
theorem naturality_levelTrans (G : LevelHom L L') {x y : K _⦋0⦌} (e : Edge x y) :
    Diagrams.Trans.naturality ((levelTrans P L L').obj G) e = levelSquare G (placeHom P e) :=
  rfl

/-- The 2-cells of equal morphisms of places. -/
theorem levelSquare_heq (G : LevelHom L L') {p q : Place.{u} m a} {f f' : p ⟶ q} (h : f = f') :
    levelSquare G f ≍ levelSquare G f' := by
  subst h
  rfl

variable (L L') in
/-- The transformations of morphisms of level diagrams over a part of the shape. -/
theorem levelTrans_comp_restrictFunctor_heq :
    levelTrans P L L' ⋙ restrictFunctor g (levelDiagram P L) (levelDiagram P L') ≍
      levelTrans (g ≫ P) L L' := by
  refine functor_heq_of_app (restrictObj_levelDiagram P g L) (restrictObj_levelDiagram P g L')
    (fun G => ?_) fun {G G'} η s => ?_
  · refine Diagrams.trans_heq (restrictObj_levelDiagram P g L) (restrictObj_levelDiagram P g L')
      (fun s => ?_) fun {s t} e => ?_
    · exact HEq.rfl
    · refine (heq_of_eq (naturality_levelTrans P G (e.map g))).trans (HEq.trans ?_
        (heq_of_eq (naturality_levelTrans (g ≫ P) G e).symm))
      exact levelSquare_heq G (placeHom_map P g e)
  · exact HEq.rfl

end Shape

section Restriction

variable {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (L L' : LevelData k 1 (Fin (a + 1)))

/-- The restriction of the diagram of a level diagram is the diagram of its restriction. -/
theorem restrictObj_chainPlaces :
    restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces.{u} a) L) =
      levelDiagram (chainPlaces a') (L.pullback (ColourMap.id 1) θ.toOrderHom) :=
  (restrictObj_levelDiagram _ _ L).trans ((congrArg (fun P => levelDiagram P L)
    (overFunctor_comp_chainPlaces θ)).trans (levelDiagram_pullback _ _ _ L).symm)

/-- Functors to the transformations between equal diagrams. -/
theorem exists_trans_heq {K : SSet.{u}} {B : Type*} [Bicategory B] {C : Type*} [Category C]
    {X Y X' Y' : Diagrams K B} (hX : X = X') (hY : Y = Y') (F : C ⥤ (X ⟶ Y)) :
    ∃ F' : C ⥤ (X' ⟶ Y'), F' ≍ F := by
  subst hX hY
  exact ⟨F, HEq.rfl⟩

/-- The transformations between the restrictions of the diagrams of two level diagrams that the
morphisms between the restrictions of these give. -/
def pullbackTrans : LevelHom (L.pullback (ColourMap.id 1) θ.toOrderHom)
    (L'.pullback (ColourMap.id 1) θ.toOrderHom) ⥤
      (restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces.{u} a) L) ⟶
        restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces a) L')) :=
  (exists_trans_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (levelTrans (chainPlaces a') _ _)).choose

/-- The transformations of morphisms of the restrictions are those between their diagrams. -/
theorem pullbackTrans_heq : pullbackTrans.{w, u} θ L L' ≍
    levelTrans (chainPlaces.{u} a') (L.pullback (ColourMap.id 1) θ.toOrderHom)
      (L'.pullback (ColourMap.id 1) θ.toOrderHom) :=
  (exists_trans_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (levelTrans (chainPlaces a') _ _)).choose_spec

/-- Composites with functors to the transformations between equal diagrams. -/
theorem comp_trans_heq {K : SSet.{u}} {B : Type*} [Bicategory B] {C D : Type*} [Category C]
    [Category D] (G : C ⥤ D) {X Y X' Y' : Diagrams K B} (hX : X = X') (hY : Y = Y')
    {F : D ⥤ (X ⟶ Y)} {F' : D ⥤ (X' ⟶ Y')} (h : F ≍ F') : G ⋙ F ≍ G ⋙ F' := by
  subst hX hY h
  rfl

/-- The restriction of the transformation that a morphism of level diagrams gives is that of its
restriction. -/
theorem levelTrans_comp_restrictFunctor :
    levelTrans (chainPlaces.{u} a) L L' ⋙
        restrictFunctor ((NDelta.overFunctor 1).map fun _ => θ) _ _ =
      LevelHom.pullbackFunctor (ColourMap.id 1) θ.toOrderHom ⋙ pullbackTrans θ L L' := by
  refine eq_of_heq ((levelTrans_comp_restrictFunctor_heq (chainPlaces a) _ L L').trans ?_)
  refine (congr_arg_heq (fun P => levelTrans P L L') (overFunctor_comp_chainPlaces θ)).trans
    ((pullbackFunctor_comp_levelTrans_heq _ _ _ L L').symm.trans ?_)
  exact comp_trans_heq _ (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (pullbackTrans_heq θ L L').symm

end Restriction

/-- A functor that is equal to that of the transformations of morphisms of level diagrams takes an
identity to an identity. -/
theorem exists_obj_eq_eqToHom {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
    {L L' A : LevelData k m (Fin (a + 1))} {X Y : Diagrams K (RexOp k)} (hX : X = levelDiagram P L)
    (hY : Y = levelDiagram P L') {F : LevelHom L L' ⥤ (X ⟶ Y)} (hF : F ≍ levelTrans P L L')
    (h : L = A) (h' : L' = A) {G : LevelHom L L'} (hG : G ≍ LevelHom.id A) :
    ∃ h, F.obj G = eqToHom h := by
  subst h hX hY hF h' hG
  exact ⟨rfl, levelTrans_id P⟩

section Morita

variable {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) {L L' : LevelData k 1 (Fin (a + 1))}

/-- Over the chains of elements of `[a']`, the transformation of a morphism that is an identity is
an identity. -/
theorem exists_pullbackTrans_obj_eq {A : LevelData k 1 (Fin (a' + 1))}
    (h : L.pullback (ColourMap.id 1) θ.toOrderHom = A)
    (h' : L'.pullback (ColourMap.id 1) θ.toOrderHom = A)
    {G : LevelHom (L.pullback (ColourMap.id 1) θ.toOrderHom)
      (L'.pullback (ColourMap.id 1) θ.toOrderHom)} (hG : G ≍ LevelHom.id A) :
    ∃ h, (pullbackTrans.{w, u} θ L L').obj G = eqToHom h :=
  exists_obj_eq_eqToHom (chainPlaces a') (restrictObj_chainPlaces θ L)
    (restrictObj_chainPlaces θ L') (pullbackTrans_heq θ L L') h h' hG

variable (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits) (h' : L'.HasCanonicalUnits)

include hL h h'

/-- Over the chains of elements of `[a']`, every modification between the transformations of two
morphisms of level diagrams is that of an icon. -/
theorem full_pullbackTrans : (pullbackTrans.{w, w + 2} θ L L').Full :=
  full_of_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (pullbackTrans_heq θ L L').symm (full_levelTrans (hL.pullback _ _) (h.pullback _ _)
      (h'.pullback _ _))

/-- Over the chains of elements of `[a']`, icons are determined by the modifications that they give.
-/
theorem faithful_pullbackTrans : (pullbackTrans.{w, w + 2} θ L L').Faithful :=
  faithful_of_heq (restrictObj_chainPlaces θ L).symm (restrictObj_chainPlaces θ L').symm
    (pullbackTrans_heq θ L L').symm (faithful_levelTrans (hL.pullback _ _) (h.pullback _ _)
      (h'.pullback _ _))

end Morita

end Supplements
