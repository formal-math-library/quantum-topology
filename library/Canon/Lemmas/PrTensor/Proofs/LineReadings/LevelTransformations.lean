/-
The transformations of diagrams that the morphisms of level diagrams give, at one colour.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.TransComposites
import Canon.Lemmas.PrTensor.Proofs.LineReadings.IdentityCells
import Canon.Lemmas.PrTensor.Proofs.LineReadings.LevelReading
import Canon.Lemmas.PrTensor.Proofs.LineReadings.OneColour
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Transformations
import Canon.Lemmas.PrTensor.Proofs.PrOp2.ChartTransformations
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelEnds

/-!
# Transformations between the diagrams of level diagrams at one colour

The diagrams of two level diagrams at one colour are written by the collages of this colour, and the
transformation of diagrams that a morphism of level diagrams gives is written by its morphism of
collages.  If the level diagrams have one colour and canonical units, these are, up to isomorphism,
all transformations that keep the indices and are equivalences at the constant chains, and their
modifications are the icons.

## Main definitions and results

* `BraidedDualizability.TensModel.levelTransIso`: the transformation of a morphism is written by its
  morphism of collages.
* `BraidedDualizability.TensModel.full_levelTrans`,
  `BraidedDualizability.TensModel.faithful_levelTrans`,
  `BraidedDualizability.TensModel.exists_levelTrans_iso`: the transformations and modifications that
  the morphisms of level diagrams with one colour and their icons give.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet InfinityCat
open ComparisonTheorems.TCPresentation (CatTrans chain chainMap chainPair chainShape chainVertex
  chain_comp valueComp valueSquare valueTrans)
open ComparisonTheorems.TCPresentation.Points (Place chainPlaces pointedColour singleColour)
open PrTensor

noncomputable section

namespace BraidedDualizability.TensModel

variable {k : Type u} [Field k]

/-- The morphisms of the collages of a subset of the colours. -/
def atColour {m : ℕ} {P : Type} [Preorder P] (L L' : LevelData k m P) (S : Fin m → Bool) :
    LevelHom L L' ⥤ CollageHom (L.collage S) (L'.collage S) where
  obj F := F.hom S
  map η := η.app S

/-! ### Images of points -/

section Moves

variable {m n a r : ℕ} {L L' : LevelData k m (Fin (a + 1))} {φ₀ : Canon.ColourMap n m}
  {f₀ : Fin (r + 1) →o Fin (a + 1)} {θ : Canon.ColourMap n n} {i : Fin (r + 1) →o Fin (r + 1)}

/-- The points of the collages of the image of a point are the images of those of the point. -/
theorem move_comp_collageAt (G : LevelHom L L') (hθ : θ = Canon.ColourMap.id n)
    (hi : i = OrderHom.id) (h : θ.comp φ₀ = φ₀) (h' : f₀.comp i = f₀) (S : Fin n → Bool) :
    LevelPoint.move G h h' ⋙ LevelPoint.collageAt (L'.pullback (levelColour φ₀) f₀) S =
      LevelPoint.collageAt (L.pullback (levelColour φ₀) f₀) S ⋙
        CollagePoint.push ((G.hom (φ₀.toFun S)).restrict f₀) := by
  subst hθ hi
  rfl

/-- The comparison is natural in the morphism of level diagrams. -/
theorem collageAt_map_moveMap {G G' : LevelHom L L'} (η : G ⟶ G')
    (hθ : θ = Canon.ColourMap.id n) (hi : i = OrderHom.id) (h : θ.comp φ₀ = φ₀)
    (h' : f₀.comp i = f₀) (S : Fin n → Bool) (x : LevelPoint (L.pullback (levelColour φ₀) f₀)) :
    (LevelPoint.collageAt _ S).map ((LevelPoint.moveMap η h h').app x) ≫
        (eqToIso (move_comp_collageAt G' hθ hi h h' S)).hom.app x =
      (eqToIso (move_comp_collageAt G hθ hi h h' S)).hom.app x ≫
        (CollagePoint.pushIcon ((CollageHom.restrictFunctor f₀).map (η.app (φ₀.toFun S)))).app
          (x.point S) := by
  subst hθ hi
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Moves

section Squares

variable {m a : ℕ} {L M O : LevelData k m (Fin (a + 1))} {p q s : Place.{u + 2} m a}

/-- The cells of a 2-cell of values are identities if those of the icon are. -/
theorem HasIdentityCells.valueComp {F : L ⟶ M} {G : M ⟶ O} {H : L ⟶ O} (c : F ≫ G ≅ H)
    (h : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ∃ h, LevelHom.Icon.cellApp c.hom S e X = CategoryTheory.eqToHom h)
    (h' : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ∃ h, LevelHom.Icon.cellApp c.inv S e X = CategoryTheory.eqToHom h)
    {v : p ⟶ q} {v' : q ⟶ s} {w : p ⟶ s} (e : v ≫ v' = w) :
    HasIdentityCells (valueComp (levelCharts k m a) c e).hom ∧
      HasIdentityCells (valueComp (levelCharts k m a) c e).inv :=
  ⟨.comp (HasIdentityCells.placeComp F G v v').1 (.comp (.map c.hom h _) (.eqToHom _)),
    .comp (.comp (.map c.inv h' _) (.eqToHom _)) (HasIdentityCells.placeComp F G v v').2⟩

/-- The squares of values of a morphism of level diagrams have identities as cells. -/
theorem HasIdentityCells.valueSquare (G : L ⟶ M) (v : p ⟶ q) :
    HasIdentityCells (valueSquare (levelCharts k m a) G v).inv :=
  .comp (HasIdentityCells.valueComp (ρ_ G) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (Category.id_comp v)).1
    (HasIdentityCells.valueComp (λ_ G) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (Category.comp_id v)).2

/-- The morphisms of points of collages that a 2-cell with identities as cells gives. -/
theorem HasIdentityCells.collageAt {f g : placeChart L p ⟶ placeChart M q} {η : f ⟶ g}
    (hη : HasIdentityCells η) (x : LevelPoint (L.pullback (levelColour p.colourMap) p.index))
    (S : Fin q.colours → Bool) : CollagePoint.HasIdentityCells ((LevelPoint.collageAt
      (M.pullback (levelColour q.colourMap) q.index) S).map (η.natTrans.app x)) :=
  ⟨fun h => hη x S h⟩

/-- The comparisons of images of points with restrictions have identities as cells. -/
theorem hasIdentityCells_pointsTrans {K : SSet.{u + 2}} (P : K ⟶ nerve (Place.{u + 2} m a))
    (G : L ⟶ M) {s t : K _⦋0⦌} (e : Edge s t)
    (x : (PrOp2.Chart.points (levelPoints P L).as).obj s)
    (S : Fin (nerveEquiv (P.app _ t)).colours → Bool) : CollagePoint.HasIdentityCells
      ((LevelPoint.collageAt (M.pullback (levelColour (nerveEquiv (P.app _ t)).colourMap)
        (nerveEquiv (P.app _ t)).index) S).map (((PrOp2.Chart.pointsTrans
          ((valueTrans (levelCharts k m a) P L M).obj G)).naturality e).hom.app x)) :=
  (HasIdentityCells.valueSquare G (nerve.homEquiv (e.map P))).collageAt x S

end Squares

/-! ### Transformations at one colour -/

section Transformations

variable {A : FinPtd.{u + 2}} (f : A ⟶ FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) {a : ℕ}

/-- The colours that are sent to the point. -/
abbrev lineColour : Fin A.card → Bool := (pointedColour f).toFun (singleColour (0 : Fin 1))

section

variable (L : LevelData k A.card (Fin (a + 1)))

/-- The comparisons with restrictions of the points of the collage of one colour have identities as
cells. -/
theorem hasIdentityCells_collageTrans {s t : (chainShape.{u + 2} a) _⦋0⦌} (e : Edge s t)
    (x : (PrOp2.Chart.points (levelPoints (linePlaces f) L).as).obj s) :
    CollagePoint.HasIdentityCells (((collageTrans f L).naturality e).hom.app x) :=
  CollagePoint.hasIdentityCells_eqToIso (collageAt_comp_map f L e) x

/-- The points of a level diagram at one colour are those of the collage of the colour. -/
theorem isEquivalence_collageTrans (s : (chainShape.{u + 2} a) _⦋0⦌) :
    ((collageTrans f L).app s).IsEquivalence :=
  (levelCells f L).isEquivalence_of_spine
    (ψ := PrOp2.Chart.valueSpines (levelCharts k A.card a) (linePlaces f) L)
    (fun s => ((levelPoints (linePlaces f) L).as.obj s).isEquivalence) (collageTrans f L)
    (fun _ => NatIso.pi' fun _ => eqToIso (collageAt_comp_numberedStep _ _ _)) s

/-- The spines of the points of the collage of one colour are the spines of the points of the level
diagram. -/
def collageTransIso : (collageTrans f L).comp (levelReading f L).trans ≅
    PrOp2.Chart.valueSpines (levelCharts k A.card a) (linePlaces f) L :=
  CellReading.ofTransIso _ _ _ _

end

variable {L L' : LevelData k A.card (Fin (a + 1))}

/-- The points of the collage of one colour of the images of points are the images of those of the
points. -/
def collageMoveApp (G : LevelHom L L') (s : (chainShape.{u + 2} a) _⦋0⦌) :
    (PrOp2.Chart.pointsTrans ((valueTrans (levelCharts k A.card a) (linePlaces f) L L').obj G)).app
        s ⋙ (collageTrans f L').app s ≅
      (collageTrans f L).app s ⋙ (PrTensor.collageTrans.obj (G.hom (lineColour f))).app s :=
  eqToIso (move_comp_collageAt G (f₀ := chain s) rfl rfl _ _ (singleColour (0 : Fin 1)))

/-- The comparisons of images of points are natural in the morphism of level diagrams. -/
theorem collageMoveApp_naturality {G G' : LevelHom L L'} (η : G ⟶ G')
    (s : (chainShape.{u + 2} a) _⦋0⦌)
    (x : (PrOp2.Chart.points (levelPoints (linePlaces f) L).as).obj s) :
    ((collageTrans f L').app s).map
        (((PrOp2.Chart.pointsFunctor.map ((valueTrans (levelCharts k A.card a) (linePlaces f) L
          L').map η)).app s).app x) ≫ (collageMoveApp f G' s).hom.app x =
      (collageMoveApp f G s).hom.app x ≫
        ((PrTensor.collageTrans.map (η.app (lineColour f))).app s).app
          (((collageTrans f L).app s).obj x) := by
  have h : ((PrOp2.Chart.pointsFunctor.map ((valueTrans (levelCharts k A.card a) (linePlaces f) L
      L').map η)).app s).app x = (LevelPoint.moveMap η _ _).app x :=
    congrArg (fun c => NatTrans.app (PrOp2.Chart.Hom₂.natTrans c) x)
      (Category.comp_id ((placeArrows L L' (𝟙 (nerveEquiv ((linePlaces f).app _ s)))).map η))
  exact (congrArg (fun u => ((collageTrans f L').app s).map u ≫ _) h).trans
    (collageAt_map_moveMap η (f₀ := chain s) (φ₀ := pointedColour f) rfl rfl _ _ _ x)

variable (L L')

/-- The images of the points of level diagrams give the images of the points of the collages of one
colour. -/
def collageMoveIso : valueTrans (levelCharts k A.card a) (linePlaces f) L L' ⋙
      PrOp2.Chart.pointsFunctor ⋙ CatTrans.postcomp (collageTrans f L') ≅
    atColour L L' (lineColour f) ⋙ PrTensor.collageTrans ⋙ CatTrans.precomp (collageTrans f L) :=
  NatIso.ofComponents (fun G => isoOfIdentityCells (collageMoveApp f G)
    (fun _ => CollagePoint.hasIdentityCells_eqToIso _)
    (fun e x => hasIdentityCells_pointsTrans (linePlaces f) G e x _)
    (hasIdentityCells_collageTrans f L')
    (fun e x => (hasIdentityCells_collageTrans f L e x).push _) fun e =>
      CollagePoint.hasIdentityCells_restrictToIso (G.hom (lineColour f)) (chainMap e)
        (chain_comp e))
    fun η => CatTrans.hom_ext fun s x => collageMoveApp_naturality f η s x

open Supplements

/-- The transformation of diagrams that a morphism of level diagrams gives, on the points of the
level diagram. -/
def levelTransPointsIso :
    (levelTrans (linePlaces f) L L' ⋙ readFunctor (levelReading f L).trans) ⋙
        CatTrans.precomp (collageTrans f L) ≅
      (atColour L L' (lineColour f) ⋙ writeFunctor (levelReading f L')) ⋙
        CatTrans.precomp (collageTrans f L) :=
  Functor.isoWhiskerLeft (levelTrans (linePlaces f) L L' ⋙ totalFunctor)
      (precompComp (collageTrans f L) (levelReading f L).trans ≪≫
        precompIso (collageTransIso f L)) ≪≫
    PrOp2.Chart.valueTransIso (levelCharts k A.card a) (linePlaces f) L L' ≪≫
    Functor.isoWhiskerLeft
      (valueTrans (levelCharts k A.card a) (linePlaces f) L L' ⋙ PrOp2.Chart.pointsFunctor)
        (postcompIso (collageTransIso f L').symm ≪≫
          (postcompComp (collageTrans f L') (levelReading f L').trans).symm) ≪≫
    Functor.isoWhiskerRight (collageMoveIso f L L') (CatTrans.postcomp (levelReading f L').trans) ≪≫
    Functor.isoWhiskerLeft (atColour L L' (lineColour f) ⋙ PrTensor.collageTrans)
      (precompPostcomp (collageTrans f L) (levelReading f L').trans)

/-- **The transformation of diagrams that a morphism of level diagrams gives is written by its
morphism of collages.** -/
def levelTransIso : levelTrans (linePlaces f) L L' ⋙ readFunctor (levelReading f L).trans ≅
    atColour L L' (lineColour f) ⋙ writeFunctor (levelReading f L') :=
  have := CatTrans.full_precomp (T := totalDiagram (levelDiagram (linePlaces f) L').as)
    (collageTrans f L) (isEquivalence_collageTrans f L)
  have := CatTrans.faithful_precomp (T := totalDiagram (levelDiagram (linePlaces f) L').as)
    (collageTrans f L) (isEquivalence_collageTrans f L)
  ((Functor.FullyFaithful.ofFullyFaithful (CatTrans.precomp (collageTrans f L))).whiskeringRight
    _).preimageIso (levelTransPointsIso f L L')

end Transformations

/-! ### Level diagrams with one colour -/

section OneColour

variable {a : ℕ}

/-- The diagram of a level diagram with one colour is written by its collage. -/
def chainReading {S : Fin 1 → Bool} (hS : singleColour 0 = S) (L : LevelData k 1 (Fin (a + 1))) :
    PointReading (L.collage S) (levelDiagram (chainPlaces.{u + 2} a) L).as :=
  hS ▸ levelReading (𝟙 (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ))) L

/-- The transformation that a morphism of level diagrams with one colour gives is written by its
morphism of collages. -/
def chainTransIso {S : Fin 1 → Bool} (hS : singleColour 0 = S)
    (L L' : LevelData k 1 (Fin (a + 1))) :
    levelTrans (chainPlaces.{u + 2} a) L L' ⋙ readFunctor (chainReading hS L).trans ≅
      atColour L L' S ⋙ writeFunctor (chainReading hS L') := by
  subst hS
  exact levelTransIso (𝟙 (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ))) L L'

/-- The only colour is the set of all colours. -/
theorem singleColour_eq_fullColour : singleColour (0 : Fin 1) = fullColour 1 :=
  funext fun _ => decide_eq_true (Subsingleton.elim _ _)

/-- The diagram of a level diagram with one colour is written by its collage. -/
def pointReading (L : LevelData k 1 (Fin (a + 1))) :
    PointReading (L.collage (fullColour 1)) (levelDiagram (chainPlaces.{u + 2} a) L).as :=
  chainReading singleColour_eq_fullColour L

/-- The transformation that a morphism of level diagrams with one colour gives is written by its
morphism of collages. -/
def pointTransIso (L L' : LevelData k 1 (Fin (a + 1))) :
    levelTrans (chainPlaces.{u + 2} a) L L' ⋙ readFunctor (pointReading L).trans ≅
      atPoint L L' ⋙ writeFunctor (pointReading L') :=
  chainTransIso singleColour_eq_fullColour L L'

variable {L L' : LevelData k 1 (Fin (a + 1))} (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits)
  (h' : L'.HasCanonicalUnits)

include hL h h'

/-- Every modification between the transformations of two morphisms of level diagrams is that of an
icon. -/
theorem full_levelTrans : (levelTrans (chainPlaces.{u + 2} a) L L').Full :=
  have := isEquivalence_atPoint hL h h'
  full_of_written _ (pointReading L).isEquivalence_spine (pointTransIso L L')

/-- The icons between morphisms of level diagrams are determined by the modifications that they
give. -/
theorem faithful_levelTrans : (levelTrans (chainPlaces.{u + 2} a) L L').Faithful :=
  have := isEquivalence_atPoint hL h h'
  faithful_of_written _ (pointTransIso L L')

/-- A transformation between the diagrams of level diagrams with one colour that keeps the indices
and is an equivalence at the constant chains is that of a morphism of level diagrams. -/
theorem exists_levelTrans_iso
    {σ : levelDiagram (chainPlaces.{u + 2} a) L ⟶ levelDiagram (chainPlaces a) L'}
    (hσ : KeepsIndices σ)
    (hi : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ G : LevelHom L L', Nonempty ((levelTrans (chainPlaces a) L L').obj G ≅ σ) := by
  have := isEquivalence_atPoint hL h h'
  obtain ⟨G, ⟨g⟩⟩ := (pointReading L).exists_writeFunctor_obj_iso (pointReading L') hσ hi
  exact exists_iso_of_written _ (pointReading L).isEquivalence_spine (pointTransIso L L')
    (keepsIndices_levelTrans _) hσ g

end OneColour

end BraidedDualizability.TensModel
