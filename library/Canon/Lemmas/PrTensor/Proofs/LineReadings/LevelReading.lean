/-
Diagrams of the points of level diagrams at one colour are written by collages.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ChainPlaces
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Lines
import Canon.Lemmas.PrTensor.Proofs.PrOp2.ChartDiagrams
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelDiagram

/-!
# The diagram of a level diagram at one colour is written by a collage

The restrictions of a level diagram to one of its colours and to the chains of its indices have
categories of points, which form a diagram of finite families of locally presentable categories.
This diagram is written by the collage of the colour.

## Main definitions

* `BraidedDualizability.TensModel.LevelPoint.collageAt`: the point of a collage.
* `BraidedDualizability.TensModel.levelReading`: the reading of the diagram.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans Diagrams chain chainMap chain_comp
  chainLength chainShape pairDiagram valuesAt)
open ComparisonTheorems.TCPresentation.Points (Place colourPlaces placeFunctor pointedColour singleColour
  smashCells val_smashCells)
open PrTensor

noncomputable section

namespace BraidedDualizability.TensModel

variable {k : Type u} [Field k]

namespace LevelPoint

variable {m n n' r r' r'' : ℕ} {P : Type} [Preorder P]

/-- The points of the collage of a subset that the points of a level diagram have. -/
@[simps]
def collageAt (L : LevelData k n P) (S : Fin n → Bool) : LevelPoint L ⥤ CollagePoint (L.collage S)
    where
  obj x := x.point S
  map f := f.app S

/-- The points of the collages of a level diagram are moved as the points of the level diagram
are. -/
theorem collageAt_comp_restrictTo {a : ℕ} (L : LevelData k m (Fin (a + 1)))
    (φ₀ : Canon.ColourMap n m) {f₀ : Fin (r + 1) →o Fin (a + 1)} {f₁ : Fin (r' + 1) →o Fin (a + 1)}
    {φ : Canon.ColourMap n n} {f f' : Fin (r' + 1) →o Fin (r + 1)} (hφ : φ = Canon.ColourMap.id n)
    (hf : f = f') (h₁ : φ.comp φ₀ = φ₀) (h₂ : f₀.comp f = f₁) (h₂' : f₀.comp f' = f₁)
    (S : Fin n → Bool) : collageAt (L.pullback (levelColour φ₀) f₀) S ⋙
        restrictTo (L.collage (φ₀.toFun S)) f' h₂' =
      move (LevelHom.id L) h₁ h₂ ⋙ collageAt (L.pullback (levelColour φ₀) f₁) S := by
  subst hφ hf h₂
  exact (congrArg (fun F => F ⋙ restrict (L.pullback (levelColour φ₀) f₀)
    (levelColour (Canon.ColourMap.id n)) f ⋙ collageAt (L.pullback (levelColour φ₀) (f₀.comp f)) S)
      (push_id (L.pullback (levelColour φ₀) f₀))).symm

end LevelPoint

section Places

variable {m a : ℕ} {p q s : Place.{u + 2} m a}

/-- Restrictions of points at places are composed strictly. -/
theorem placeMove_id_comp (L : LevelData k m (Fin (a + 1))) (u : p ⟶ q) (v : q ⟶ s) :
    placeMove (LevelHom.id L) u ⋙ placeMove (LevelHom.id L) v =
      placeMove (LevelHom.id L) (u ≫ v) := by
  induction u using Place.Hom.ind with
  | _ φ f e α hα =>
  induction v using Place.Hom.ind with
  | _ φ' f' e' α' hα' =>
  exact congrArg (fun G => placeMove (q := ⟨_, _, _, φ.comp p.colourMap, p.index.comp f, e⟩)
    (LevelHom.id L) ⟨φ, f, α, hα, rfl, rfl⟩ ⋙ G ⋙ LevelPoint.restrict
      (L.pullback (levelColour (φ.comp p.colourMap)) (p.index.comp f)) (levelColour φ') f')
        (LevelPoint.push_id (L.pullback (levelColour (φ.comp p.colourMap)) (p.index.comp f)))

/-- The 1-cells of a level diagram at places are composed strictly. -/
theorem placeArrows_id_comp (L : LevelData k m (Fin (a + 1))) (u : p ⟶ q) (v : q ⟶ s) :
    (placeArrows L L u).obj (𝟙 L) ≫ (placeArrows L L v).obj (𝟙 L) =
      (placeArrows L L (u ≫ v)).obj (𝟙 L) :=
  PrOp2.Chart.hom_ext rfl (placeMove_id_comp L u v)

/-- The 2-cells of the charts of a level diagram are equalities. -/
theorem exists_levelPoints_comp_eq {K : SSet.{u + 2}} (P : K ⟶ nerve (Place.{u + 2} m a))
    (L : LevelData k m (Fin (a + 1))) {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (T : Edge.CompStruct e f g) : ∃ p, (levelPoints P L).as.comp T = eqToIso p := by
  have h : (levelPoints P L).as.map e ≫ (levelPoints P L).as.map f =
      (levelPoints P L).as.map g :=
    (placeArrows_id_comp L _ _).trans
      (congrArg (fun u => (placeArrows L L u).obj (𝟙 L)) (nerve.homEquiv_comp (T.map P)))
  refine ⟨h, Iso.ext (HasIdentityCells.unique ?_ (.eqToHom h))⟩
  refine .comp (HasIdentityCells.placeComp _ _ _ _).1 (.comp ?_ (.eqToHom _))
  exact .map (λ_ (𝟙 L)).hom (fun _ _ _ _ _ => ⟨rfl, rfl⟩) _

end Places

/-! ### The cells of one colour over steps -/

section Steps

/-- The cells of one colour over a step of the points of a level diagram. -/
def stepAt {n r : ℕ} (L : LevelData k n (Fin (r + 1))) (p : Fin n × Fin r) :
    LevelPoint L ⥤ (stepCode L p).Obj where
  obj x := x.cell (singleColour p.1) (Fin.castSucc_lt_succ (i := p.2)).le
  map f := (f.app (singleColour p.1)).app _ _ (Fin.castSucc_lt_succ (i := p.2)).le

variable {r N : ℕ} (L : LevelData k 1 (Fin (r + 1))) (e : Fin N ≃ Fin 1 × Fin r) {c : Fin N}
  {b : Fin r} (h : ((0 : Fin 1), b) = e c)

/-- The cells of a level diagram with one colour over a step, for the number of this step. -/
def numberedStep : (L.collage (singleColour 0)).Cell b.castSucc b.succ Fin.castSucc_lt_succ.le ⥤
    (stepCode L (e c)).Obj :=
  h ▸ 𝟭 _

/-- The identification of the cells is an equivalence. -/
theorem isEquivalence_numberedStep : (numberedStep L e h).IsEquivalence := by
  unfold numberedStep
  generalize e c = x at h
  subst h
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- The identification of the cells is cocontinuous and linear. -/
theorem isCocontinuousLinear_numberedStep :
    IsCocontinuousLinear k (numberedStep L e h) := by
  unfold numberedStep
  generalize e c = x at h
  subst h
  exact isCocontinuousLinear_id k

/-- The cells of the point of the collage are those of the spine. -/
theorem collageAt_comp_numberedStep : LevelPoint.collageAt L (singleColour 0) ⋙
    CollagePoint.cellFunctor _ _ _ _ ⋙ numberedStep L e h =
      LevelPoint.spine L e ⋙ Pi.eval _ c := by
  change _ = stepAt L (e c)
  unfold numberedStep
  generalize e c = x at h
  subst h
  rfl

end Steps

/-! ### The reading -/

variable {A : FinPtd.{u + 2}} (f : A ⟶ FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) {a : ℕ}
  (L : LevelData k A.card (Fin (a + 1)))

/-- The places of the level diagram at one colour. -/
abbrev linePlaces : chainShape.{u + 2} a ⟶ nerve (Place.{u + 2} A.card a) :=
  colourPlaces f fun _ => ⦋a⦌

/-- The restriction of a level diagram to one colour and to a chain. -/
abbrev levelAt (s : (chainShape.{u + 2} a) _⦋0⦌) : LevelData k 1 (Fin (chainLength s + 1)) :=
  L.pullback (levelColour (pointedColour f)) (chain s)

/-- The collage of one colour of a level diagram. -/
abbrev collageOf : Collage k (Fin (a + 1)) :=
  L.collage ((pointedColour f).toFun (singleColour (0 : Fin 1)))

/-- The members of the diagram of a level diagram at one colour are the categories of cells of the
collage. -/
def levelCells : CellReading (collageOf f L) (levelDiagram (linePlaces f) L).as where
  size_eq _ := (Nat.one_mul _).trans (Fin.prod_univ_one _)
  cell s i := numberedStep (levelAt f L s)
    (smashCells (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) _) (c := i)
    (Prod.ext (Subsingleton.elim _ _) (Fin.ext (val_smashCells
      (A := FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) rfl _ i).symm))
  isCocontinuousLinear_cell _ _ := isCocontinuousLinear_numberedStep _ _ _
  isEquivalence_cell _ _ := isEquivalence_numberedStep _ _ _

/-- The morphism of places of an edge. -/
abbrev edgePlace {s s' : (chainShape.{u + 2} a) _⦋0⦌} (e : Edge s s') :=
  nerve.homEquiv (e.map (linePlaces f (a := a)))

/-- The restriction of colours and indices of an edge. -/
theorem edgePlace_eq {s s' : (chainShape.{u + 2} a) _⦋0⦌} (e : Edge s s') :
    (edgePlace f e).colourMap = Canon.ColourMap.id 1 ∧ (edgePlace f e).index = chainMap e := by
  have h := ComparisonTheorems.TCPresentation.Points.placeHom_nerveMap
    (CategoryTheory.Prod.sectR (Under.mk f) _ ⋙ placeFunctor A fun _ => ⦋a⦌) e
  exact ⟨congrArg (fun u => Place.Hom.colourMap u) h, congrArg (fun u => Place.Hom.index u) h⟩

/-- The points of the collage of one colour are restricted as the points of the level diagram
are. -/
theorem collageAt_comp_map {s s' : (chainShape.{u + 2} a) _⦋0⦌} (e : Edge s s') :
    LevelPoint.collageAt (levelAt f L s) (singleColour 0) ⋙ (pointDiagram (collageOf f L)).map e =
      (PrOp2.Chart.points (levelPoints (linePlaces f) L).as).map e ⋙
        LevelPoint.collageAt (levelAt f L s') (singleColour 0) :=
  LevelPoint.collageAt_comp_restrictTo L (pointedColour f) (φ := (edgePlace f e).colourMap)
    (f := (edgePlace f e).index) (edgePlace_eq f e).1 (edgePlace_eq f e).2
    (edgePlace f e).comp_colourMap (edgePlace f e).comp_index (chain_comp e) _

/-- The points of the collage of one colour that the points of a level diagram have. -/
def collageTrans : CatTrans (PrOp2.Chart.points (levelPoints (linePlaces f) L).as)
    (pointDiagram (collageOf f L)) :=
  .ofEq (fun s => LevelPoint.collageAt (levelAt f L s) (singleColour 0)) (collageAt_comp_map f L)
    (fun T => PrOp2.Chart.points_comp_eq_eqToIso (exists_levelPoints_comp_eq _ L T))
    fun _ => ⟨_, rfl⟩

/-- **The diagram of a level diagram at one colour is written by the collage of this colour.** -/
def levelReading : PointReading (collageOf f L) (levelDiagram (linePlaces f) L).as :=
  (levelCells f L).ofTrans
    (ψ := PrOp2.Chart.spineTrans (levelCharts k A.card a)
      (pairDiagram (Diagrams.const _ L).as (linePlaces f)))
    (fun s => ((levelPoints (linePlaces f) L).as.obj s).isEquivalence) (collageTrans f L) fun _ =>
      NatIso.pi' fun _ => eqToIso (collageAt_comp_numberedStep _ _ _)

end BraidedDualizability.TensModel
