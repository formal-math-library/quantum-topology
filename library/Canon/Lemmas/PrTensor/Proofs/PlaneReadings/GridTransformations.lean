/-
Transformations between the diagrams of the grids of one colour are morphisms of planes.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.TransComposites
import Canon.Lemmas.PrTensor.Proofs.GridReadings.OneColour
import Canon.Lemmas.PrTensor.Proofs.PlaneReadings.Transformations
import Canon.Lemmas.PrTensor.Proofs.PrOp2.ChartTransformations

/-!
# Transformations between the families of categories of grids

A map of finite sets to one colour and a grid give a diagram of finite families of locally
presentable categories, which is read by the plane of the grid at this colour
(`PrTensor.planeReading`).  A morphism of grids gives a transformation between these diagrams and a
morphism between the planes.

## Main results

* `PrTensor.nonempty_gridTransIso`: this transformation is written by this morphism of planes,
  naturally in the morphism of grids.
* `PrTensor.nonempty_iso_of_points`: functors to transformations of diagrams of families can be read
  through equivalent diagrams of categories.
-/

universe v u v₁ u₁ w₁ v₂ u₂ w₂ v₃ u₃

noncomputable section

open CategoryTheory Bicategory Simplicial SSet InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans valueComp valueSquare valueTrans)
open ComparisonTheorems.TCPresentation.Points (pointedColour singleColour)
open BraidedDualizability.BrTensModel

namespace ComparisonTheorems.TCPresentation

section Strict

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Strict B] {C : Type u}
  [Category.{0} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictPseudofunctor (B × LocallyDiscrete C) D)

/-- The 2-cells of the values of composites under a strict functor are equalities. -/
theorem exists_valueComp_eq {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {c : f ≫ g ≅ h}
    (hc : ∃ p, c = eqToIso p) {p q r : C} {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} (e : u ≫ v = w) :
    ∃ p, valueComp Φ.toStrictlyUnitaryPseudofunctor c e = eqToIso p := by
  obtain ⟨rfl, rfl⟩ := hc
  subst e
  exact ⟨_, (congrArg₂ (fun a b => Iso.symm a ≪≫ b) (Φ.mapComp_eq_eqToIso _ _)
    (Iso.ext (Φ.map₂_id _))).trans (eqToIso_trans (Φ.map_comp _ _).symm rfl)⟩

/-- The squares of the values of the 1-cells under a strict functor are equalities. -/
theorem exists_valueSquare_eq {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q) :
    ∃ p, valueSquare Φ.toStrictlyUnitaryPseudofunctor f u = eqToIso p := by
  obtain ⟨h₁, e₁⟩ := exists_valueComp_eq Φ ⟨_, Strict.leftUnitor_eqToIso f⟩ (Category.comp_id u)
  obtain ⟨h₂, e₂⟩ := exists_valueComp_eq Φ ⟨_, Strict.rightUnitor_eqToIso f⟩ (Category.id_comp u)
  exact ⟨h₁.trans h₂.symm, (congrArg₂ (fun a b => a ≪≫ Iso.symm b) e₁ e₂).trans
    (eqToIso_trans h₁ h₂.symm)⟩

end Strict

namespace CatTrans

variable {K : SSet.{u}} {A : CatDiagram.{u, v₁, u₁} K} {A' : CatDiagram.{u, v₂, u₂} K}
  {T : CatDiagram.{u, v₃, u₃} K}

/-- Composites of transformations whose isomorphisms are equalities. -/
theorem exists_compNaturality_eq {σ : CatTrans A A'} {τ : CatTrans A' T} {x y : K _⦋0⦌}
    {e : Edge x y} (hσ : ∃ p, σ.naturality e = eqToIso p) (hτ : ∃ p, τ.naturality e = eqToIso p) :
    ∃ p, σ.compNaturality τ e = eqToIso p := by
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨q, hq⟩ := hτ
  refine ⟨(congrArg (σ.app x ⋙ ·) q).trans (congrArg (· ⋙ τ.app y) p),
    Iso.ext (NatTrans.ext (funext fun a => ?_))⟩
  simp [hp, hq, eqToHom_app, eqToHom_map]

/-- Two functors to the transformations of diagrams of categories are isomorphic if they have the
same functors and transformations and all isomorphisms at the edges are equalities. -/
theorem nonempty_iso_of_heq {C : Type*} [Category C] {F G : C ⥤ CatTrans A T}
    (h : ∀ c s, (F.obj c).app s = (G.obj c).app s)
    (hF : ∀ c {s t : K _⦋0⦌} (e : Edge s t), ∃ p, (F.obj c).naturality e = eqToIso p)
    (hG : ∀ c {s t : K _⦋0⦌} (e : Edge s t), ∃ p, (G.obj c).naturality e = eqToIso p)
    (h' : ∀ {c d : C} (u : c ⟶ d) s, (F.map u).app s ≍ (G.map u).app s) : Nonempty (F ≅ G) := by
  refine ⟨NatIso.ofComponents (fun c => CatTrans.isoMk (fun s => eqToIso (h c s)) fun e a => ?_)
    fun {c d} u => CatTrans.hom_ext fun s x => ?_⟩
  · obtain ⟨p, hp⟩ := hF c e
    obtain ⟨q, hq⟩ := hG c e
    simp [hp, hq, eqToHom_app, eqToHom_map]
  · have key {a b a' b' : A.obj s ⥤ T.obj s} (e : a = a') (e' : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
        (H : f ≍ g) : f.app x ≫ (eqToIso e').hom.app x = (eqToIso e).hom.app x ≫ g.app x := by
      subst e e' H
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact key (h c s) (h d s) (h' u s)

end CatTrans

end ComparisonTheorems.TCPresentation

/-- Let functors to transformations of diagrams of families be read through equivalent diagrams of
categories.  A functor that is read by a functor of transformations of one of these is read by that
of the other one. -/
theorem PrTensor.nonempty_iso_of_points {k : Type u} [Field k] {K : SSet.{u + 2}} {C D E : Type*}
    [Category C] [Category D] [Category E]
    {X Y : ComparisonTheorems.TCPresentation.Diagrams K (PrOp2.{u} k)}
    {P Q A B : CatDiagram.{u + 2, u, u + 1} K}
    {F : C ⥤ (X ⟶ Y)} {V : C ⥤ D} {G : D ⥤ CatTrans P Q} {V' : C ⥤ E} {W : E ⥤ CatTrans A B}
    {σ : CatTrans P (totalDiagram X.as)} {σ' : CatTrans Q (totalDiagram Y.as)}
    {τ : CatTrans P A} {τ' : CatTrans Q B} {ρ : CatTrans A (totalDiagram X.as)}
    {ρ' : CatTrans B (totalDiagram Y.as)} (hτ : ∀ s, (τ.app s).IsEquivalence) (e : τ.comp ρ ≅ σ)
    (e' : τ'.comp ρ' ≅ σ') (i : F ⋙ readFunctor σ ≅ V ⋙ G ⋙ CatTrans.postcomp σ')
    (j : V ⋙ G ⋙ CatTrans.postcomp τ' ≅ V' ⋙ W ⋙ CatTrans.precomp τ) :
    Nonempty (F ⋙ readFunctor ρ ≅ V' ⋙ W ⋙ CatTrans.postcomp ρ') := by
  have := CatTrans.full_precomp (T := totalDiagram Y.as) τ hτ
  have := CatTrans.faithful_precomp (T := totalDiagram Y.as) τ hτ
  refine ⟨((Functor.FullyFaithful.ofFullyFaithful (CatTrans.precomp τ)).whiskeringRight
    _).preimageIso ?_⟩
  exact Functor.isoWhiskerLeft (F ⋙ totalFunctor) (Supplements.precompComp τ ρ ≪≫
      Supplements.precompIso e) ≪≫ i ≪≫
    Functor.isoWhiskerLeft (V ⋙ G) (Supplements.postcompIso e'.symm ≪≫
      (Supplements.postcompComp τ' ρ').symm) ≪≫
    Functor.isoWhiskerRight j (CatTrans.postcomp ρ') ≪≫
    Functor.isoWhiskerLeft (V' ⋙ W) (Supplements.precompPostcomp τ ρ')

namespace BraidedDualizability.BrTensModel.GridPlace

variable {k : Type u} [Field k] {m a b : ℕ} {L M : GridData k m (Fin (a + 1)) (Fin (b + 1))}
  (p : GridPlace.{v} m a b) (S : Fin p.colours → Bool)

/-- The points of the planes of the image of a point are the images of those of the point. -/
theorem move_comp_planeAt (G : GridHom L M) :
    move G (𝟙 p) ⋙ GridPoint.planeAt (M.pullback p.colourMap p.row p.col) S =
      GridPoint.planeAt (L.pullback p.colourMap p.row p.col) S ⋙
        PlanePoint.push ((G.hom (p.colourMap.toFun S)).restrict p.row p.col) :=
  rfl

/-- The transformation of an icon is that of its icon of planes. -/
theorem whiskerRight_moveMap_heq {G G' : GridHom L M} (η : G ⟶ G') :
    Functor.whiskerRight (moveMap η (𝟙 p))
        (GridPoint.planeAt (M.pullback p.colourMap p.row p.col) S) ≍
      Functor.whiskerLeft (GridPoint.planeAt (L.pullback p.colourMap p.row p.col) S)
        (PlanePoint.pushIcon ((PlaneHom.restrictFunctor p.row p.col).map
          (η.app (p.colourMap.toFun S)))) :=
  HEq.rfl

end BraidedDualizability.BrTensModel.GridPlace

/-- The transformations of the values of a strict functor in the charts are strict. -/
theorem PrTensor.PrOp2.Chart.exists_naturality_pointsTrans_eq {k : Type u} [Field k]
    {K : SSet.{u + 2}} {B : Type u₁} [Bicategory.{w₁, v₁} B] [Strict B] {C : Type (u + 2)}
    [Category.{0} C] (Φ : StrictPseudofunctor (B × LocallyDiscrete C) (Chart.{u} k))
    (P : K ⟶ nerve C) {x y : B} (f : x ⟶ y) {s t : K _⦋0⦌} (e : Edge s t) :
    ∃ p, (pointsTrans ((valueTrans Φ.toStrictlyUnitaryPseudofunctor P x y).obj f)).naturality e =
      eqToIso p := by
  obtain ⟨p, hp⟩ := ComparisonTheorems.TCPresentation.exists_valueSquare_eq Φ f
    (nerve.homEquiv (e.map P))
  exact ⟨congrArg Hom.functor p.symm, (congrArg (fun i => (functorIso i).symm) hp).trans
    (congrArg Iso.symm (functorIso_eqToIso p))⟩

namespace PrTensor

variable {k : Type u} [Field k]

section

variable {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

/-- The images of points under a morphism of planes are restricted strictly. -/
theorem exists_restrictGridIso_eq (F : PlaneHom A B) {r q r' q' : ℕ} {x : Fin (r + 1) →o P}
    {y : Fin (q + 1) →o Q} {x' : Fin (r' + 1) →o P} {y' : Fin (q' + 1) →o Q}
    (t : Fin (r' + 1) →o Fin (r + 1)) (s : Fin (q' + 1) →o Fin (q + 1)) (h : x.comp t = x')
    (g : y.comp s = y') : ∃ p, restrictGridIso ((PlaneTrans.ofHom A B).obj F) t s h g =
      eqToIso p := by
  subst h g
  exact ⟨rfl, Iso.ext (NatTrans.ext (funext fun _ => PlanePoint.hom_ext fun _ _ _ _ _ _ => rfl))⟩

end

variable {I : Fin 2 → SimplexCategory}

/-- The images of points under a morphism of planes are restricted strictly. -/
theorem exists_naturality_planeHomTrans_eq {A B : PlaneData k (I 0) (I 1)} (F : PlaneHom A B)
    {s t : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s t) :
    ∃ p, (planeHomTrans.obj F).naturality e = eqToIso p :=
  exists_restrictGridIso_eq F (gridMap e 0) (gridMap e 1) (gridChain_comp e 0) (gridChain_comp e 1)

variable {A : FinPtd.{u + 2}} (f : A ⟶ FinPtd.ofGamma.{u + 2}.obj (1 : ℕ))
  {L L' : GridData k A.card (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1))}

variable (L L') in
/-- The morphisms of the planes of one colour. -/
def atColour : GridHom L L' ⥤ PlaneHom (planeOf f L) (planeOf f L') where
  obj F := F.hom _
  map η := η.app _

/-- The images of the points of a grid give the images of the points of the plane of one colour. -/
theorem planeMoveApp (G : GridHom L L') (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    (PrOp2.Chart.pointsTrans ((valueTrans (GridPlace.chartFunctor k A.card (I 0).len
        (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L L').obj G)).app s ⋙
          (planeTrans f L').app s =
      (planeTrans f L).app s ⋙ (planeHomTrans.obj ((atColour f L L').obj G)).app s :=
  GridPlace.move_comp_planeAt (nerveEquiv ((colourPlaces f I).app _ s)) (singleColour (0 : Fin 1)) G

/-- The restrictions of the points of the plane of one colour are strict. -/
theorem exists_naturality_planeTrans_eq {s t : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s t) :
    ∃ p, (planeTrans f L).naturality e = eqToIso p :=
  ⟨planeAt_comp_map f L e, rfl⟩

set_option maxHeartbeats 400000 in
/-- The comparisons are natural in the morphism of grids. -/
theorem planeMoveApp_heq {G G' : GridHom L L'} (η : G ⟶ G') (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    Functor.whiskerRight ((PrOp2.Chart.pointsFunctor.map ((valueTrans (GridPlace.chartFunctor k
        A.card (I 0).len (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L L').map
          η)).app s) ((planeTrans f L').app s) ≍
      Functor.whiskerLeft ((planeTrans f L).app s)
        ((planeHomTrans.map ((atColour f L L').map η)).app s) :=
  GridPlace.whiskerRight_moveMap_heq (nerveEquiv ((colourPlaces f I).app _ s))
    (singleColour (0 : Fin 1)) η

variable (L L') in
/-- The images of the points of grids give the images of the points of the planes of one colour. -/
theorem nonempty_planeMoveIso :
    Nonempty (valueTrans (GridPlace.chartFunctor k A.card (I 0).len
        (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L L' ⋙
          PrOp2.Chart.pointsFunctor ⋙ CatTrans.postcomp (planeTrans f L') ≅
      atColour f L L' ⋙ planeHomTrans ⋙ CatTrans.precomp (planeTrans f L)) := by
  refine CatTrans.nonempty_iso_of_heq (fun G s => ?_) (fun G {s t} e => ?_) (fun G {s t} e => ?_)
    fun {G G'} η s => ?_
  · exact planeMoveApp f G s
  · exact CatTrans.exists_compNaturality_eq (PrOp2.Chart.exists_naturality_pointsTrans_eq
      (GridPlace.chartFunctor k A.card (I 0).len (I 1).len) (colourPlaces f I) G e)
        (exists_naturality_planeTrans_eq f e)
  · exact CatTrans.exists_compNaturality_eq (exists_naturality_planeTrans_eq f e)
      (exists_naturality_planeHomTrans_eq ((atColour f L L').obj G) e)
  · exact planeMoveApp_heq f η s

namespace BoxReading

variable {A : PlaneData k (I 0) (I 1)} {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
  (ρ : BoxReading A X) {P : CatDiagram.{u + 2, v₁, u₁} (NDelta.over.{u + 2} I)}
  {ψ : CatTrans P (totalDiagram X)} (hψ : ∀ s, (ψ.app s).IsEquivalence)
  (R : CatTrans P (gridDiagram A)) (κ : ∀ s, R.app s ⋙ ρ.spine s ≅ ψ.app s)

include hψ κ in
/-- Functors to points whose composites with the spines are equivalences are equivalences. -/
theorem isEquivalence_of_spine (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (R.app s).IsEquivalence :=
  have := ρ.isEquivalence_spine s
  have := hψ s
  have := Functor.isEquivalence_of_iso (κ s).symm
  Functor.isEquivalence_of_comp_right _ (ρ.spine s)

/-- The composite with the spines that a transformation gives is this transformation. -/
def ofTransIso : R.comp (ρ.ofTrans hψ R κ).trans ≅ ψ :=
  have := ρ.isEquivalence_of_spine hψ R κ
  R.compDescendIso ψ ρ.spine κ

end BoxReading

variable (L) in
/-- The spines of the points of the plane of one colour are those of the points of the grid. -/
theorem nonempty_planeTrans_comp_iso : Nonempty ((planeTrans f L).comp (planeReading f L).trans ≅
    PrOp2.Chart.valueSpines (GridPlace.chartFunctor k A.card (I 0).len
      (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L) :=
  ⟨BoxReading.ofTransIso (boxReading f L) _ (planeTrans f L) _⟩

variable (L L') in
/-- The transformations of the families of categories of grids are written by the morphisms of the
planes of one colour. -/
theorem nonempty_gridTransIso :
    Nonempty (valueTrans (gridFamilies k A.card (I 0).len (I 1).len) (colourPlaces f I) L L' ⋙
        readFunctor (planeReading f L).trans ≅
      atColour f L L' ⋙ PlaneReading.writeFunctor (planeReading f L')) := by
  obtain ⟨j⟩ := nonempty_planeMoveIso f L L'
  refine nonempty_iso_of_points
    (F := valueTrans (gridFamilies k A.card (I 0).len (I 1).len) (colourPlaces f I) L L')
    (V := valueTrans (GridPlace.chartFunctor k A.card (I 0).len
      (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L L')
    (G := PrOp2.Chart.pointsFunctor) (V' := atColour f L L') (W := planeHomTrans)
    (τ := planeTrans f L) (τ' := planeTrans f L')
    (ρ := (planeReading f L).trans) (ρ' := (planeReading f L').trans)
    (σ := PrOp2.Chart.valueSpines (GridPlace.chartFunctor k A.card (I 0).len
      (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L)
    (σ' := PrOp2.Chart.valueSpines (GridPlace.chartFunctor k A.card (I 0).len
      (I 1).len).toStrictlyUnitaryPseudofunctor (colourPlaces f I) L') ?_ ?_ ?_ ?_ ?_
  · exact fun s => GridPoint.isEquivalence_planeAt (gridAt f L s) (decide_eq_true rfl)
  · exact (nonempty_planeTrans_comp_iso f L).some
  · exact (nonempty_planeTrans_comp_iso f L').some
  · exact PrOp2.Chart.valueTransIso _ _ _ _
  · exact j

end PrTensor
