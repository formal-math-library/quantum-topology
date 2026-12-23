import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsBindingPaths
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Partitions
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.ChiralHomology
import Mathlib.CategoryTheory.Category.ULift

/-!
# The infinity-categories of lifts of a family of objects

A section of a diagram `F` of quasicategories gives a diagram in its relative nerve.  Over a map
from the relative nerve to an infinity-category `V`, a coCartesian fibration `w : W ⟶ V` attaches to
each value of the section the infinity-category of its lifts.  A simplicial object in the index
category is sent to a simplicial infinity-category, which may be a rigid monoidal one.  We prove
that pushes and products of rigid ones are rigid when `w` has generated lifts.

## Main definitions

* `Supplements.moveSection`: a section restricted along a functor and pushed forward.
* `Supplements.carrier`: the infinity-categories of lifts.
* `Supplements.HasRigidRow`: those along a simplicial object form a rigid monoidal
  infinity-category.

## Main results

* `Supplements.HasRigidRow.move`
* `Supplements.HasRigidRow.of_move`
* `Supplements.HasRigidRow.of_isPartition`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat
open Canon (NerveSection relativeNerve SegalGamma)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

attribute [local instance] uliftCategory

section Sections

variable {D D' I : Type} [SmallCategory D] [SmallCategory D'] [SmallCategory I]
  {G : D ⥤ I} {G' : D' ⥤ I} {F : I ⥤ SSet.{u}}

/-- A section over the nerve of a category, restricted along a functor and pushed along a natural
map of the indices. -/
def moveSection (s : NerveSection (nerveMap G) F) (Φ : D' ⥤ D) (θ : Φ ⋙ G ⟶ G') :
    NerveSection (nerveMap G') F :=
  NerveSection.ofComp (q := 𝟙 _) (G₀ := G') (F := F)
    ((NerveSection.toComp (q := 𝟙 _) (G₀ := Φ ⋙ G) (F := F) (s.pullback (nerveMap Φ))).push
      (Functor.whiskerRight θ F))

/-- All pushes of the values of a section. -/
def allMoves (s : NerveSection (nerveMap G) F) :
    NerveSection (nerveMap (Comma.snd G (𝟭 I) ⋙ 𝟭 I)) F :=
  moveSection s (Comma.fst G (𝟭 I)) (Comma.natTrans G (𝟭 I))

/-- The indices of given pushes. -/
def toMoves (Φ : D' ⥤ D) (θ : Φ ⋙ G ⟶ G') : D' ⥤ Comma G (𝟭 I) where
  obj d := { left := Φ.obj d, right := G'.obj d, hom := θ.app d }
  map f := { left := Φ.map f, right := G'.map f, w := θ.naturality f }

/-- Not pushing at all is among the pushes. -/
theorem allMoves_pullback_id (s : NerveSection (nerveMap G) F) (Φ : D' ⥤ D) :
    (allMoves s).pullback (nerveMap (toMoves Φ (𝟙 _))) = s.pullback (nerveMap Φ) :=
  NerveSection.ext (funext fun m => funext fun _ =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _)

/-- The arrow from the values to the pushed values. -/
def moveArrow {Φ : D' ⥤ D} (θ : Φ ⋙ G ⟶ G') : toMoves Φ (𝟙 _) ⟶ toMoves Φ θ where
  app d := { left := 𝟙 _, right := θ.app d, w := by simp [toMoves] }
  naturality d d' f := by
    ext
    · simp [toMoves]
    · exact θ.naturality f

/-- Different pushes of the same value are joined by an equivalence. -/
theorem isEquivalenceEdge_allMoves (s : NerveSection (nerveMap G) F) {d : D} {c c' : I}
    {g : G.obj d ⟶ c} {g' : G.obj d ⟶ c'} (r : c ⟶ c') (hr : g ≫ r = g') :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((allMoves s).arrowValue
      ({ left := 𝟙 d, right := r, w := by simp [hr] } :
        ({ left := d, right := c, hom := g } : Comma G (𝟭 I)) ⟶
          { left := d, right := c', hom := g' }))) := by
  let a : ({ left := d, right := c, hom := g } : Comma G (𝟭 I)) ⟶
    { left := d, right := c', hom := g' } := { left := 𝟙 d, right := r, w := by simp [hr] }
  have e : ComposableArrows.mk₁ (𝟙 d) = ComposableArrows.mk₁ a ⋙ Comma.fst G (𝟭 I) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : ∀ y : ComposableArrows D 1, ComposableArrows.mk₁ (𝟙 d) = y →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) y)) := by
    rintro _ rfl
    exact s.isEquivalenceEdge_arrowValue_id _
  exact SSet.isEquivalenceEdge_mk'_app (key _ e) (F.map g')

/-- The values are sent to the pushed values by equivalences. -/
theorem isEquivalenceEdge_moveArrow (s : NerveSection (nerveMap G) F) {Φ : D' ⥤ D}
    (θ : Φ ⋙ G ⟶ G') (d : D') :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((allMoves s).arrowValue ((moveArrow θ).app d))) :=
  isEquivalenceEdge_allMoves s (g := 𝟙 _) (θ.app d) (Category.id_comp _)

/-- The nerve of a lifted category. -/
def liftNerve (D : Type) [SmallCategory D] :
    nerve (ULift.{u} D) ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve D) where
  app _ := ↾fun x => ⟨x ⋙ ULift.downFunctor⟩

/-- A section, as a diagram in the relative nerve. -/
def sectionDiagram (s : NerveSection (nerveMap G) F) : nerve (ULift.{u} D) ⟶ relativeNerve F :=
  liftNerve D ≫ (Canon.RelativeNerve.sectionEquiv s).1

/-- The edge of the relative nerve that an arrow of the index category gives. -/
abbrev sectionEdge (s : NerveSection (nerveMap G) F) {d d' : D} (f : d ⟶ d') :=
  (nerve.edgeMk (ULift.upFunctor.{0, 0, u}.map f)).map (sectionDiagram s)

variable {V W : SSet.{u}} (h : relativeNerve F ⟶ V) (w : W ⟶ V)

/-- The infinity-categories of the lifts of the values of a section. -/
def carrier (s : NerveSection (nerveMap G) F) : D ⥤ SSet.{u} :=
  ULift.upFunctor ⋙ liftDiagram w (sectionDiagram s ≫ h)

/-- The lifts of the values along a simplicial object form a rigid monoidal infinity-category. -/
def HasRigidRow (s : NerveSection (nerveMap G) F) (R : SimplexCategoryᵒᵖ ⥤ D) : Prop :=
  IsRigid (R ⋙ carrier h w s)

variable {h w} (hw : IsCoCartesianFibration w)

include hw in
/-- The lifts form infinity-categories. -/
theorem quasicategory_carrier (s : NerveSection (nerveMap G) F) (d : D) :
    Quasicategory ((carrier h w s).obj d) :=
  quasicategory_liftDiagram hw _ _

/-- The object of `W` that a lift of a value is. -/
def carrierPoint (s : NerveSection (nerveMap G) F) {d : D} (y : ((carrier h w s).obj d) _⦋0⦌) :
    W _⦋0⦌ :=
  ((liftFibre w (sectionDiagram s ≫ h) (ULift.upFunctor.{0, 0, u}.obj d)).app _ y).1

/-- A lift lies over the value. -/
theorem app_carrierPoint (s : NerveSection (nerveMap G) F) {d d' : D} (f : d ⟶ d')
    (y : ((carrier h w s).obj d') _⦋0⦌) :
    w.app _ (carrierPoint s y) = h.app _ ((relativeNerve F).δ 0 (sectionEdge s f).edge) :=
  ((vertex_mem_fibre_iff w _ _).1 ((liftFibre w (sectionDiagram s ≫ h)
    (ULift.upFunctor.{0, 0, u}.obj d')).app _ y).2).trans
      (congrArg (h.app _) (sectionEdge s f).tgt_eq.symm)

include hw in
/-- The targets of coCartesian edges are values of the maps of lifts. -/
theorem isValue_carrier_map (s : NerveSection (nerveMap G) F) {d d' : D} {f : d ⟶ d'}
    {y : ((carrier h w s).obj d') _⦋0⦌} {ε : W _⦋1⦌} (hε : IsCoCartesianEdge w ε)
    (hwε : w.app _ ε = h.app _ (sectionEdge s f).edge) (hε₀ : W.δ 0 ε = carrierPoint s y) :
    IsValue ((carrier h w s).map f) y := by
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hw
    ((nerve.edgeMk (ULift.upFunctor.{0, 0, u}.map f)).map (sectionDiagram s ≫ h))
  exact (isValue_liftDiagram_map_iff hw (sectionDiagram s ≫ h) (ULift.upFunctor.{0, 0, u}.map f)
    hT y).2 (isValue_of_isCoCartesianEdge hw hT hε hwε hε₀)

/-- The lifts of the values of a section and of its restriction along a functor. -/
def restrictCarrier (s : NerveSection (nerveMap G) F) (Φ : D' ⥤ D) :
    Φ ⋙ carrier h w s ⟶
      carrier h w (show NerveSection (nerveMap (Φ ⋙ G)) F from s.pullback (nerveMap Φ)) :=
  Functor.whiskerLeft ULift.upFunctor (restrictLiftDiagram hw (sectionDiagram s ≫ h)
    (ULift.downFunctor ⋙ Φ ⋙ ULift.upFunctor))

include hw in
/-- Restriction along a functor does not change the rows. -/
theorem hasRigidRow_pullback_iff (s : NerveSection (nerveMap G) F) (Φ : D' ⥤ D)
    (R : SimplexCategoryᵒᵖ ⥤ D') :
    HasRigidRow h w (show NerveSection (nerveMap (Φ ⋙ G)) F from s.pullback (nerveMap Φ)) R ↔
      HasRigidRow h w s (R ⋙ Φ) :=
  (isRigid_iff (Functor.whiskerLeft R (restrictCarrier hw s Φ))
    (fun _ => quasicategory_carrier hw _ _) (fun _ => quasicategory_carrier hw _ _)
    fun _ => isEquivalence_restrictLiftDiagram hw _ _ _).symm

include hw in
/-- Values that are not pushed have the same rows among all pushes. -/
theorem hasRigidRow_allMoves_iff (s : NerveSection (nerveMap G) F) (Φ : D' ⥤ D)
    (R : SimplexCategoryᵒᵖ ⥤ D') :
    HasRigidRow h w (allMoves s) (R ⋙ toMoves Φ (𝟙 (Φ ⋙ G))) ↔ HasRigidRow h w s (R ⋙ Φ) :=
  (hasRigidRow_pullback_iff hw (allMoves s) (toMoves Φ (𝟙 (Φ ⋙ G))) R).symm.trans
    ((iff_of_eq (congrArg (HasRigidRow h w · R) (allMoves_pullback_id s Φ))).trans
      (hasRigidRow_pullback_iff hw s Φ R))

namespace HasRigidRow

variable {s : NerveSection (nerveMap G) F} {R R' : SimplexCategoryᵒᵖ ⥤ D}

/-- Images of rigid rows are rigid. -/
theorem image (hR : HasRigidRow h w s R) (α : R ⟶ R')
    (hα : IsOnto ((carrier h w s).map (α.app (op ⦋1⦌)))) : HasRigidRow h w s R' :=
  IsRigid.image hR (Functor.whiskerRight α _) hα

/-- Isomorphic rows are rigid together. -/
theorem of_iso (hR : HasRigidRow h w s R) (α : R ≅ R') : HasRigidRow h w s R' := by
  refine hR.image α.hom fun d => ?_
  obtain ⟨c, rfl⟩ : ∃ c, ((carrier h w s).map (α.hom.app (op ⦋1⦌))).app _ c = d :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app
      ((carrier h w s).mapIso (α.app (op ⦋1⦌))).inv_hom_id _) d⟩
  exact ⟨c, Edge.id _, isInvertibleEdge_id _⟩

include hw in
/-- Rigid rows read backwards are rigid. -/
theorem reverse (hR : HasRigidRow h w s R) :
    HasRigidRow h w s (SimplexCategory.rev.op ⋙ R) :=
  IsRigid.reverse hR fun _ => quasicategory_carrier hw _ _

end HasRigidRow

end Sections

section Values

open Published3.Links.UnderlyingTensors (gammaBase)
open Published3.Links.DiscsDiagram (isCoCartesianEdge_gammaBase_iff fibre_last)

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {D D' : Type} [SmallCategory D]
  [SmallCategory D'] {G : D ⥤ SegalGamma} {V W : SSet.{u}} {h : relativeNerve S.diagram ⟶ V}
  {w : W ⟶ V} {Φ : D' ⥤ D} {G' : D' ⥤ SegalGamma}

/-- An arrow at which the value of a section is an equivalence gives a coCartesian edge. -/
theorem isCoCartesianEdge_sectionEdge (s : NerveSection (nerveMap G) S.diagram) {d d' : D}
    {f : d ⟶ d'} (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f))) :
    IsCoCartesianEdge (gammaBase S.diagram) (sectionEdge s f).edge := by
  refine (isCoCartesianEdge_gammaBase_iff S.isQuasicategory _).2 ?_
  have key : ∀ y : ComposableArrows D 1, ComposableArrows.mk₁ f = y →
      Canon.RelativeNerve.IsCocartesianEdge
        ((Canon.RelativeNerve.sectionEquiv s).1.app (op ⦋1⦌) ⟨y⟩) := by
    rintro _ rfl
    exact (congrArg (fun z => SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z))
      (fibre_last s (m := op ⦋1⦌) (ComposableArrows.mk₁ f))).mpr hf
  exact key _ (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The edge that an arrow gives lies over its map of pointed sets. -/
theorem gammaBase_sectionEdge (s : NerveSection (nerveMap G) S.diagram) {d d' : D}
    (f : d ⟶ d') : (gammaBase S.diagram).app _ (sectionEdge s f).edge =
      (nerve.edgeMk (FinPtd.ofSegal.{u}.map (G.map f))).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (H : HasGeneratedLifts (gammaBase S.diagram) h w)

include H

/-- Along an arrow at which the value of a section is an equivalence every lift comes from the
source. -/
theorem isOnto_carrier_map (s : NerveSection (nerveMap G) S.diagram) {d d' : D} {f : d ⟶ d'}
    (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f))) :
    IsOnto ((carrier h w s).map f) := fun y => by
  obtain ⟨ε, hε, hwε, hε₀⟩ := H.exists_of_isCoCartesianEdge (isCoCartesianEdge_sectionEdge s hf)
    (app_carrierPoint s f y)
  exact isValue_carrier_map H.isCoCartesianFibration s hε hwε hε₀

/-- **Pushes of rigid rows are rigid.** -/
theorem HasRigidRow.move {s : NerveSection (nerveMap G) S.diagram} (θ : Φ ⋙ G ⟶ G')
    {R : SimplexCategoryᵒᵖ ⥤ D'} (hR : HasRigidRow h w s (R ⋙ Φ)) :
    HasRigidRow h w (moveSection s Φ θ) R := by
  have hw := H.isCoCartesianFibration
  have h₂ : HasRigidRow h w (allMoves s) (R ⋙ toMoves Φ θ) :=
    ((hasRigidRow_allMoves_iff hw s Φ R).2 hR).image (Functor.whiskerLeft R (moveArrow θ))
      (isOnto_carrier_map H _ (isEquivalenceEdge_moveArrow s θ _))
  exact (hasRigidRow_pullback_iff hw (allMoves s) (toMoves Φ θ) R).2 h₂

variable [Quasicategory V]

/-- Arrows at which the values of a section are equivalences, over a partition, decompose the lifts
into a product. -/
theorem isEquivalence_pi_carrier_map (s : NerveSection (nerveMap G) S.diagram) {ι : Type} {d : D}
    {d' : ι → D} {f : ∀ i, d ⟶ d' i}
    (hf : ∀ i, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue (f i))))
    (hG : IsPartition fun i => FinPtd.ofSegal.{u}.map (G.map (f i))) :
    IsEquivalence (Pi.lift fun i => (carrier h w s).map (f i)) := by
  have hw := H.isCoCartesianFibration
  choose T hT using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hw
    ((nerve.edgeMk (ULift.upFunctor.{0, 0, u}.map (f i))).map (sectionDiagram s ≫ h))
  refine isEquivalence_liftDiagram_pi hw (sectionDiagram s ≫ h)
    (fun i => ULift.upFunctor.{0, 0, u}.map (f i)) hT ?_
  exact H.isEquivalence_pi_of_isPartition
    (Published3.Links.ChiralHomology.isCoCartesianFibration_gammaBase S.isQuasicategory) hG
    (ComposableArrows.ext₀ rfl) (fun i => sectionEdge s (f i))
    (fun i => isCoCartesianEdge_sectionEdge s (hf i))
    (fun i => gammaBase_sectionEdge s (f i)) T hT

/-- **Products of rigid rows are rigid.** -/
theorem HasRigidRow.of_isPartition {s : NerveSection (nerveMap G) S.diagram} {ι : Type}
    {R : SimplexCategoryᵒᵖ ⥤ D} {R' : ι → SimplexCategoryᵒᵖ ⥤ D} (α : ∀ i, R ⟶ R' i)
    (hα : ∀ i a, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue ((α i).app a))))
    (hG : ∀ a, IsPartition fun i => FinPtd.ofSegal.{u}.map (G.map ((α i).app a)))
    (hR : ∀ i, HasRigidRow h w s (R' i)) : HasRigidRow h w s R :=
  have hw := H.isCoCartesianFibration
  IsRigid.pi (fun i => Functor.whiskerRight (α i) _) (fun _ => quasicategory_carrier hw _ _)
    (fun _ _ => quasicategory_carrier hw _ _)
    (fun a => isEquivalence_pi_carrier_map H s (fun i => hα i a) (hG a)) hR

/-- **A row is rigid if its pushes to the parts of a partition are.** -/
theorem HasRigidRow.of_move {s : NerveSection (nerveMap G) S.diagram} {ι : Type}
    {G' : ι → D' ⥤ SegalGamma} (θ : ∀ i, Φ ⋙ G ⟶ G' i) {R : SimplexCategoryᵒᵖ ⥤ D'}
    (hθ : ∀ a, IsPartition fun i => FinPtd.ofSegal.{u}.map ((θ i).app (R.obj a)))
    (hR : ∀ i, HasRigidRow h w (moveSection s Φ (θ i)) R) : HasRigidRow h w s (R ⋙ Φ) := by
  have hw := H.isCoCartesianFibration
  exact (hasRigidRow_allMoves_iff hw s Φ R).1 <|
    HasRigidRow.of_isPartition H (fun i => Functor.whiskerLeft R (moveArrow (θ i)))
      (fun i a => isEquivalenceEdge_moveArrow s (θ i) (R.obj a)) hθ fun i =>
        (hasRigidRow_pullback_iff hw (allMoves s) (toMoves Φ (θ i)) R).1 (hR i)

end Values

end Supplements

end
