import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.IdentityCarriers
import Canon.Lemmas.SSet.OppositeRealization

/-!
# Opposites of rigid monoidal infinity-categories

The opposite of a rigid monoidal infinity-category is rigid.  So a rigid braided category has rigid
carriers also when its arrows are not reversed.

## Main results

* `Supplements.isRigid_strictOpposite`
* `Supplements.hasRigidCarriers_identity_smallPoints`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge InfinityCat HigherFusion
open CobordismGeneral.Values (revSecond admitsAdjointCells_of_iso admitsAdjointCells_revSecond)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

section Opposites

/-- A simplex, as an infinity-category. -/
def simplexCat (l : SimplexCategory) : CatObj.{u} :=
  (⟨SSet.stdSimplex.obj l, SSet.quasicategory_of_rlp (p := (stdSimplex.isoNerve.{u} l.len).hom)
    (MorphismProperty.of_isIso _ _)⟩ : SSet.QCat.{u})

/-- The chains of the opposite are the opposites of chains. -/
def oppositeChain (X : CatObj.{u}) (l : SimplexCategoryᵒᵖ) :
    opFunctor.obj ((classifyingFunctor.obj X.carrier).obj l) ⟶
      (classifyingFunctor.obj (CatObj.strictOpposite.obj X).carrier).obj l :=
  CatObj.opMaps (simplexCat l.unop) X ≫
    InfinityCat.coreMap ((MonoidalClosed.pre (stdSimplexOpIso l.unop.len).inv).app _)

instance (X : CatObj.{u}) (l : SimplexCategoryᵒᵖ) : IsIso (oppositeChain X l) := by
  let e := stdSimplexOpIso.{u} l.unop.len
  have h {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A) (hf : f ≫ g = 𝟙 A) (Y : SSet.{u}) :
      InfinityCat.coreMap ((MonoidalClosed.pre g).app Y) ≫
        InfinityCat.coreMap ((MonoidalClosed.pre f).app Y) = 𝟙 _ := by
    rw [← InfinityCat.coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hf,
      MonoidalClosed.pre_id]
    exact InfinityCat.coreMap_id _
  have : IsIso (InfinityCat.coreMap ((MonoidalClosed.pre e.inv).app
      (CatObj.strictOpposite.obj X).carrier)) :=
    ⟨_, h e.hom e.inv e.hom_inv_id _, h e.inv e.hom e.inv_hom_id _⟩
  exact IsIso.comp_isIso' (CatObj.isIso_opMaps _ _) this

/-- They are natural in the infinity-category. -/
theorem oppositeChain_comp_map {X Y : CatObj.{u}} (f : X ⟶ Y) (l : SimplexCategoryᵒᵖ) :
    oppositeChain X l ≫
        (classifyingFunctor.map (catCarrier.map (CatObj.strictOpposite.map f))).app l =
      opFunctor.map ((classifyingFunctor.map (catCarrier.map f)).app l) ≫ oppositeChain Y l := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Subtype.ext (Functor.functorHom_ext fun c g => ?_)
  exact ConcreteCategory.hom_ext _ _ fun a => rfl

/-- They are natural in the length of the chain, which is read backwards. -/
theorem oppositeChain_naturality (X : CatObj.{u}) {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') :
    oppositeChain X l ≫ (classifyingFunctor.obj (CatObj.strictOpposite.obj X).carrier).map θ =
      opFunctor.map ((classifyingFunctor.obj X.carrier).map (SimplexCategory.rev.op.map θ)) ≫
        oppositeChain X l' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Subtype.ext (Functor.functorHom_ext fun c g => ?_)
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg (fun z => opObjEquiv.symm ((opObjEquiv x).1.app (op c.unop)
    (SimplexCategory.rev.map g.unop).op z)) ?_
  refine SSet.stdSimplex.objEquiv.injective ?_
  exact SimplexCategory.rev.map_comp _ _

/-- Fibrant replacement of the spaces of a bisimplicial space. -/
abbrev onSpaces (T : SSet.{u} ⥤ SSet.{u}) :
    SimplicialObject (SimplicialObject SSet.{u}) ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj T)

/-- Fibrant replacement keeps adjoints. -/
theorem admitsAdjointCells_onSpaces_iff {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b)) :
    AdmitsAdjointCells Y ↔ AdmitsAdjointCells ((onSpaces realisedSpaces).obj Y) :=
  admitsAdjointCells_iff_of_isWeakEquivalence
    (show Y ⟶ (onSpaces realisedSpaces).obj Y from
      { app := fun a => Functor.whiskerLeft (Y.obj a) sSetTopAdj.unit
        naturality := fun _ _ f => NatTrans.ext (funext fun c =>
          sSetTopAdj.unit.naturality ((Y.map f).app c)) }) hY
    (fun _ _ => inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj _)))
    fun _ _ => CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _

/-- Reading the simplices of the spaces backwards keeps adjoints. -/
theorem admitsAdjointCells_onSpaces_opFunctor {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (h : AdmitsAdjointCells ((onSpaces realisedSpaces).obj Y)) :
    AdmitsAdjointCells ((onSpaces realisedSpaces).obj ((onSpaces opFunctor).obj Y)) :=
  admitsAdjointCells_of_iso (Functor.isoWhiskerLeft Y ((Functor.whiskeringRight _ _ _).mapIso
    (Functor.isoWhiskerRight SSet.toTopOpIso TopCat.toSSet))) h

variable (G : SimplexCategoryᵒᵖ ⥤ CatObj.{u})

/-- The chains of a diagram of opposites. -/
def oppositeChainsIso :
    (onSpaces opFunctor).obj (revSecond.obj (G ⋙ catCarrier ⋙ classifyingFunctor)) ≅
    G ⋙ CatObj.strictOpposite ⋙ catCarrier ⋙ classifyingFunctor :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun l => asIso (oppositeChain (G.obj a) l))
    fun θ => (oppositeChain_naturality (G.obj a) θ).symm) fun f => NatTrans.ext (funext fun l =>
      (oppositeChain_comp_map (G.map f) l).symm)

/-- **The opposite of a rigid monoidal infinity-category is rigid**: it has adjoints if the chains,
read backwards, have them. -/
theorem isRigid_strictOpposite
    (h : AdmitsAdjointCells (revSecond.obj (G ⋙ catCarrier ⋙ classifyingFunctor))) :
    IsRigid (G ⋙ CatObj.strictOpposite ⋙ catCarrier) := by
  have hk (X : CatObj.{u}) (l) : SSet.KanComplex ((classifyingFunctor.obj X.carrier).obj l) :=
    have : SSet.Quasicategory X.carrier := X.toQCat.property
    FurtherTheory.kanComplex_classifyingSegalSpace X.carrier (op fun _ => l.unop)
  have h₁ := admitsAdjointCells_onSpaces_opFunctor ((admitsAdjointCells_onSpaces_iff
    fun a _ => hk (G.obj a) _).1 h)
  have h₂ := admitsAdjointCells_of_iso
    ((onSpaces realisedSpaces).mapIso (oppositeChainsIso G).symm) h₁
  exact admitsAdjointCells_of_iso (Functor.isoWhiskerLeft (G ⋙ CatObj.strictOpposite ⋙ catCarrier)
    chainSpacesIso) ((admitsAdjointCells_onSpaces_iff fun a l =>
      hk (CatObj.strictOpposite.obj (G.obj a)) l).2 h₂)

end Opposites

section Algebra

open CobordismLurie.AnyUniverse (cellsFunctor)
open CobordismGeneral.Values (revDirections cellsRevSecondIso)

/-- The 2-morphisms of a rigid braided category, read backwards, have adjoints. -/
theorem admitsAdjointCells_revDirections (C : RigidBraided) : AdmitsAdjointCells
    (NUpleSimplicialSpace.cells 2 ((revDirections 2).op ⋙ liftedDiagram.obj C)) := by
  have hS := C.property.1.1.1.1
  have hc := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 2) (by decide)
    (C.property.1.1.2.2.1 2 (by decide))
  exact CobordismLurie.LiftedFramed.admitsAdjointCells_uliftFunctor
    (admitsAdjointCells_of_iso (cellsRevSecondIso 2 C.diagram rfl)
      (admitsAdjointCells_revSecond (fun a => hS.isSegalSpace_cells_row (by decide) a)
        (fun b => hS.isSegalSpace_cells_column (by decide) (by decide) b) (hc _)
        (CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair (hc _)
          (C.property.2 2 (by decide) (by decide)))))

/-- **The identity of a rigid braided category has rigid carriers**, also when the arrows are not
reversed. -/
theorem hasRigidCarriers_identity_smallPoints (C : RigidBraided)
    {a : NDelta.{1} 2 ⟶ CatInftyTimes.{0}}
    (h : AreNaturallyEquivalent (a ≫ CatInftyTimes.product)
      (lift (SSet.const C.vertex) (𝟙 _) ≫ smallCategories RigidBraided.oppositeCategories))
    (K : Fin 2 → SimplexCategory) :
    HasRigidCarriers smallPointsProj (NDelta.overProj.{1} K ≫ a) := by
  refine hasRigidCarriers_of_strictDiagram (areNaturallyEquivalent_raise_oppositeCategories C h) ?_
  let Φ := RigidBraided.oppositeCategories ⋙
    (Functor.whiskeringRight _ _ _).obj (liftCategories.{1} ⋙ CatObj.strictOpposite)
  let G := (lastShape 2).op ⋙ Φ.obj C
  let e : ((strictChains Φ).obj C).cells 2 ≅ G ⋙ catCarrier ⋙ classifyingFunctor :=
    (cellsFunctor 2).mapIso (strictChainsFamilyIso Φ C) ≪≫
      (familyChainsCellsIso 2).app (Φ.obj C ⋙ catCarrier)
  have h₁ := (admitsAdjointCells_liftedDiagram_iff (revDirections 2).op C).1
    (admitsAdjointCells_revDirections C)
  have h₂ := isRigid_strictOpposite G (admitsAdjointCells_of_iso (revSecond.mapIso e.symm ≪≫
    (cellsRevSecondIso 2 ((strictChains Φ).obj C) rfl).symm) h₁)
  have hq (X : CatObj.{1}) : SSet.Quasicategory X.carrier := X.toQCat.property
  let i : G ⋙ CatObj.strictOpposite ⋙ catCarrier ≅ (lastShape 2).op ⋙
      (RigidBraided.oppositeCategories.obj C ⋙ liftCategories.{1}) ⋙ catCarrier :=
    Functor.isoWhiskerLeft (((lastShape 2).op ⋙ RigidBraided.oppositeCategories.obj C ⋙
      liftCategories.{1}) ⋙ catCarrier) SSet.opFunctorCompOpFunctorIso
  exact (isRigid_iff i.hom (fun _ => hq _) (fun _ => hq _) fun k =>
    @isEquivalence_of_isIso _ _ _ (i.app k).isIso_hom (hq _)).1 h₂

end Algebra

end Supplements

end
