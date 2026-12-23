import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.StrictCarriers
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SmallObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeCategories
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.RigidPoints
import Canon.Lemmas.Supplements.PresentableMorita.StrictOpposites

/-!
# The identity of a rigid braided category has rigid carriers

A rigid braided category is an algebra with two multiplications among small infinity-categories.
Its objects have duals, so as a bimodule over itself it has rigid carriers.

## Main results

* `Supplements.hasRigidCarriers_identity`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace InfinityCat HigherFusion
open CobordismProgram (AreWeaklyEquivalent)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)
open CobordismLurie.AnyUniverse (cellsFunctor)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

/-- Adjoints of 2-morphisms along levelwise weak equivalences. -/
theorem admitsAdjointCells_cells_iff {X Y : NUpleSimplicialSpace.{u} 3} (f : X ⟶ Y)
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (hY : ∀ K, SSet.KanComplex (Y.obj K))
    (hf : ∀ K, HigherCat.IsWeakEquivalence (f.app K)) :
    AdmitsAdjointCells (X.cells 2) ↔ AdmitsAdjointCells (Y.cells 2) :=
  admitsAdjointCells_iff_of_isWeakEquivalence ((cellsFunctor 2).map f) (fun _ _ => hX _)
    (fun _ _ => hY _) fun _ _ => hf _

/-- Fibrant replacement of spaces. -/
abbrev realisedSpaces : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet

/-- Adjoints of 2-morphisms after fibrant replacement. -/
theorem admitsAdjointCells_realisedSpaces_iff {X Y : NUpleSimplicialSpace.{u} 3} (f : X ⟶ Y)
    (hf : ∀ K, HigherCat.IsWeakEquivalence (f.app K)) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (X ⋙ realisedSpaces)) ↔
      AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (Y ⋙ realisedSpaces)) := by
  have hη (Z : SSet.{u}) : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app Z) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit Z
  have kR (Z : SSet.{u}) : SSet.KanComplex (realisedSpaces.obj Z) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj Z)))
  refine admitsAdjointCells_cells_iff (Functor.whiskerRight f realisedSpaces) (fun _ => kR _)
    (fun _ => kR _) fun K => (hη _).of_comp_left ?_
  exact (congrArg HigherCat.IsWeakEquivalence (sSetTopAdj.unit.naturality (f.app K))).mp
    ((hf K).comp (hη _))

/-- The same for families of 3-uple simplicial spaces, restricted along a change of indices. -/
theorem admitsAdjointCells_cells_iff_of_areWeaklyEquivalent {A : Type*} [Category* A]
    {F G : A ⥤ NUpleSimplicialSpace.{u} 3}
    (h : AreWeaklyEquivalent (Functor.uncurry.obj F) (Functor.uncurry.obj G))
    (hF : ∀ a K, SSet.KanComplex ((F.obj a).obj K)) (hG : ∀ a K, SSet.KanComplex ((G.obj a).obj K))
    (ρ : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ) (a : A) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (ρ ⋙ F.obj a)) ↔
      AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (ρ ⋙ G.obj a)) := by
  have key {E E' : A × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (h : AreWeaklyEquivalent E E') :
      AdmitsAdjointCells
          (NUpleSimplicialSpace.cells 2 ((ρ ⋙ (Functor.curry.obj E).obj a) ⋙ realisedSpaces)) ↔
        AdmitsAdjointCells
          (NUpleSimplicialSpace.cells 2 ((ρ ⋙ (Functor.curry.obj E').obj a) ⋙ realisedSpaces)) := by
    induction h with
    | rel E E' h =>
      obtain ⟨τ, hτ⟩ := h
      exact admitsAdjointCells_realisedSpaces_iff
        (Functor.whiskerLeft ρ ((Functor.curry.map τ).app a))
        fun K => hτ (a, ρ.obj K)
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have ends {H : A ⥤ NUpleSimplicialSpace.{u} 3} (hH : ∀ a K, SSet.KanComplex ((H.obj a).obj K)) :
      AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (ρ ⋙ H.obj a)) ↔
        AdmitsAdjointCells (NUpleSimplicialSpace.cells 2
          ((ρ ⋙ (Functor.curry.obj (Functor.uncurry.obj H)).obj a) ⋙ realisedSpaces)) := by
    refine (admitsAdjointCells_cells_iff (Functor.whiskerLeft (ρ ⋙ H.obj a) sSetTopAdj.unit)
      (fun _ => hH a _)
      (fun _ => inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj _))) fun _ =>
        CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _).trans ?_
    exact admitsAdjointCells_realisedSpaces_iff
      (Functor.whiskerLeft ρ ((Functor.currying.unitIso.app H).hom.app a)) fun _ =>
        isWeakEquivalence_of_isIso _
  exact (ends hF).trans ((key h).trans (ends hG).symm)

/-- The spaces of chains of infinity-categories in the two notations. -/
def chainSpacesIso : chainSpaces.{u} ≅ classifyingFunctor.{u} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents fun _ => Iso.refl _)

variable {A : Type*} [Category* A] (Φ : A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{u}) (a : A)

/-- The chains of a strict diagram. -/
def strictChainsFamilyIso : (strictChains Φ).obj a ≅ (familyChains 2).obj (Φ.obj a ⋙ catCarrier) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K K'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h := congrArg (fun t : Φ.obj a ⟶ Φ.obj a => t.app ((initFunctor 2).op.obj K) ≫
      (Φ.obj a).map ((initFunctor 2).op.map f)) (Φ.map_id a)
    exact congrArg (fun t => (chainsFunctor.map t).app _ ≫ _) (h.trans (Category.id_comp _))

/-- The values of a strict diagram are rigid if the 2-morphisms in its chains have adjoints. -/
theorem isRigid_of_strictChains (h : AdmitsAdjointCells (((strictChains Φ).obj a).cells 2)) :
    IsRigid ((lastShape 2).op ⋙ Φ.obj a ⋙ catCarrier) := by
  let e := (cellsFunctor 2).mapIso (strictChainsFamilyIso Φ a) ≪≫
    (familyChainsCellsIso 2).app (Φ.obj a ⋙ catCarrier)
  exact CobordismGeneral.Values.admitsAdjointCells_of_iso
    (Functor.isoWhiskerLeft ((lastShape 2).op ⋙ Φ.obj a ⋙ catCarrier) chainSpacesIso ≪≫ e.symm) h

/-- The two notations for the pairs with first member `⦋1⦌`. -/
def linePairIso (k : SimplexCategory) : linePair ⦋1⦌ k ≅ (lastShape 2).obj k where
  hom i := match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 k
  inv i := match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 k
  hom_inv_id := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  inv_hom_id := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl

/-- The shapes of pairs, without their universe. -/
abbrev pairShape : (DeltaN.{1} 2)ᵒᵖ ⥤ (Fin 2 → SimplexCategory)ᵒᵖ :=
  Functor.op { obj := DeltaN.shape, map := fun f => f }

/-- The line at a letter, as a line of pairs. -/
def letterLinePairIso {K : Fin 2 → SimplexCategory} (ξ : ⦋1⦌ ⟶ K 0) :
    (letterLine.{1} ξ ⋙ (Over.forget _).op) ⋙ pairShape ≅ (lastShape 2).op :=
  NatIso.ofComponents (fun k => (linePairIso k.unop).op.symm) fun {k k'} f => by
    refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => rfl
    | 1 => exact (Category.comp_id f.unop).trans (Category.id_comp f.unop).symm

/-- **A strict algebra of infinity-categories whose 2-morphisms have adjoints** has rigid
carriers. -/
theorem hasRigidCarriers_of_strictDiagram {K : Fin 2 → SimplexCategory} {V : SSet.{1}}
    {φ : SSet.uliftFunctor.{2, 1}.obj V ⟶ CatInfty.{1}} {a : NDelta.{1} 2 ⟶ V}
    {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{1}}
    (h : AreNaturallyEquivalent (SSet.uliftFunctor.{2, 1}.map a ≫ φ)
      (strictDiagram (pairShape ⋙ G)))
    (hG : IsRigid ((lastShape 2).op ⋙ G ⋙ catCarrier)) :
    HasRigidCarriers (catElements.proj φ) (NDelta.overProj.{1} K ≫ a) := by
  have hw := isCoCartesianFibration_catElementsProj φ
  have hq (X : CatObj.{1}) : Quasicategory (catCarrier.obj X) := X.toQCat.property
  obtain ⟨α, hα⟩ := exists_hom_liftDiagram h
  refine fun ξ => (isRigid_liftDiagram_restrict hw a (Over.forget _).op (letterLine ξ)).2 ?_
  refine (isRigid_iff (Functor.whiskerLeft (letterLine ξ ⋙ (Over.forget _).op) α)
    (fun _ => hq _) (fun _ => quasicategory_liftDiagram hw a _) fun _ => hα _).1 ?_
  exact (isRigid_iff (Functor.whiskerRight (letterLinePairIso ξ).hom (G ⋙ catCarrier))
    (fun _ => hq _) (fun _ => hq _) fun k =>
      @isEquivalence_of_isIso _ _ _ ((G ⋙ catCarrier).mapIso
        ((letterLinePairIso ξ).app k)).isIso_hom (hq _)).2 hG

/-- The 2-morphisms of a rigid braided category and those of its infinity-categories have adjoints
together. -/
theorem admitsAdjointCells_liftedDiagram_iff
    (ρ : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ) (C : RigidBraided) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (ρ ⋙ liftedDiagram.obj C)) ↔
      AdmitsAdjointCells (NUpleSimplicialSpace.cells 2 (ρ ⋙ (strictChains
        (RigidBraided.oppositeCategories ⋙ (Functor.whiskeringRight _ _ _).obj
          (liftCategories.{1} ⋙ CatObj.strictOpposite))).obj C)) := by
  refine admitsAdjointCells_cells_iff_of_areWeaklyEquivalent
    RigidBraided.areWeaklyEquivalent_oppositeCategories ?_ ?_ ρ C
  · exact fun C K => (SSet.Ulift.kanComplex_iff.{1} _).2 (C.property.1.1.2.1 _)
  · intro C K
    let X := ((RigidBraided.oppositeCategories ⋙ (Functor.whiskeringRight _ _ _).obj
      (liftCategories.{1} ⋙ CatObj.strictOpposite)).obj C).obj ((initFunctor 2).op.obj K)
    have : SSet.Quasicategory X.carrier := X.toQCat.property
    exact FurtherTheory.kanComplex_classifyingSegalSpace X.carrier (op fun _ => K.unop 2)

section Algebra

variable (C : RigidBraided) {a : NDelta.{1} 2 ⟶ CatInftyTimes.{0}}
  (h : AreNaturallyEquivalent (a ≫ CatInftyTimes.product)
    (lift (SSet.const C.vertex) (𝟙 _) ≫ smallCategories RigidBraided.oppositeCategories))

include h

/-- The algebra of a rigid braided category, in the next universe. -/
theorem areNaturallyEquivalent_raise_oppositeCategories :
    AreNaturallyEquivalent
      (SSet.uliftFunctor.{2, 1}.map a ≫ CatInftyTimes.raise ≫ CatInftyTimes.product)
      (strictDiagram (pairShape ⋙ RigidBraided.oppositeCategories.obj C ⋙ liftCategories.{1})) := by
  have : SSet.Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  have h' : AreNaturallyEquivalent (a ≫ CatInftyTimes.product)
      (strictMember (RigidBraided.oppositeCategories.obj C)) := by
    rw [← const_comp_smallCategories]
    exact h
  have h₁ := (areNaturallyEquivalent_raise_product.{0}.comp_left
    (SSet.uliftFunctor.{2}.map a)).trans
      ((SSet.Ulift.areNaturallyEquivalent_map.{2} h').comp_right CatInfty.raise)
  exact (congrArg (AreNaturallyEquivalent _) (map_ofNerve_comp_raise
    (pairShape ⋙ RigidBraided.oppositeCategories.obj C))).mp h₁

/-- **The identity of a rigid braided category has rigid carriers.** -/
theorem hasRigidCarriers_identity {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
    (K : Fin 2 → SimplexCategory) :
    HasRigidCarriers (smallObjectsProj T) (NDelta.overProj.{1} K ≫ a) := by
  have : SSet.Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  refine hasRigidCarriers_of_strictDiagram (G := (RigidBraided.oppositeCategories ⋙
    (Functor.whiskeringRight _ _ _).obj (liftCategories.{1} ⋙ CatObj.strictOpposite)).obj C)
      (((areNaturallyEquivalent_raise_oppositeCategories C h).comp_right T).trans
        (hT.areNaturallyEquivalent_strictDiagram
          (pairShape ⋙ RigidBraided.oppositeCategories.obj C ⋙ liftCategories.{1}))) ?_
  exact isRigid_of_strictChains (RigidBraided.oppositeCategories ⋙
    (Functor.whiskeringRight _ _ _).obj (liftCategories.{1} ⋙ CatObj.strictOpposite)) C
      ((admitsAdjointCells_liftedDiagram_iff (𝟭 _) C).1 (admitsAdjointCells_liftedDiagram C))

end Algebra

end Supplements

end
