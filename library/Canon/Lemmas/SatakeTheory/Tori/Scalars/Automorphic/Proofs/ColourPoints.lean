import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ColourFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.Correspond
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.KeptLoops
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ScalarExtension
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.NoScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.Proofs.Correspond

/-!
# The automorphic spaces when scalars are colours

For a reductive group the chains over an operation whose scalars are base colours correspond to
those over the operation with a further label of the module.

## Main results

* `SatakeTheory.exists_colourPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.Sections LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- An arrow that is the identity of its source is that of its target. -/
theorem arrow_eq_id_target {D : Type*} [Category* D] {a b : D} {f : a ⟶ b}
    (h : Arrow.mk f = Arrow.mk (𝟙 a)) : Arrow.mk f = Arrow.mk (𝟙 b) := by
  obtain rfl : b = a := congrArg Arrow.rightFunc.obj h
  exact h

/-- An operation between operators without scalars. -/
def ColourScalarOperation.IsPlain (κ : ColourScalarOperation.{u}) : Prop :=
  κ.src.scalars = MarkedFin.of 0 ∧ κ.tgt.scalars = MarkedFin.of 0

lemma ColourScalarOperation.IsPlain.isNoScalar {κ : ColourScalarOperation.{u}} (h : κ.IsPlain) :
    κ.IsNoScalar := fun i => by
  have : IsEmpty (Fin κ.tgt.scalars.card) := by
    rw [h.2]
    exact Fin.isEmpty'
  exact isEmptyElim i

namespace ColourScalarOperation

variable {κ : ColourScalarOperation.{u}}
  (h : ((KeptOperation.toKept labelPositions).obj κ).root = ModuleOperation.modulePosition _)

include h

/-- The module is no scalar. -/
lemma isNoScalar_of_root : κ.IsNoScalar := fun i hi => by
  have e : κ.rootSlot = .module :=
    (congrArg κ.tgt.slot (Fin.ext (congrArg Fin.val h))).trans (slot_slotPosition .module)
  exact nomatch e.symm.trans hi

/-- The output is the module in the middle operation if it is. -/
lemma root_middleOperation : (middleOperation.obj κ).root = ModuleOperation.modulePosition _ := by
  have e := (middleToColours.app κ).map_root
  rw [h] at e
  exact Option.some_injective _ (e.symm.trans (ModuleOperation.positionsMap_modulePosition _))

/-- And with a further label. -/
lemma root_furtherLabel :
    ((KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd).obj κ).root =
      ModuleOperation.modulePosition _ :=
  Fin.ext (congrArg Fin.val h)

end ColourScalarOperation

/-- The operation with a further label has a scalar output when the given one has. -/
lemma ColourScalarOperation.exists_scalarOperation {κ : ColourScalarOperation.{u}}
    (h : ¬ κ.IsNoScalar) : ∃ s : ScalarOperation.{u + 1},
      (KeptOperation.toWhole scalarEmbedding).obj s =
        (KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd).obj κ := by
  obtain ⟨i, hi⟩ := not_forall_not.1 h
  refine ⟨⟨furtherLabel.obj κ.src, furtherLabel.obj κ.tgt, furtherLabel.map κ.hom, i⟩, ?_⟩
  refine congrArg (Operation.mk (π := toFinPtd) (furtherLabel.obj κ.src) (furtherLabel.obj κ.tgt)
    (furtherLabel.map κ.hom)) ?_
  exact ((labelPositions_root κ).trans (congrArg (fun s => slotPosition (FurtherLabel.slot s))
    hi)).symm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Objects correspond along an identity. -/
theorem objectsCorrespond_id (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (ρ : HeckeOperation.{u}) : ObjectsCorrespond χ hχ hG (𝟙 ρ) := fun R _ =>
  isEquivalence_fiber_operationTransport_of_backLift (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (𝟙 ρ) R fun b hb _ =>
      ⟨b, 𝟙 b, ⟨hb, hb, rfl, by
        rw [CategoryTheory.Functor.map_id]
        exact Prod.ext (by simp) (by simp)⟩, fun _ g hg =>
        ⟨g, ⟨hg, Category.comp_id _⟩, fun _ h => (Category.comp_id _).symm.trans h.2⟩⟩

/-- For a reductive group objects correspond along the middle operations. -/
theorem objectsCorrespond_middle (κ : ColourScalarOperation.{u}) :
    ObjectsCorrespond χ hχ ((leftFibrations_chains hH).2 L χ hχ) (middleToColours.app κ) ∧
      ∀ h : κ.IsNoScalar, ObjectsCorrespond χ hχ ((leftFibrations_chains hH).2 L χ hχ)
        (ColourScalarOperation.middleToLabel h) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D E} (h : RootSet.IsComap f.operation D E) => exists_runPushMap hH f h
  have hcomp := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' {a₁ a₂ a₃ b₁ b₂ b₃} =>
      isRunComposite_of_isRunPushed hH f (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (E₁ := E₁) (E₂ := E₂)
        (E₃ := E₃) h₁ h₂ h₃ h h' (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
  exact ⟨objectsCorrespond_middleToColours χ hχ (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp _ κ,
    objectsCorrespond_middleToLabel χ hχ (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp _ κ⟩

include hH in
/-- **The spaces over operations whose scalars are colours** map to those with a further label of
the module: nothing changes without scalars, for outputs that are no scalars the map is an
equivalence on sections, and it keeps the loops that change the signs of the roots. -/
theorem exists_colourPoints : ∃ c : ColourPoints χ hχ,
    (∀ {C : SSet.{u + 1}}
      (f : C ⟶ pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ)),
      (∀ z : C _⦋0⦌, ColourScalarOperation.IsPlain (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
        f ≫ c.map = f ≫ pullback.snd _ _) ∧
    (∀ κ : ColourScalarOperation.{u}, κ.IsNoScalar → (sectionsFunctor (moduleFamilyProj k)
      (changeAt c.map c.map_operation κ) (changeAt_base c.map_base κ)).IsEquivalence) ∧
    ∀ κ : ColourScalarOperation.{u},
      KeepsNegationLoops χ hχ (changeAt c.map c.map_operation κ) := by
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hW := leftFibrations_globalOperations χ hχ hG
  have hl := liftsBackwardsAlong_objectsCorrespond χ hχ hG
  have h₁ := fun κ => (objectsCorrespond_middle hH χ hχ κ).1
  have h : ∃ c : ColourPoints χ hχ, ∀ {C : SSet.{u + 1}}
      (f : C ⟶ pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ)),
      (∀ z : C _⦋0⦌, ColourScalarOperation.IsPlain (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
        f ≫ c.map = f ≫ pullback.snd _ _ := by
    refine PointChange.exists_of_lifts middleToColours middleToLabelOn hW hl h₁
      (fun κ h => h.isNoScalar) (fun κ h => arrow_eq_id_target (arrow_middleToColours h.1 h.2))
      (fun κ h => arrow_eq_id_target (arrow_middleToLabel h.1 h.2 κ.property)) ?_
    exact exists_scalarExtension χ hχ _ (fun e h => ColourScalarOperation.IsNoScalar.of_hom
      (nerve.homEquiv (e.map (pullback.fst _ _))) h) _ _
      fun c hc => ColourScalarOperation.exists_scalarOperation hc
  refine h.imp fun c hc => ⟨hc, fun κ hκ => c.isEquivalence_sections hq.1 hW hl hκ
    (objectsCorrespond_id χ hχ hG _) (h₁ κ) ((objectsCorrespond_middle hH χ hχ κ).2 hκ),
      fun κ e he => ?_⟩
  have hr := root_eq_modulePosition_of_isGlobalNegationLoop χ hχ he
  obtain ⟨_, _, _, hy, ⟨hω, hβ, h₀, h₁'⟩, hω', hβ', h₀', h₁''⟩ :=
    c.exists_paths (ColourScalarOperation.isNoScalar_of_root hr)
  exact keepsNegationLoops_of_paths hG hl (objectsCorrespond_id χ hχ hG _) (h₁ κ) hr
    (ColourScalarOperation.root_middleOperation hr) (ColourScalarOperation.root_furtherLabel hr)
    hy hω hβ h₀ h₁' hω' hβ' h₀' h₁'' e he

end SatakeTheory

end
