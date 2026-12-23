import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionEdge

/-!
# The sheaf of a colour with several labels

Let one Hecke colour with several labels stand beside a module.  A sheaf on the local Hecke space
of the colour gives a sheaf on the chains over the identity of the colour, whose points are those of
the local space.  Tuples of sheaves whose colour is the given one have this value at the colour.
For one label these are the sheaves of `SatakeTheory.Tori.colourSheaf`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.besideLabels`, `SatakeTheory.MainEquivalence.labelsFibre`: the colour
  beside a module and the chains over its identity.
* `SatakeTheory.MainEquivalence.labelsSheaf`: the sheaf, with
  `SatakeTheory.MainEquivalence.sectionMap_labelsSheaf`.
* `SatakeTheory.MainEquivalence.toParts_colourPosition`: the value of a tuple with this colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeAction (fibreSheaf sheaf_ext)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A Hecke colour beside a module. -/
abbrev besideLabels (n s : ℕ) : HeckeActionOperad.{u + 1} := withModule (heckeObject n).points s

/-- The identity of its colour. -/
abbrev labelsColour (n s : ℕ) : KeptOperation algebraEmbedding.{u + 1} :=
  ⟨besideLabels n s, besideLabels n s, 𝟙 _, (0 : Fin 1)⟩

section Positions

variable {n s : ℕ} (e : Fin (n + 1) → Fin s)

variable (n s) in
/-- The colour beside a module. -/
abbrev colourPosition : Fin (besideLabels.{u} n s).positions :=
  algebraEmbedding.toFun (besideLabels.{u} n s) (0 : Fin 1)

variable (n s) in
/-- The module beside it. -/
abbrev modulePlace : Fin (besideLabels.{u} n s).positions :=
  ModuleOperation.modulePosition (besideLabels.{u} n s)

/-- There are no other positions. -/
theorem eq_colourPosition_or (i : Fin (besideLabels.{u} n s).positions) :
    i = colourPosition.{u} n s ∨ i = modulePlace.{u} n s := by
  induction i using Fin.addCases with
  | left a => exact Or.inl (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a _))
  | right b => exact Or.inr (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) b _))

variable (n s) in
/-- The colour comes first. -/
theorem strictMono_places : StrictMono ![colourPosition.{u} n s, modulePlace.{u} n s] := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  obtain rfl := Subsingleton.elim i 0
  exact Nat.zero_lt_one

/-- Both go to the module. -/
theorem positionsMap_labelsAction (i : Fin (besideLabels.{u} n s).positions) :
    positionsMap (colourAction.{u + 1} n e) i =
      some (ModuleOperation.modulePosition (moduleObject.{u + 1} s)) := by
  obtain rfl | rfl := eq_colourPosition_or.{u} i
  · exact (Fin.addCases_left _).trans (if_pos rfl)
  · exact ModuleOperation.positionsMap_modulePosition _

/-- The action as a chain of one morphism. -/
abbrev labelsChain : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (colourAction.{u + 1} n e)

/-- What acts on the module. -/
abbrev labelsStart : SubOperation toFinPtd.{u + 1} (labelsChain.{u} e) :=
  startPart (π := toFinPtd.{u + 1}) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))

/-- The module after the action. -/
abbrev labelsEnd : SubOperation toFinPtd.{u + 1} (labelsChain.{u} e) :=
  endPart (π := toFinPtd.{u + 1}) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))

/-- The colour and the module act. -/
theorem card_leaves_labelsStart : (labelsStart.{u} e).leaves.card = 2 :=
  card_leaves_startPart (π := toFinPtd) (strictMono_places.{u} n s) fun i =>
    iff_of_true (positionsMap_labelsAction.{u} e i) ((eq_colourPosition_or.{u} i).elim
      (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩)

/-- The colour and the module as what acts. -/
def labelsInput (i : Fin 2) : {b // b ∈ (labelsStart.{u} e).leaves} :=
  ⟨![colourPosition.{u} n s, modulePlace.{u} n s] i,
    SubOperation.mem_leaves.2 (positionsMap_labelsAction.{u} e _)⟩

/-- They are in order. -/
theorem strictMono_labelsInput : StrictMono (labelsInput.{u} e) :=
  fun _ _ h => strictMono_places.{u} n s h

end Positions

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The chains over the identity of a colour beside a module. -/
abbrev labelsFibre (n s : ℕ) : ClassicalPrestack k :=
  operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (labelsColour n s).whole

/-- Their dg points are the points over the identity of the colour. -/
abbrev labelsSpaceIso (n s : ℕ) :
    (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) ≅
      operationPoints (globalOperations χ hχ) (labelsColour.{u} n s).whole :=
  fibreSpaceIso (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG) (labelsColour.{u} n s).whole

variable {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

variable (χ hχ) in
/-- The value of a colour on the points over its identity beside a module. -/
def labelsValue (s : ℕ) :
    operationPoints (globalOperations χ hχ) (labelsColour.{u} n s).whole ⟶ moduleFamily k :=
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour n s)
  keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (labelsColour n s) ⟨_, v₀, hv₀⟩ (colourPart n) rfl

/-- The value of a colour is a sheaf on the chains over its identity. -/
theorem exists_sectionMap_eq_labelsValue (s : ℕ) :
    ∃ V : (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1}) _⦋0⦌,
      Prestack.sectionMap _ V = (labelsSpaceIso hG n s).hom ≫ labelsValue χ hχ hv₀ s := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  exact exists_sheaf_eq_map (labelsSpaceIso hG n s).hom (fibreSpaceIso_hom_base _
      (existsUnique_factor_of_leftFibrations hG) _ _ _)
    (keptValue_proj algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (labelsColour n s)
        ⟨_, v₀, hv₀⟩ (colourPart n) rfl (colourPart_toFinPtd n))
    (isCoCartesianEdge_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (labelsColour n s) ⟨_, v₀, hv₀⟩ (colourPart n) rfl)

/-- **The sheaf of a colour** on the chains over its identity. -/
def labelsSheaf (s : ℕ) : (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (exists_sectionMap_eq_labelsValue hG hv₀ s).choose

/-- Its modules are the value of the colour. -/
theorem sectionMap_labelsSheaf (s : ℕ) : Prestack.sectionMap _ (labelsSheaf hG hv₀ s) =
    (labelsSpaceIso hG n s).hom ≫ labelsValue χ hχ hv₀ s :=
  (exists_sectionMap_eq_labelsValue hG hv₀ s).choose_spec

section Values

variable {s : ℕ} {a₀ : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s))) _⦋0⦌}
  (ha₀ : (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ a₀) =
    (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (op ⦋0⦌)))

include ha₀ in
/-- **A tuple with the given colour has its value there.** -/
theorem toParts_colourPosition :
    Sections.toParts (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (algebraEmbedding.toFun (besideLabels.{u} n s) (0 : Fin 1)) ≫ sectionValue a₀ =
        labelsValue χ hχ hv₀ s := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  obtain ⟨s₀, hs₀, h, hv⟩ := exists_toFamily_app_eq a₀
  rw [h] at ha₀
  have key := comp_eq_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (labelsColour n s)
    ⟨_, v₀, hv₀⟩ (colourPart n) rfl (fun _ _ e => colourOperation_whole_injective e)
    (eq_colourPart n) (⟨_, s₀, hs₀⟩ : CorrespondenceSimplex (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k) (op ⦋0⦌)) (𝟙 _)
    (ha₀.trans (ConcreteCategory.congr_hom ((correspondenceFamily _ _ _).map_id (op ⦋0⦌)) _).symm)
    (toPoints (globalOperations χ hχ) _
      (tuplePart (algebraEmbedding.toFun (besideLabels.{u} n s) (0 : Fin 1))))
    ((congrArg (· ≫ _) (toPoints_snd _)).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _)))
  refine (hv _).symm.trans (key.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)))
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (pullback.lift_snd _ _ _).trans ((toPoints_snd _).trans (Category.id_comp _).symm)

end Values

end SatakeTheory.MainEquivalence

end
