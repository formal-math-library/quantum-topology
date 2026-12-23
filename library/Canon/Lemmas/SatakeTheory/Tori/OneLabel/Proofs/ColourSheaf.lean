import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitArrow
import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.TupleObjects
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace

/-!
# The sheaf of a colour

Let one Hecke colour with one label stand beside a module.  A sheaf on the local Hecke space of the
colour gives a sheaf on the chains over the identity of the colour, whose points are those of the
local space.  Tuples of sheaves whose colour is the given one have this value at the colour.

## Main results

* `SatakeTheory.Tori.besideColour`, `SatakeTheory.Tori.colourFibre`: the colour beside a module and the
  chains over its identity.
* `SatakeTheory.Tori.colourSheaf`: the sheaf, with `SatakeTheory.Tori.sectionMap_colourSheaf`.
* `SatakeTheory.Tori.toParts_acting`: the value of a tuple with this colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeAction (fibreSheaf sheaf_ext)
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.Tori

/-- One Hecke colour beside a module. -/
abbrev besideColour (s : ℕ) : HeckeActionOperad.{u + 1} := withModule (heckeObject 0).points s

/-- The identity of its colour. -/
abbrev actingColour (s : ℕ) : KeptOperation algebraEmbedding.{u + 1} :=
  ⟨besideColour s, besideColour s, 𝟙 _, (0 : Fin 1)⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The chains over the identity of a colour beside a module. -/
abbrev colourFibre (s : ℕ) : ClassicalPrestack k :=
  operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (actingColour s).whole

/-- Their dg points are the points over the identity of the colour. -/
abbrev colourSpaceIso (s : ℕ) :
    (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) ≅
      operationPoints (globalOperations χ hχ) (actingColour.{u} s).whole :=
  fibreSpaceIso (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG) (actingColour.{u} s).whole

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

variable (χ hχ) in
/-- The value of a colour on the points over its identity beside a module. -/
def actingValue (s : ℕ) :
    operationPoints (globalOperations χ hχ) (actingColour.{u} s).whole ⟶ moduleFamily k :=
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (actingColour s)
  keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (actingColour s) ⟨_, v₀, hv₀⟩ (colourPart 0) rfl

/-- The value of a colour is a sheaf on the chains over its identity. -/
theorem exists_sectionMap_eq (s : ℕ) :
    ∃ V : (Prestack.QCoh (colourFibre hG s).deRham : SSet.{u + 1}) _⦋0⦌,
      Prestack.sectionMap _ V = (colourSpaceIso hG s).hom ≫ actingValue χ hχ hv₀ s := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (actingColour.{u} s)
  exact exists_sheaf_eq_map (colourSpaceIso hG s).hom (fibreSpaceIso_hom_base _
      (existsUnique_factor_of_leftFibrations hG) _ _ _)
    (keptValue_proj algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (actingColour s)
        ⟨_, v₀, hv₀⟩ (colourPart 0) rfl (colourPart_toFinPtd 0))
    (isCoCartesianEdge_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (actingColour s) ⟨_, v₀, hv₀⟩ (colourPart 0) rfl)

/-- **The sheaf of a colour** on the chains over its identity. -/
def colourSheaf (s : ℕ) : (Prestack.QCoh (colourFibre hG s).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (exists_sectionMap_eq hG hv₀ s).choose

/-- Its modules are the value of the colour. -/
theorem sectionMap_colourSheaf (s : ℕ) : Prestack.sectionMap _ (colourSheaf hG hv₀ s) =
    (colourSpaceIso hG s).hom ≫ actingValue χ hχ hv₀ s :=
  (exists_sectionMap_eq hG hv₀ s).choose_spec

section Values

variable {s : ℕ} {a₀ : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (ComposableArrows.mk₀ (besideColour.{u} s))) _⦋0⦌}
  (ha₀ : (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ a₀) =
    (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (op ⦋0⦌)))

include ha₀ in
/-- **A tuple with the given colour has its value there.** -/
theorem toParts_acting :
    Sections.toParts (globalOperations χ hχ) (ComposableArrows.mk₀ (besideColour.{u} s))
      (algebraEmbedding.toFun (besideColour.{u} s) (0 : Fin 1)) ≫ sectionValue a₀ =
        actingValue χ hχ hv₀ s := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (actingColour.{u} s)
  obtain ⟨s₀, hs₀, h, hv⟩ := exists_toFamily_app_eq a₀
  rw [h] at ha₀
  have key := comp_eq_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (actingColour s)
    ⟨_, v₀, hv₀⟩ (colourPart 0) rfl (fun _ _ e => colourOperation_whole_injective e)
    (eq_colourPart 0) (⟨_, s₀, hs₀⟩ : CorrespondenceSimplex (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k) (op ⦋0⦌)) (𝟙 _)
    (ha₀.trans (ConcreteCategory.congr_hom ((correspondenceFamily _ _ _).map_id (op ⦋0⦌)) _).symm)
    (toPoints (globalOperations χ hχ) _
      (tuplePart (algebraEmbedding.toFun (besideColour.{u} s) (0 : Fin 1))))
    ((congrArg (· ≫ _) (toPoints_snd _)).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _)))
  refine (hv _).symm.trans (key.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)))
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (pullback.lift_snd _ _ _).trans ((toPoints_snd _).trans (Category.id_comp _).symm)


end Values

end SatakeTheory.Tori

end
