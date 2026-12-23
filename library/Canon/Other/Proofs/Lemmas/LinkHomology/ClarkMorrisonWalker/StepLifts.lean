import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnCycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.OrientedValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepMaps

/-!
# Steps of movies are lifts of normalised classes

Let comparisons of drawn diagrams forget marks at every state and be twisted by the winding colour
at the oriented resolution. A disoriented map of a step that is a lift of a formal one up to a unit
and has value one at the oriented resolutions is then the lift of the normalised class. This holds
of relabellings, births, deaths and saddles that keep the winding colour; granted it of Reidemeister
moves, it holds of their inverses, as values multiply where colours are kept.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.KeepsColours.eq_right`;
* `Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isLiftUpToUnit`;
* `Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_keepsColours`;
* `Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep`.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram normalised changeRingHom normalised_comp normalised_congr)

namespace LinkHomology.ReidemeisterMove

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' C' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' l' : PointColouring D'}

/-- A move carries one canonical colouring to at most one. -/
theorem KeepsColours.eq_right {m : ReidemeisterMove D D'}
    (hD' : (ofLinkDiagram D').IsPlanar) (h : m.KeepsColours k k') (h' : m.KeepsColours k l')
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k')
    (hl' : IsCanonicalColour D' C' l') : k' = l' := by
  cases m with
  | one M => exact M.colour_unique hD' hk' hl' fun p => (h p).trans (h' p).symm
  | two M => exact ReidemeisterTwoData.AgreesOffBigon.eq_right h h' hk.toIsColoured hk' hl'
  | three M => exact ReidemeisterThreeData.AgreesOffTriangle.eq_right h h' hk hk' hl'
  | mirrorThree M =>
    exact (mirrorPoint_surjective D').injective_comp_right
      (ReidemeisterThreeData.AgreesOffTriangle.eq_right h h'
        (isCanonicalColour_mirror_iff.2 hk) (isCanonicalColour_mirror_iff.2 hk')
        (isCanonicalColour_mirror_iff.2 hl'))

/-- The pairings of a move and of its inverse multiply to one where the colours are kept. -/
theorem colourPairing_comp_inverse {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} {m : ReidemeisterMove D D'}
    {B : (ofLinkDiagram D).Layer 0} {B' : (ofLinkDiagram D').Layer 0}
    (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')
    (h : m.KeepsColours k k') {φ : _} (hφ : m.IsFormalMoveMap ℤ hD hD' φ)
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD) :
    colourPairing (hk.colourCycle hD) (hk.colourCycle hD) (φ ≫ ψ) =
      colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') φ *
        colourPairing (hk'.colourCycle hD') (hk.colourCycle hD) ψ :=
  hk.colourPairing_comp hk' hk φ ψ fun _ _ hl hne _ =>
    ((h.eq_right hD' (hφ.keepsColours hk hl hne) hk hk' hl)).symm

end LinkHomology.ReidemeisterMove

namespace ClarkMorrisonWalker

variable {D D' : LinkDiagram} {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}

/-- The value of a map at the first colours between the oriented resolutions is one. -/
def HasValueOne (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  homColour (X := ⟨disorientedSmoothing D (ofLinkDiagram D).orientedLayer.1,
      stateShift D (ofLinkDiagram D).orientedLayer.1⟩)
    (Y := ⟨disorientedSmoothing D' (ofLinkDiagram D').orientedLayer.1,
      stateShift D' (ofLinkDiagram D').orientedLayer.1⟩)
    (fun _ => false) (fun _ => false)
    (φ.f 0 (ofLinkDiagram D).orientedLayer (ofLinkDiagram D').orientedLayer) = 1

variable {κ : ∀ X : DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram}
  (hκ : ∀ X : DrawnDiagram, (∀ B, (κ X).IsColouredAt (windingColour X) B) ∧
    (κ X).IsTwistedAt (ofLinkDiagram X.diagram).orientedLayer.1 (windingCycle X).colour)
  {X Y : DrawnDiagram} {hX : IsSquareZero GaussianInt gaussianUnitI X.diagram}
  {hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram}

include hκ

/-- A lift up to a unit with value one is the lift of the normalised class of any formal map
homotopic to that lifted. -/
theorem quotient_map_eq_liftClass_windingCycle
    {ψ : (ofLinkDiagram X.diagram).bracket ℤ X.drawing.isPlanar_ofLinkDiagram ⟶
      (ofLinkDiagram Y.diagram).bracket ℤ Y.drawing.isPlanar_ofLinkDiagram}
    {φ₀ : _} {φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY}
    (H : Homotopy φ₀ (changeRingHom (Int.castRingHom GaussianInt) ψ))
    (hl : (κ X).IsLiftUpToUnit (κ Y) φ₀ φ) (hone : HasValueOne φ) :
    (HomotopyCategory.quotient _ _).map φ =
      (κ X).liftClass (κ Y) (normalised (windingCycle X) (windingCycle Y) ψ) :=
  haveI : IsEmpty (disorientedSmoothing X.diagram (windingCycle X).index.1).Mark :=
    isEmpty_mark_orientedLayer
  haveI : IsEmpty (disorientedSmoothing Y.diagram (windingCycle Y).index.1).Mark :=
    isEmpty_mark_orientedLayer
  FormalComparison.quotient_map_eq_liftClass_normalised_of_value (a := windingCycle X)
    (a' := windingCycle Y) (hκ X).2 (hκ Y).2 (hl.congr H) hone

/-- A map of a step that is a lift up to a unit and has value one is the lift of a normalised
class of the step. -/
theorem exists_isNormalisedStep_of_isLiftUpToUnit {s : MovieStep X.diagram Y.diagram} {φ₀ : _}
    (hφ₀ : s.IsFormalStepMap GaussianInt X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram φ₀)
    {φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY}
    (hl : (κ X).IsLiftUpToUnit (κ Y) φ₀ φ) (hone : HasValueOne φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle X Y s n ∧
      (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n := by
  obtain ⟨ψ, hψ⟩ := s.exists_isFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram
  obtain ⟨H⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy hφ₀
    (hψ.changeRing (Int.castRingHom GaussianInt))
  exact ⟨_, ⟨ψ, hψ, rfl⟩, quotient_map_eq_liftClass_windingCycle hκ H hl hone⟩

/-- If maps of moves that keep colours are lifts up to units with value one, maps of their
inverses are lifts of normalised classes. -/
theorem exists_isNormalisedStep_unmove {m : ReidemeisterMove Y.diagram X.diagram}
    (hkeep : m.KeepsColours (windingColour Y) (windingColour X))
    (hm : ∀ φ : disorientedComplex Y.diagram hY ⟶ disorientedComplex X.diagram hX,
      m.IsDisorientedMoveMap φ → (∃ φ₀, m.IsFormalMoveMap GaussianInt
        Y.drawing.isPlanar_ofLinkDiagram X.drawing.isPlanar_ofLinkDiagram φ₀ ∧
          (κ Y).IsLiftUpToUnit (κ X) φ₀ φ) ∧ HasValueOne φ)
    {ψ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY}
    (hψ : m.IsDisorientedInverseMoveMap ψ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle X Y (.unmove m) n ∧
      (HomotopyCategory.quotient _ _).map ψ = (κ X).liftClass (κ Y) n := by
  obtain ⟨φ, hφ, ⟨H₁⟩, ⟨H₂⟩⟩ := hψ
  obtain ⟨⟨φ₀, hφ₀, hl⟩, hone⟩ := hm φ hφ
  obtain ⟨χ, hχ⟩ := (MovieStep.move m).exists_isFormalStepMap ℤ Y.drawing.isPlanar_ofLinkDiagram
    X.drawing.isPlanar_ofLinkDiagram
  obtain ⟨χ', hχ'⟩ := (MovieStep.unmove m).exists_isFormalStepMap ℤ
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
  obtain ⟨H₀⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy (s := MovieStep.move m) hφ₀
    (hχ.changeRing (Int.castRingHom GaussianInt))
  have e := quotient_map_eq_liftClass_windingCycle hκ H₀ hl hone
  obtain ⟨K⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp (m := m) hχ hχ'
  have hn : normalised (windingCycle Y) (windingCycle X) χ ≫
      normalised (windingCycle X) (windingCycle Y) χ' = 𝟙 _ := by
    refine ((normalised_comp χ χ' (ReidemeisterMove.colourPairing_comp_inverse
      (isCanonicalColour_windingColour Y) (isCanonicalColour_windingColour X) hkeep hχ χ')
      ).symm.trans (normalised_congr (.inl ⟨K⟩))).trans ?_
    exact LinkCobordism.normalised_id (col := windingCycle) Y
  refine ⟨_, ⟨χ', hχ', rfl⟩, ?_⟩
  calc (HomotopyCategory.quotient _ _).map ψ
      = (HomotopyCategory.quotient _ _).map ψ ≫ (κ Y).liftClass (κ Y)
          (normalised (windingCycle Y) (windingCycle X) χ ≫
            normalised (windingCycle X) (windingCycle Y) χ') := by
        rw [hn, FormalComparison.liftClass_id, Category.comp_id]
    _ = (HomotopyCategory.quotient _ _).map (ψ ≫ φ) ≫ (κ X).liftClass (κ Y)
          (normalised (windingCycle X) (windingCycle Y) χ') := by
        rw [← FormalComparison.liftClass_comp (κ Y) (κ X) (κ Y), ← e, Functor.map_comp,
          Category.assoc]
    _ = _ := by
        rw [HomotopyCategory.eq_of_homotopy _ _ H₂, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A relabelling that keeps colours maps to the lift of a normalised class. -/
theorem exists_isNormalisedStep_relabel
    {M : D.Relabelling D'} {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
    {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI D'}
    (hkeep : (MovieStep.relabel M).KeepsColours (windingColour ⟨L, D, V⟩)
      (windingColour ⟨L', D', V'⟩))
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (MovieStep.relabel M).IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle ⟨L, D, V⟩ ⟨L', D', V'⟩
        (MovieStep.relabel M) n ∧
      (HomotopyCategory.quotient _ _).map φ =
        (κ ⟨L, D, V⟩).liftClass (κ ⟨L', D', V'⟩) n := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨φ₀, hφ₀, hl⟩ := FormalComparison.exists_isLiftUpToUnit_relabel hω h2 M
    (isCanonicalColour_windingColour ⟨L, D, V⟩) (isCanonicalColour_windingColour ⟨L', D', V'⟩)
    hkeep (hκ ⟨L, D, V⟩).1 (hκ ⟨L', D', V'⟩).1 hφ
  exact exists_isNormalisedStep_of_isLiftUpToUnit hκ hφ₀ hl (homColour_eq_one_of_relabel hφ
    (a := (ofLinkDiagram D).orientedLayer) (a' := (ofLinkDiagram D').orientedLayer)
    (isOrientedState_orientedState D) (isOrientedState_orientedState D'))

/-- A birth that keeps colours maps to the lift of a normalised class. -/
theorem exists_isNormalisedStep_birth
    {L L' : Link} {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI D.addCircle}
    (hkeep : (MovieStep.birth D).KeepsColours (windingColour ⟨L, D, V⟩)
      (windingColour ⟨L', D.addCircle, V'⟩))
    {φ : disorientedComplex D h ⟶ disorientedComplex D.addCircle h'}
    (hφ : (MovieStep.birth D).IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle ⟨L, D, V⟩ ⟨L', D.addCircle, V'⟩
        (MovieStep.birth D) n ∧
      (HomotopyCategory.quotient _ _).map φ =
        (κ ⟨L, D, V⟩).liftClass (κ ⟨L', D.addCircle, V'⟩) n := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨φ₀, hφ₀, hl⟩ := FormalComparison.exists_isLiftUpToUnit_birth hω h2
    (isCanonicalColour_windingColour ⟨L, D, V⟩)
    (isCanonicalColour_windingColour ⟨L', D.addCircle, V'⟩)
    hkeep (hκ ⟨L, D, V⟩).1 (hκ ⟨L', D.addCircle, V'⟩).1 hφ
  exact exists_isNormalisedStep_of_isLiftUpToUnit hκ hφ₀ hl (homColour_eq_one_of_sameState
    (D := D) (D' := D.addCircle) (join := MovieStep.birthJoin D) rfl hφ (fun _ => rfl)
    (a := (ofLinkDiagram D).orientedLayer) (a' := (ofLinkDiagram D.addCircle).orientedLayer)
    (isOrientedState_orientedState D) (isOrientedState_orientedState D.addCircle))

/-- A death that keeps colours maps to the lift of a normalised class. -/
theorem exists_isNormalisedStep_death
    {L L' : Link} {V : D'.addCircle.Drawing L} {V' : D'.Drawing L'}
    {h : IsSquareZero GaussianInt gaussianUnitI D'.addCircle}
    {h' : IsSquareZero GaussianInt gaussianUnitI D'}
    (hkeep : (MovieStep.death D').KeepsColours (windingColour ⟨L, D'.addCircle, V⟩)
      (windingColour ⟨L', D', V'⟩))
    {φ : disorientedComplex D'.addCircle h ⟶ disorientedComplex D' h'}
    (hφ : (MovieStep.death D').IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle ⟨L, D'.addCircle, V⟩ ⟨L', D', V'⟩
        (MovieStep.death D') n ∧
      (HomotopyCategory.quotient _ _).map φ =
        (κ ⟨L, D'.addCircle, V⟩).liftClass (κ ⟨L', D', V'⟩) n := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨φ₀, hφ₀, hl⟩ := FormalComparison.exists_isLiftUpToUnit_death hω h2
    (isCanonicalColour_windingColour ⟨L', D', V'⟩)
    (isCanonicalColour_windingColour ⟨L, D'.addCircle, V⟩)
    hkeep (hκ ⟨L', D', V'⟩).1 (hκ ⟨L, D'.addCircle, V⟩).1 hφ
  exact exists_isNormalisedStep_of_isLiftUpToUnit hκ hφ₀ hl (homColour_eq_one_of_sameState
    (D := D'.addCircle) (D' := D') (join := MovieStep.deathJoin D') rfl hφ (fun _ => rfl)
    (a := (ofLinkDiagram D'.addCircle).orientedLayer) (a' := (ofLinkDiagram D').orientedLayer)
    (isOrientedState_orientedState D'.addCircle) (isOrientedState_orientedState D'))

/-- A saddle that keeps colours maps to the lift of a normalised class. -/
theorem exists_isNormalisedStep_saddle
    {band : D.SaddleBand} {L L' : Link} {V : D.Drawing L} {V' : (D.saddle band).Drawing L'}
    {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI (D.saddle band)}
    (hkeep : (MovieStep.saddle D band).KeepsColours (windingColour ⟨L, D, V⟩)
      (windingColour ⟨L', (D.saddle band), V'⟩))
    {φ : disorientedComplex D h ⟶ disorientedComplex (D.saddle band) h'}
    (hφ : (MovieStep.saddle D band).IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle ⟨L, D, V⟩ ⟨L', (D.saddle band), V'⟩
        (MovieStep.saddle D band) n ∧
      (HomotopyCategory.quotient _ _).map φ =
        (κ ⟨L, D, V⟩).liftClass (κ ⟨L', (D.saddle band), V'⟩) n := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨φ₀, hφ₀, hl⟩ := FormalComparison.exists_isLiftUpToUnit_saddle hω h2 band
    (isCanonicalColour_windingColour ⟨L, D, V⟩)
    (isCanonicalColour_windingColour ⟨L', D.saddle band, V'⟩)
    (fun p => hkeep p _ (.inl rfl)) (fun p q hp hq => hkeep p q (.inr ⟨hp, hq⟩))
    (hκ ⟨L, D, V⟩).1 (hκ ⟨L', D.saddle band, V'⟩).1 hφ
  exact exists_isNormalisedStep_of_isLiftUpToUnit hκ hφ₀ hl (homColour_eq_one_of_sameState
    (D := D) (D' := D.saddle band) (join := MovieStep.saddleJoin band) rfl hφ (fun _ => rfl)
    (a := (ofLinkDiagram D).orientedLayer) (a' := (ofLinkDiagram (D.saddle band)).orientedLayer)
    (isOrientedState_orientedState D) (isOrientedState_orientedState (D.saddle band)))

/-- **Maps of steps that keep the winding colour are lifts of normalised classes**, if maps of
such moves are lifts up to units with value one. -/
theorem exists_isNormalisedStep_of_keepsColours
    (hmove : ∀ (X Y : DrawnDiagram) (h : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (m : ReidemeisterMove X.diagram Y.diagram),
      m.KeepsColours (windingColour X) (windingColour Y) →
        ∀ φ : disorientedComplex X.diagram h ⟶ disorientedComplex Y.diagram h',
          m.IsDisorientedMoveMap φ → (∃ φ₀, m.IsFormalMoveMap GaussianInt
            X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ₀ ∧
              (κ X).IsLiftUpToUnit (κ Y) φ₀ φ) ∧ HasValueOne φ)
    {s : MovieStep X.diagram Y.diagram}
    (hkeep : s.KeepsColours (windingColour X) (windingColour Y))
    {φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY}
    (hφ : s.IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle X Y s n ∧
      (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n := by
  obtain ⟨L, D, V⟩ := X
  obtain ⟨L', D', V'⟩ := Y
  cases s with
  | relabel M => exact exists_isNormalisedStep_relabel hκ hkeep hφ
  | move m =>
    obtain ⟨⟨φ₀, hφ₀, hl⟩, hone⟩ := hmove _ _ _ _ m hkeep φ hφ
    exact exists_isNormalisedStep_of_isLiftUpToUnit hκ (s := MovieStep.move m) hφ₀ hl hone
  | unmove m => exact exists_isNormalisedStep_unmove hκ hkeep (hmove _ _ _ _ m hkeep) hφ
  | birth => exact exists_isNormalisedStep_birth hκ hkeep hφ
  | death => exact exists_isNormalisedStep_death hκ hkeep hφ
  | saddle _ band => exact exists_isNormalisedStep_saddle hκ hkeep hφ

/-- **Maps of the steps of movies are lifts of normalised classes**, if maps of moves that keep
colours are lifts up to units with value one. -/
theorem exists_isNormalisedStep_of_isMovieStep
    (hmove : ∀ (X Y : DrawnDiagram) (h : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (m : ReidemeisterMove X.diagram Y.diagram),
      m.KeepsColours (windingColour X) (windingColour Y) →
        ∀ φ : disorientedComplex X.diagram h ⟶ disorientedComplex Y.diagram h',
          m.IsDisorientedMoveMap φ → (∃ φ₀, m.IsFormalMoveMap GaussianInt
            X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ₀ ∧
              (κ X).IsLiftUpToUnit (κ Y) φ₀ φ) ∧ HasValueOne φ)
    (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt gaussianUnitI X.diagram)
    (hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
    (s : MovieStep X.diagram Y.diagram) (hs : s.IsMovieStep)
    (φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY)
    (hφ : s.IsDisorientedStepMap φ) :
    ∃ n, LinkCobordism.IsNormalisedStep windingCycle X Y s n ∧
      (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n := by
  obtain ⟨L₀, L₁, T, a, b, hab, hsub, hL, hL', hsw⟩ := hs
  exact exists_isNormalisedStep_of_keepsColours hκ hmove
    (hsw.keepsColours_windingColour hab hsub hL hL') hφ

end ClarkMorrisonWalker

end Canon

end
