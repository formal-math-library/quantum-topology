import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.CategoryTheory.PositivitySpanClasses

/-!
# Reflection positive theories as classes of maps of spans

A target `X` gives a span `X^γ ← X^γ → Ω^σ (X ∧ S¹)` of `ℤ/2`-spectra. The components of the space
of reflection positive theories are the maps from the span of dimension `n` to that of the target
in the homotopy category of spans; on the stable span these are the stable theories.

## Main definitions

* `SymmetryType.Stabilization.targetSpan X`: the span of a target.
* `SymmetryType.Stabilization.ReflectionLift.SpanTheoryClasses L J`: the classes of maps of spans.
* `SymmetryType.Stabilization.ReflectionLift.comparisonMap L u`: the stable class `u`, read on the
  stable span and restricted to dimension `n`.
* `SymmetryType.Stabilization.ReflectionLift.SpanDeformationClasses L E`: the classes whose bulk
  component factors through the map of the exponential sequence `E`.
-/

open CategoryTheory

noncomputable section

/-- The classes of maps of spans of `ℤ/2`-spectra whose component on the bulk factors through a
class `δ : Z → bulk` into the bulk of the target: the image of `π₀` of the homotopy pullback of the
maps into `Z` and the maps of spans, over the maps of the bulks, among the classes of maps of
spans. -/
def PositivitySpan.bulkImage {X Y : PositivitySpan GSpectrum.signLoopFunctor}
    {Z : GSpectrum.{0} ℤˣ} (δ : GSpectrum.BorelHomotopyClasses Z Y.bulk) :
    Set (PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences X Y) :=
  {x | ∃ F : GSpectrum.BorelHomotopyClasses X.bulk Z, F ≫ δ = PositivitySpan.toBulk x}

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The span of a target `X`: bulk and boundary `X^γ`, positive object `X ∧ S¹`. -/
def targetSpan (X : SequentialSpectrum.{0}) : PositivitySpan GSpectrum.signLoopFunctor where
  bulk := ((GSpectrum.trivial ℤˣ).obj X).gammaTwist
  boundary := ((GSpectrum.trivial ℤˣ).obj X).gammaTwist
  positive := X.suspension
  incl := 𝟙 _
  proj := gammaTwistToSignLoop X

/-- The map from the span of a target to the constant span on its suspension, whose components at
bulk and boundary are the twisting map. -/
def targetSpanToConstant (X : SequentialSpectrum.{0}) :
    targetSpan X ⟶ PositivitySpan.constant GSpectrum.signLoopFunctor X.suspension where
  bulk := (targetSpan X).proj
  boundary := (targetSpan X).proj
  positive := 𝟙 _
  incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
  proj_comm := congrArg ((targetSpan X).proj ≫ ·) (GSpectrum.signLoopFunctor.map_id _)

/-- In the homotopy category of spans the span of a target is the constant span on its
suspension. -/
def targetSpanIso (X : SequentialSpectrum.{0}) :
    (PositivitySpan.weakEquivalences GSpectrum.signLoopFunctor
        (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences).Q.obj (targetSpan X) ≅
      (PositivitySpan.weakEquivalences GSpectrum.signLoopFunctor
        (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences).Q.obj
          (PositivitySpan.constant GSpectrum.signLoopFunctor X.suspension) :=
  Localization.Construction.wIso (targetSpanToConstant X)
    ⟨borelWeakEquivalences_gammaTwistToSignLoop X, borelWeakEquivalences_gammaTwistToSignLoop X,
      MorphismProperty.id_mem _ _⟩

/-- Classes into the span of a target are their positive components, on a span whose leg to the
bulk is a weak equivalence. -/
theorem bijective_toPositive_targetSpan {S : PositivitySpan GSpectrum.signLoopFunctor}
    (hS : GSpectrum.borelWeakEquivalences ℤˣ S.incl) (X : SequentialSpectrum.{0}) :
    Function.Bijective (PositivitySpan.toPositive :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences S (targetSpan X) → _) := by
  have hF : ∀ ⦃A B : SequentialSpectrum.{0}⦄ (g : A ⟶ B),
      SequentialSpectrum.weakEquivalences g →
      GSpectrum.borelWeakEquivalences ℤˣ (GSpectrum.signLoopFunctor.map g) :=
    fun A B g hg => (SequentialSpectrum.weakEquivalences_loopMap_iff g).2 hg
  have e : (PositivitySpan.toPositive :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences S (targetSpan X) → _) =
      PositivitySpan.toPositive ∘ ((Iso.refl _).homCongr (targetSpanIso X)) := funext fun y =>
    Eq.symm ((congrArg PositivitySpan.toPositive (Category.id_comp _)).trans
      ((PositivitySpan.toPositive_comp _ _).trans
        ((congrArg (PositivitySpan.toPositive y ≫ ·)
          ((PositivitySpan.toPositive_map (targetSpanToConstant X)).trans
            (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _))))
  rw [e]
  exact (PositivitySpan.bijective_toPositive hF hS X.suspension).comp
    ((Iso.refl _).homCongr (targetSpanIso X)).bijective

namespace ReflectionLift

variable (L : T.ReflectionLift)

/-- The morphisms, in the localization of spans at componentwise weak equivalences, from the span of
dimension `n = m + 1` to that of the target `Σ^{n+1} J`. -/
abbrev SpanTheoryClasses (J : SequentialSpectrum.{0}) : Type 1 :=
  PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
    (L.span 0) (targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J))

/-- The bijection from the classes on the stable span to the stable theories: a class is its
positive component, as the leg to the bulk is an equivalence, and the shift `MTH ∧ S¹ → MTH[1]`
and the suspension are equivalences. -/
def stableClassesEquiv (J' : SequentialSpectrum.{0}) :
    PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.stableSpan (targetSpan J') ≃
      SequentialSpectrum.HomotopyClasses T.madsenTillmann J' :=
  (Equiv.ofBijective PositivitySpan.toPositive
      (bijective_toPositive_targetSpan L.borelWeakEquivalences_stableSpan_incl J')).trans
    (((Localization.Construction.wIso T.madsenTillmannShift
        T.weakEquivalences_madsenTillmannShift).symm.homCongr (Iso.refl _)).trans
      ((Functor.FullyFaithful.ofFullyFaithful SequentialSpectrum.hoSuspension.{0}).homEquiv
        (X := SequentialSpectrum.toHomotopyCategory.obj T.madsenTillmann)
        (Y := SequentialSpectrum.toHomotopyCategory.obj J')).symm)

/-- The map that (8.18) induces on classes: the stable class is read on the stable span and
restricted to dimension `n`. -/
def comparisonMap {J' : SequentialSpectrum.{0}}
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann J') :
    PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
      (L.span 0) (targetSpan J') :=
  PositivitySpan.restrict L.stageToStableSpan ((L.stableClassesEquiv _).symm u)

/-- The class `x` of maps of spans is the image of the stable class `u`. -/
def IsSpanComparisonClass {J : SequentialSpectrum.{0}}
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann
      (SequentialSpectrum.suspension^[m + 1 + 1] J))
    (x : L.SpanTheoryClasses J) : Prop :=
  L.comparisonMap u = x

/-- The classes of maps of spans whose component on the bulk factors through the map of the
exponential sequence `E`. -/
def SpanDeformationClasses {J : SequentialSpectrum.{0}}
    (E : GSpectrum.RealExponentialSequence J (m + 1 + 1)) : Set (L.SpanTheoryClasses J) :=
  PositivitySpan.bulkImage (Y := targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J))
    E.toContinuous

end ReflectionLift

end SymmetryType.Stabilization
