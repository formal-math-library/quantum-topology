/-
Twisted equivalences with central structures as functors of crossed extensions.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCompare

/-!
# Twisted equivalences of the underlying extensions

A twisted equivalence of the graded extensions under two crossed extensions that carries the
central structures to each other is a tensorator between the crossed categories carrying the
braidings of the objects of degree one to the same; with trivial twist it is an equivalence of
crossed extensions, and every such equivalence gives one.

* `TensorCat.GradedExtension.TwistedEquiv.crossedTensorator`: the tensorator.
* `TensorCat.BraidedGCrossedExtension.isEquivalent_iff_exists_twistedEquiv`: the criterion.
* `TensorCat.GradedExtension.CentralStructure.carriesCentral_crossedExtension`: the central
  structure of the crossed extension of a central structure is that structure.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {ω : G → G → G → kˣ}

namespace GradedExtension.TwistedEquiv

variable {X Y : BraidedGCrossedExtension k G C.carrier}

/-- The tensorator of a twisted equivalence of the underlying extensions. -/
@[reducible]
def crossedTensorator (e : TwistedEquiv ω X.gradedExtension Y.gradedExtension) :
    BraidedGCrossed.Tensorator ω X.total.crossed Y.total.crossed where
  functor := e.functor
  additive := e.isRightExactLinear.1
  linear := e.isRightExactLinear.2.1
  isEquivalence := e.isEquivalence
  map_component := e.map_component
  tensorIso := e.tensorIso
  tensorIso_naturality := e.tensorIso_naturality
  tensorIso_assoc := e.tensorIso_assoc

/-- If it carries the central structures to each other it carries the braidings of the objects of
degree one to the same. -/
theorem crossedTensorator_carriesTrivialBraiding
    {e : TwistedEquiv ω X.gradedExtension Y.gradedExtension}
    (he : e.CarriesCentral X.centralStructure Y.centralStructure) :
    e.crossedTensorator.CarriesTrivialBraiding := fun U hU Z => by
  have h : (e.tensorIso Z U).inv ≫
        (Y.total.crossed.trivialBraiding _ (e.map_component 1 U hU) (e.functor.obj Z)).inv =
      e.functor.map (X.total.crossed.trivialBraiding U hU Z).inv ≫ (e.tensorIso U Z).inv :=
    he Z U hU
  rw [Iso.comp_inv_eq] at h
  change e.functor.map (X.total.crossed.trivialBraiding U hU Z).hom ≫ (e.tensorIso Z U).inv =
    (e.tensorIso U Z).inv ≫ (Y.total.crossed.trivialBraiding _ (e.map_component 1 U hU) _).hom
  rw [h]
  simp

end GradedExtension.TwistedEquiv

namespace BraidedGCrossedExtension

variable {X Y : BraidedGCrossedExtension k G C.carrier}

/-- Crossed extensions are equivalent exactly when the underlying extensions are related by a
twisted equivalence with trivial twist carrying the central structures to each other. -/
theorem isEquivalent_iff_exists_twistedEquiv
    (a' : ∀ g, Grading.Anchor k Y.total.crossed.grading g) :
    X.IsEquivalent Y ↔ ∃ e : GradedExtension.TwistedEquiv (fun _ _ _ => (1 : kˣ))
      X.gradedExtension Y.gradedExtension,
        e.CarriesCentral X.centralStructure Y.centralStructure := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Y.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := Y.total.carrier)
  constructor
  · rintro ⟨F, hF, θ, hθ⟩
    have hc := F.toTensorator.carriesTrivialBraiding_of_mapsBraiding (a' := a')
      (fun _ => ⟨rfl, rfl, rfl⟩) F.mapsBraiding
    refine ⟨{ functor := F.functor
              isRightExactLinear := ⟨F.isTensorFunctor.1, F.isTensorFunctor.2.1,
                F.isTensorFunctor.2.2.2.2⟩
              tensorIso := F.toTensorator.tensorIso
              tensorIso_naturality := F.toTensorator.tensorIso_naturality
              tensorIso_assoc := F.toTensorator.tensorIso_assoc
              isEquivalence := hF
              map_component := F.map_component
              inclIso := θ
              inclIso_tensor := fun b b' => ?_ }, fun Z U hU => ?_⟩
    · have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) b b'
      simp only [comp_μ, Category.assoc] at h
      exact h
    · change (F.toTensorator.tensorIso Z U).inv ≫
          (Y.total.crossed.trivialBraiding _ (F.map_component 1 U hU) (F.functor.obj Z)).inv =
        F.functor.map (X.total.crossed.trivialBraiding U hU Z).inv ≫
          (F.toTensorator.tensorIso U Z).inv
      rw [Iso.comp_inv_eq, Category.assoc, ← hc U hU Z, ← Functor.map_comp_assoc, Iso.inv_hom_id]
      simp
  · rintro ⟨e, he⟩
    exact isEquivalent_of_tensorator e.crossedTensorator (fun _ _ _ => rfl)
      (GradedExtension.TwistedEquiv.crossedTensorator_carriesTrivialBraiding he) a' e.inclIso
      e.inclIso_tensor

end BraidedGCrossedExtension

namespace GradedExtension.CentralStructure

variable {E E' : GradedExtension C G} {κ : E.CentralStructure} {κ' : E'.CentralStructure}
  (a : ∀ g, Grading.Anchor k E.grading g) (a' : ∀ g, Grading.Anchor k E'.grading g)
  [IsIdempotentComplete E.total.carrier] [IsIdempotentComplete E'.total.carrier]

omit [IsIdempotentComplete E'.total.carrier] in
/-- The inverse braiding with an object of degree one is the half-braiding. -/
theorem crossed_trivialBraiding_inv (κ : E.CentralStructure) (Z U : E.total.carrier)
    (hU : E.grading.component 1 U) :
    ((κ.crossed a).trivialBraiding U hU Z).inv = ((κ.σ Z).β U hU).hom := by
  rw [← cancel_epi ((κ.crossed a).trivialBraiding U hU Z).hom, Iso.hom_inv_id,
    κ.crossed_trivialBraiding a]
  exact (Iso.inv_hom_id _).symm

/-- An equivalence carrying central structures to each other does so for the central structures
of their crossed extensions. -/
theorem carriesCentral_crossedExtension {e : TwistedEquiv ω E E'}
    (he : e.CarriesCentral κ κ') :
    TwistedEquiv.CarriesCentral (E := (κ.crossedExtension a).gradedExtension)
      (E' := (κ'.crossedExtension a').gradedExtension) e
      (κ.crossedExtension a).centralStructure (κ'.crossedExtension a').centralStructure :=
  fun Z U hU =>
    ((congrArg ((e.tensorIso Z U).inv ≫ ·) (crossed_trivialBraiding_inv a' κ' _ _
        (e.map_component 1 U hU))).trans (he Z U hU)).trans
      (congrArg (fun f => e.functor.map f ≫ (e.tensorIso U Z).inv)
        (crossed_trivialBraiding_inv a κ Z U hU).symm)

end GradedExtension.CentralStructure

end TensorCat

end
