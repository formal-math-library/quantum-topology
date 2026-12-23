/-
Twisted equivalences of extensions and twisted equivalences of realised extensions.
-/
import Canon.Lemmas.TensorCat.GradedExtension.FrameTwist
import Canon.Lemmas.TensorCat.GradedExtension.TwistUnit
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateCochain

/-!
# Twisted equivalences with and without a lift

* `Published3.Links.TwistedEquivalence.equivSubtype`: for realised extensions the twisted
  equivalences of `TensorCat.RealisedExtension.TwistEquiv` are those of
  `TensorCat.GradedExtension.TwistedEquiv` that are compatible with the identifications with the
  lift, for normalised cocycles.
-/

noncomputable section

namespace Published3.Links.TwistedEquivalence

open TensorCat CategoryTheory MonoidalCategory

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
  {ω : G → G → G → kˣ} {R R' : RealisedExtension S T}

/-- A twisted equivalence of the underlying extensions is **compatible with the lift** when it
carries the identifications of the bimodule categories of the lift with the components to each
other, as bimodule functors up to isomorphism. -/
def IsCompatible (t : GradedExtension.TwistedEquiv ω R.extension R'.extension) : Prop :=
  ∃ η : ∀ g, GradedExtension.intoTotal (R.realisation.comp g) ⋙ t.functor ≅
      GradedExtension.intoTotal (R'.realisation.comp g),
    (∀ g c m, t.toTensorator.CarriesLeft η (fun c => t.inclIso.app c) g c m) ∧
      ∀ g m c, t.toTensorator.CarriesRight η (fun c => t.inclIso.app c) g m c

/-- **Twisted equivalences.**  For realised extensions and a normalised cocycle, the twisted
equivalences are the twisted equivalences of the underlying extensions that are compatible with
the lift; the isomorphism `𝟙 ≅ F 𝟙` is no further condition. -/
def equivSubtype :
    RealisedExtension.TwistEquiv ω R R' ≃
      {t : GradedExtension.TwistedEquiv ω R.extension R'.extension //
        groupCohomology.IsNormalizedMulCocycle₃ ω ∧ IsCompatible t} where
  toFun t := ⟨{
    functor := t.functor
    isRightExactLinear := t.isRightExactLinear
    tensorIso := t.tensorIso
    tensorIso_naturality := t.tensorIso_naturality
    tensorIso_assoc := t.tensorIso_assoc
    isEquivalence := t.isEquivalence
    map_component := t.map_component
    inclIso := t.inclIso
    inclIso_tensor := t.inclIso_tensor }, t.isNormalised,
    fun g => (t.exists_compIso g).choose, fun g => (t.exists_compIso g).choose_spec.1,
    fun g => (t.exists_compIso g).choose_spec.2⟩
  invFun t := {
    functor := t.1.functor
    isRightExactLinear := t.1.isRightExactLinear
    isEquivalence := t.1.isEquivalence
    map_component := t.1.map_component
    tensorIso := t.1.tensorIso
    tensorIso_naturality := t.1.tensorIso_naturality
    tensorIso_assoc := t.1.tensorIso_assoc
    exists_unitIso := by
      have := t.1.isEquivalence
      exact t.1.toTensorator.exists_unit_laws t.1.inclIso t.1.inclIso_tensor fun g =>
        ⟨t.2.1.map_one_fst 1 g, t.2.1.map_one_thd g 1⟩
    inclIso := t.1.inclIso
    inclIso_tensor := t.1.inclIso_tensor
    exists_compIso := fun g => ⟨t.2.2.choose g, t.2.2.choose_spec.1 g, t.2.2.choose_spec.2 g⟩
    isNormalised := t.2.1 }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.TwistedEquivalence

end
