/-
Realised extensions in a given ratio are twisted equivalent.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.GradedExtension.FrameTwist
import Canon.Lemmas.TensorCat.GradedExtension.TwistRatio
import Canon.Lemmas.TensorCat.GradedExtension.TwistUnit

/-!
# A ratio is a twist

The comparisons of a realised extension make it an extension with a frame over the products of
the lift.  So realised extensions in the ratio `ω`, a unital cocycle, are related by the functor
of a change of frame, a twisted equivalence.

* `TensorCat.RealisedExtension.HasRatio.nonempty_twistEquiv`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

namespace RealisedExtension

/-- Comparisons make a realised extension a frame over the products of the lift. -/
def frame (R : RealisedExtension S T) (κ : R.Comparisons) :
    R.extension.Frame fun p => GradedExtension.Realisation.liftComposite S T p where
  map := R.realisation.comp
  full := R.realisation.comp_full
  faithful := R.realisation.comp_faithful
  essImage := R.realisation.comp_essImage
  cmp := κ

/-- Realised extensions in the ratio `ω` are twisted equivalent by `ω`. -/
theorem HasRatio.nonempty_twistEquiv [Finite G] {R R' : RealisedExtension S T}
    {ω : G → G → G → kˣ} (hω : IsUnitalCocycle ω) (h : R.HasRatio R' ω) :
    Nonempty (TwistEquiv ω R R') := by
  obtain ⟨κ', e⟩ := h R.comparisons
  obtain ⟨t, η, -, hl, hr⟩ := (R.frame R.comparisons).exists_twistedEquiv (R'.frame κ')
    hω.map_one_left hω.map_one_mid e
  have := t.isEquivalence
  have hu := t.toTensorator.exists_unit_laws t.inclIso t.inclIso_tensor
    fun g => ⟨hω.map_one_left 1 g, hω.map_one_right g 1⟩
  exact ⟨{
    functor := t.functor
    isRightExactLinear := t.isRightExactLinear
    isEquivalence := t.isEquivalence
    map_component := t.map_component
    tensorIso := t.tensorIso
    tensorIso_naturality := t.tensorIso_naturality
    tensorIso_assoc := t.tensorIso_assoc
    exists_unitIso := hu
    inclIso := t.inclIso
    inclIso_tensor := t.inclIso_tensor
    exists_compIso := fun g => ⟨η g, hl g, hr g⟩
    isNormalised := ⟨hω.isCocycle, hω.map_one_mid⟩ }⟩

end RealisedExtension

end TensorCat

end
