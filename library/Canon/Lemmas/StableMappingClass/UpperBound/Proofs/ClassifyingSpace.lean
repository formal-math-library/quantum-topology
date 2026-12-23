import Canon.CobordismProgram.CobordismCategory.Proofs.ClassifyingSpace
import Canon.StableMappingClass.PositiveBoundary.Proofs.Deformation
import Canon.Lemmas.StableMappingClass.TimeBounded.Proofs.Category

/-!
# The classifying space of the families with bounded times is a shifted infinite loop space

## Main results

* `StableMappingClass.UpperBound.areWeaklyEquivalent_boundedNerve`
-/

open CategoryTheory Bundle HigherCat CobordismProgram CobordismProgram.Bisimplicial
  StableMappingClass.PositiveBoundary StableMappingClass.TimeBounded

noncomputable section

namespace StableMappingClass.UpperBound

/-- **The diagonal of the nerve of the families with bounded times is weakly equivalent to the
shifted infinite loop space of the Madsen–Tillmann spectrum.** -/
theorem areWeaklyEquivalent_boundedNerve {d : ℕ} (hd : 2 ≤ d) {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj
        (diag.obj (boundedNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d)))
      ((Functor.const (Discrete PUnit.{1})).obj
        (infiniteLoop.obj (spectrumShift (madsenTillmann θ) 1))) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _
      ⟨(Functor.const (Discrete PUnit.{1})).map
        (boundedClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ≫
          positiveClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d),
        fun _ => (isWeakEquivalence_boundedClassifyingMap _ _ d).comp
          (isWeakEquivalence_positiveClassifyingMap θ hd)⟩)
    (cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop_proved (one_le_two.trans hd) θ)

end StableMappingClass.UpperBound
