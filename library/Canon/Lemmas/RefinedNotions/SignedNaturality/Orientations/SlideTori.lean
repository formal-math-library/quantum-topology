/-
The framed tori of the turns of a slide.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.SlideTurns

/-!
# Framed tori of a slide

The frames of the turns of a slide are on the tori of two families of parametrised circles.  The
tori know the circles only as sets, so the frames serve for every family with the same circles,
whatever the directions in which it runs round them.

## Main definitions and results

* `RefinedNotions.SignedNaturality.SlideTurns.tori`: the framed tori.
* `RefinedNotions.SignedNaturality.SlideTurns.hasSignRatio_tori`: their orientations rest.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality.SlideTurns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b : Fin d → Circle → S}
  {κ ς : Fin d} (T : SlideTurns a b κ ς) (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
  (hab : Crosses a b) {A : Fin d → Set S} (hA : range ∘ a = A) (t : ℝ)

/-- The framed tori at one time, for the circles `A` of the first family. -/
def tori : FramedTori (d := d) (torus A) (torus (range ∘ b)) :=
  hA ▸ (T.frames ha hb hab).tori ha hb t

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_tori : (T.tori ha hb hab hA t).ExtendsLocally := by
  subst hA
  exact (T.frames ha hb hab).extendsLocally_tori ha hb t

/-- The frames are coordinate frames. -/
theorem isCoordinateFrame_tori : IsCoordinateFrame (torus A) (T.tori ha hb hab hA t).frameα ∧
    IsCoordinateFrame (torus (range ∘ b)) (T.tori ha hb hab hA t).frameβ := by
  subst hA
  exact T.isCoordinateFrame ha hb hab t

/-- The frames at a tuple of points of the circles. -/
theorem frame_tori (σ : Fin d → Circle) :
    (T.tori ha hb hab hA t).frameα (SymmetricProductSpace.mk fun k => a k (σ k)) =
        torusFrame a σ (T.lowerMatrix t σ) ∧
      (T.tori ha hb hab hA t).frameβ (SymmetricProductSpace.mk fun k => b k (σ k)) =
        torusFrame b σ (T.upperMatrix t σ) := by
  subst hA
  constructor
  · exact ((T.frames ha hb hab).tori_frameα ha hb t _).trans (by rw [torusParam_apply ha.1]; rfl)
  · exact ((T.frames ha hb hab).tori_frameβ ha hb t _).trans (by rw [torusParam_apply hb.1]; rfl)

/-- The angles at the common points. -/
theorem angle_tori : (T.tori ha hb hab hA t).angle = T.angle := by
  subst hA
  rfl

/-- **The orientations of the discs rest** while the frames turn. -/
theorem hasSignRatio_tori [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
    (hI : IsTamedPath (torus A) (torus (range ∘ b)) (complexPath d (SymmetricProductSpace S d)))
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (hst : IsSteady sgn) (t' : ℝ)
    {x y : ↥(torus A ∩ torus (range ∘ b))}
    (φ : WhitneyClass (torus A) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y) :
    HasSignRatio (𝒥 := {J | IsTamedPath (torus A) (torus (range ∘ b)) J})
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hA t) fun _ h => h)
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hA t') fun _ h => h) φ 1 := by
  subst hA
  exact (T.frames ha hb hab).hasSignRatio_tori ha hb hab hI hsys hins hst t t' φ

end RefinedNotions.SignedNaturality.SlideTurns

end
