/-
The first Chern class of the planes tangent to the fibres of a fibration over the circle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDegree
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame
import Canon.Lemmas.SeibergWitten.OppositeField
import Canon.MonopoleFloer.SuturedHomology

/-!
# The planes tangent to the fibres of a fibration

Let `θ` be a map from a closed oriented three-manifold to the circle without critical points and `u`
a field positively transverse to its fibres, which have genus `g`.  The planes complementary to `u`
are the tangent planes of the fibres, so that the first Chern class of `u` has the value `2 - 2g` on
a fibre.  The planes complementary to `-u` are the same planes with the other orientation, and the
value is `2g - 2`, which the monopole homology relative to the fibre asks of its classes.

## Main results

* `MonopoleFloer.hasChernValue_fibration`, `MonopoleFloer.hasChernValue_neg_fibration`
-/

open Set
open scoped Manifold ContDiff

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- **The planes tangent to the fibres.**  The class of a field positively transverse to the fibres
of a fibration over the circle has the value `2 - 2g` on a fibre of genus `g`. -/
theorem hasChernValue_fibration (o : Manifold.Orientation (𝓡 3) Y)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h : ∀ y, ‖θ y‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0)
    (hg : Surface.IsOfType {y | θ y = 1} g 0 0)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hpos : HeegaardFloer.BindingSurgery.IsPositive (𝓡 3) θ u) :
    HasChernValue o (.mk u hu) θ (2 - 2 * g) := by
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  refine ⟨e.toFun, e.isFrame, u, hu, e.positive, rfl, hus, hθ, fun y => (h y).1, ?_⟩
  rw [FurtherProofs.ContactClass.two_mul_degree_fibration e.isFrame e.positive hθ h hus hpos hg]
  push_cast
  rfl

/-- The class of the opposite field, whose complementary planes are the tangent planes of the fibres
with the other orientation, has the value `2g - 2`. -/
theorem hasChernValue_neg_fibration (o : Manifold.Orientation (𝓡 3) Y)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h : ∀ y, ‖θ y‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0)
    (hg : Surface.IsOfType {y | θ y = 1} g 0 0)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hpos : HeegaardFloer.BindingSurgery.IsPositive (𝓡 3) θ u) :
    HasChernValue o (.mk (fun y => -u y) hu.neg) θ (2 * g - 2) := by
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  refine ⟨e.toFun, e.isFrame, _, hu.neg, e.positive, rfl, hus.neg_section, hθ, fun y => (h y).1, ?_⟩
  rw [SeibergWitten.degree_neg_field, mul_neg,
    FurtherProofs.ContactClass.two_mul_degree_fibration e.isFrame e.positive hθ h hus hpos hg]
  push_cast
  ring

end MonopoleFloer
