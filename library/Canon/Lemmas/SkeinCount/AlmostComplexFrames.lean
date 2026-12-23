/-
The orientation of an almost complex manifold is the one in which all complex frames are positive.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# The positive frames of an almost complex manifold

* `SkeinCount.eq_almostComplexOrientation_iff`: the orientation of an almost complex manifold is the
  only one in which every basis `v₀, Jv₀, v₁, Jv₁, …` of a tangent space is positive.
-/

open Module
open scoped Manifold ContDiff

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The orientation of an almost complex manifold** is the only one in which every basis of a
tangent space is positive whose second, fourth, … vector is `J` of the one before. -/
theorem eq_almostComplexOrientation_iff (hJ : IsAlmostComplexStructure J)
    (o : Manifold.Orientation 𝓘(ℝ, E) X) :
    o = almostComplexOrientation hJ ↔
      ∀ (x : X) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
        (∀ k l : Fin (finrank ℝ E), Even (k : ℕ) → (l : ℕ) = k + 1 → b l = J x (b k)) →
          b.orientation = o.toFun x := by
  refine ⟨?_, fun h => Manifold.Orientation.ext fun x => ?_⟩
  · rintro rfl x b hb
    exact AlmostComplex.frame_orientation_eq hJ hb (AlmostComplex.exists_frame hJ x).choose_spec
  · exact (h x _ (AlmostComplex.exists_frame hJ x).choose_spec).symm

end SkeinCount
