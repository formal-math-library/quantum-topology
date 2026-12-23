/-
Surfaces with interior marked points and pointed surfaces.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Skein.GeneralizedMarkedSurface

/-!
# Surfaces with marked points and pointed surfaces

`FactorizationHomology.MarkedPointSurface` is an oriented surface, possibly with corners, with
finitely many marked interior points.  `Skein.PointedSurface` is the structure of an oriented
surface with boundary and finitely many marked points anywhere.  On a surface with boundary the
first is the same as the second without marked points on the boundary.
-/

universe u

open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.MarkedPointSurfaces

open FactorizationHomology

variable {F : Type u} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An oriented surface with boundary as a surface with corners. -/
def ofBoundary (o : Manifold.Orientation (𝓡∂ 2) F) : Surface.{u} false where
  carrier := F
  paracompactSpace :=
    haveI : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
    inferInstance
  model := EuclideanHalfSpace 2
  corners := 𝓡∂ 2
  range_corners := ⟨{0}, (range_modelWithCornersEuclideanHalfSpace 2).trans (by simp)⟩
  tangential := o

/-- The orientation can be read off. -/
theorem ofBoundary_injective : Function.Injective (ofBoundary (F := F)) := by
  intro o o' h
  injection h

/-- **A pointed surface without marked points on the boundary is a surface with marked points.** -/
def pointedEquivMarkedPoint :
    {S : Skein.PointedSurface F // ∀ p ∈ S.marked, ¬ (𝓡∂ 2).IsBoundaryPoint p} ≃
      {X : MarkedPointSurface.{u} // ∃ o : Manifold.Orientation (𝓡∂ 2) F,
        X.surface = ofBoundary o} :=
  Equiv.ofBijective
    (fun S => ⟨⟨ofBoundary S.1.orientation, S.1.marked, S.2⟩, S.1.orientation, rfl⟩) <| by
      constructor
      · rintro ⟨⟨o, P⟩, hP⟩ ⟨⟨o', P'⟩, hP'⟩ h
        obtain ⟨h1, h2⟩ := MarkedPointSurface.mk.inj (congrArg Subtype.val h)
        obtain rfl := ofBoundary_injective h1
        obtain rfl := eq_of_heq h2
        rfl
      · rintro ⟨⟨X, P, hP⟩, o, h⟩
        change X = _ at h
        subst h
        exact ⟨⟨⟨o, P⟩, hP⟩, rfl⟩

end SharedLemmasB.MarkedPointSurfaces
