import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Published3.Manifold3.FibreSlope

/-!
# Loops with the fibre slope

The loops on the boundary that are freely homotopic there to a fibre of a Seifert fibration,
`NormalSurfaces.TorusUniqueness.HasSlope`, are those with the fibre slope in the official sense,
`Published3.HasFibreSlope`.

## Main results

* `Published3.Links.FibreSlope.hasSlope_iff`: for loops on the boundary.
* `Published3.Links.FibreSlope.hasSlope_iff_exists`: for maps of the circle into the manifold.
-/

open Set

namespace Published3.Links.FibreSlope

variable {X : Type*} [TopologicalSpace X]

/-- The two boundaries of a Seifert fibred manifold are equal. -/
theorem manifoldBoundary_eq (S : Manifold3.SeifertFibration X) :
    Canon.manifoldBoundary 3 X = TopManifold.boundary 3 X := by
  obtain ⟨-, -, _, -, -⟩ := S.isOrientableManifold
  exact TopManifold.boundary_eq_other_of_chartedSpace.symm

/-- **Maps with the fibre slope.**  A map of the circle into a Seifert fibred manifold has the slope
of the fibres exactly when it is a loop on the boundary with the official fibre slope. -/
theorem hasSlope_iff_exists (S : Manifold3.SeifertFibration X) (γ : Circle → X) :
    NormalSurfaces.TorusUniqueness.HasSlope S γ ↔
      ∃ f : C(Circle, TopManifold.boundary 3 X), (∀ z, (f z : X) = γ z) ∧ HasFibreSlope S f := by
  simp only [NormalSurfaces.TorusUniqueness.HasSlope, HasFibreSlope]
  rw [manifoldBoundary_eq S]
  refine exists_congr fun f => ⟨?_, ?_⟩
  · rintro ⟨e, hf, h, he, hS⟩
    exact ⟨hf, e, he, range_comp Subtype.val e ▸ hS, h⟩
  · rintro ⟨hf, e, he, hS, h⟩
    exact ⟨e, hf, h, he, (range_comp Subtype.val e).symm ▸ hS⟩

/-- **Loops with the fibre slope.**  A loop on the boundary of a Seifert fibred manifold has the
slope of the fibres exactly when it has the official fibre slope. -/
theorem hasSlope_iff (S : Manifold3.SeifertFibration X) (γ : C(Circle, TopManifold.boundary 3 X)) :
    NormalSurfaces.TorusUniqueness.HasSlope S (fun z => γ z) ↔ HasFibreSlope S γ := by
  rw [hasSlope_iff_exists]
  refine ⟨?_, fun h => ⟨γ, fun _ => rfl, h⟩⟩
  rintro ⟨f, hf, h⟩
  obtain rfl : f = γ := ContinuousMap.ext fun z => Subtype.ext (hf z)
  exact h

end Published3.Links.FibreSlope
