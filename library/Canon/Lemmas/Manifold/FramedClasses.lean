import Canon.Manifold.FramedMappingClassGroup

/-!
# The classes of the framed mapping class group

The framed mapping class group is a quotient of the group of framed diffeomorphisms by a normal
subgroup.  Its elements are the path components: two framed diffeomorphisms have one class exactly
when an isotopy joins them.

## Main results

* `Manifold.FramedMCG.mk_eq_mk_iff`
-/

open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x} {hF : IsTangentFraming F}

/-- **The elements of the framed mapping class group are the isotopy classes** of framed
diffeomorphisms, the path components of their space. -/
theorem FramedMCG.mk_eq_mk_iff {f g : FramedDiffeo hF} :
    (QuotientGroup.mk f : FramedMCG hF) = QuotientGroup.mk g ↔ f.Isotopic g := by
  have h : ∀ u v : FramedDiffeo hF, (u⁻¹ * v).Isotopic 1 ↔ v.Isotopic u := fun u v =>
    ⟨fun h => by simpa using (FramedDiffeo.Isotopic.refl u).mul h, fun h => by
      simpa using (FramedDiffeo.Isotopic.refl u⁻¹).mul h⟩
  exact QuotientGroup.eq.trans ((h f g).trans ⟨.symm, .symm⟩)

end Manifold
