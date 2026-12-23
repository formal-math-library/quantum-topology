/-
Forgetting the marked point of a surface.
-/
import Canon.QuantumRep.SUn.Representation
import Canon.StableMappingClass.Forget

/-!
# Forgetting the marked point

The relation between the mapping classes of a surface with a marked point and those of the surface
is the graph of the homomorphism that forgets the marked points.

## Main results

* `SharedLemmasB.ForgottenPoint.forgetsTo_iff`: the relation is the graph of the homomorphism.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.ForgottenPoint

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {p : S}

/-- A mapping class becomes `φ₀` when the marked point is forgotten exactly when `φ₀` is its image
under the homomorphism that forgets the marked points. -/
theorem forgetsTo_iff (φ : Surface.Mod o ({p} : Set S)) (φ₀ : Surface.Mod o (∅ : Set S)) :
    QuantumRep.SUn.ForgetsTo φ φ₀ ↔ StableMappingClass.forgetMarked o {p} φ = φ₀ := by
  constructor
  · rintro ⟨f, f₀, h, rfl, rfl⟩
    exact congrArg QuotientGroup.mk (Subtype.ext h.symm)
  · rintro rfl
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, _, rfl, rfl, rfl⟩

end SharedLemmasB.ForgottenPoint
