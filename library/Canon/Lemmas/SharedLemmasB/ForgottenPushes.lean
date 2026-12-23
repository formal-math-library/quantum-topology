/-
The mapping classes that become trivial when the marked point is forgotten.
-/
import Canon.Lemmas.SharedLemmasB.ForgottenPoint
import Canon.Lemmas.StableMappingClass.Forget.BirmanSequence

/-!
# The mapping classes that are forgotten with the marked point

The Birman exact sequence for the relation `QuantumRep.SUn.ForgetsTo`.

## Main results

* `SharedLemmasB.ForgottenPoint.forgetsTo_one_iff`: the pushes of the point are what is forgotten.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.ForgottenPoint

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [T2Space S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {p : S}

/-- A mapping class becomes the identity when the marked point is forgotten exactly when it is the
push of the point along a loop: `π₁(S, p) → Mod(S, p) → Mod(S)` is exact. -/
theorem forgetsTo_one_iff (hp : I.IsInteriorPoint p) (φ : Surface.Mod o ({p} : Set S)) :
    QuantumRep.SUn.ForgetsTo φ 1 ↔ ∃ γ, Surface.Mod.pointPush o p hp γ = φ := by
  rw [forgetsTo_iff, ← MonoidHom.mem_ker, ← StableMappingClass.range_pointPushHom o hp]
  rfl

end SharedLemmasB.ForgottenPoint
