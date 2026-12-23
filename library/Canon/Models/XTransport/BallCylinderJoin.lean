import Canon.Models.XTransport.BallCylinderRetract
import Canon.Models.XTransport.ChartGluing

open Set Metric

namespace XTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex set satisfies the local model: the cylinder over each of its balls retracts onto
its bottom and its central line, by `(v, t) ↦ (c + φ • (v - c), max 0 (t - 2d))`. -/
theorem BallCylinderRetraction.of_convex {S : Set E} (hS : Convex ℝ S) :
    BallCylinderRetraction S := by
  intro c hc r hr
  refine ⟨cylRetractIn hS hc hr, fun p => cylRetract_mem c hr ((p.1 : E), p.2),
    fun p hp => ?_, fun p hp => ?_⟩
  · have h := cylRetract_of_mem c hr (p := ((p.1 : E), p.2)) hp
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  · have h := cylRetract_of_le c hr (p := ((p.1 : E), p.2)) hp.ge
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2

/-- The range of every real model with corners satisfies the local model (it is convex). -/
theorem BallCylinderRetraction.range_model {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) : BallCylinderRetraction (range J) :=
  BallCylinderRetraction.of_convex J.convex_range

end XTransport
