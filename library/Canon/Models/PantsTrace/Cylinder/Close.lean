import Canon.Models.PantsTrace.Cylinder.Corner
import Canon.Models.PantsTrace.Cylinder.Immersion

open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- The cylinder `Σ₁ × I → W` from an angle with the clauses of `PhiData`, for any atlas as in
`ChartSpec` with the bridge. -/
def pantsCylOfPhi (P : PhiData) :
    ∀ [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants], ChartSpec → PantsBridge → PantsCyl :=
  fun _ hB => pantsCylOfPhiOf P (fun _ hθ => corner_dir hθ)
    (fun _ hz => P.injective_mfderiv_cylS1 (fun _ hθ => corner_dir hθ) hz) hB

end PantsTrace
