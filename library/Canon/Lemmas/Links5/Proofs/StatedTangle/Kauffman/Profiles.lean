/-
Stated tangles in any surface whose smoothings in one column have different profiles.
-/
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove

/-!
# Other profiles of a smoothing

A stated tangle which is, in one column, the vertically framed picture of a profile of a smoothing
is isotopic to a tangle with the picture of any other profile there and the same rest.

## Main result

* `Links5.exists_agreesInColumn_of_profiles`: the tangle with the other profile.
-/

open Canon.Skein (FramedPoint modelBox planePoint AgreesInColumn IsColumn IsPositivePlaneChart)
open Skein.MarkedBridge (profileModel IsProfile)
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Other profiles of a smoothing**: a stated tangle with the picture of one profile in a column
is isotopic to one with the picture of any other profile there and the same rest. -/
theorem exists_agreesInColumn_of_profiles {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o ψ) {c r : ℝ}
    {K : Set (FramedPoint F)} (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    {E : Set ((F × ℝ) × ℤˣ)} {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {P Q : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hP : IsProfile P f) (hQ : IsProfile Q g) {α : Canon.Skein.StatedTangle F}
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ P f) ∅ α) :
    ∃ β : Canon.Skein.StatedTangle F,
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ Q g) ∅ β ∧
        α.IsIsotopic β := by
  have hψ' := hψ.isPlaneChartMap
  have hm := hP.isMove_flow hQ hκ hψ' hK hα
  exact ⟨(hm 1).tangle, ⟨(hm 1).support_tangle.trans (hP.image_flow_support hQ hκ hψ' hK hα),
    (hm 1).statedEnds_tangle.trans hα.2⟩, Skein.MarkedBridge.isIsotopic_tangle_of_move
      (hP.contMDiff_flow hQ hψ' hK.1.ne') (Skein.MarkedBridge.extendById_flow_zero hψ' hK.1.ne') hm⟩

end Links5
