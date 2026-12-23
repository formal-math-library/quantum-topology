/-
The bigon move of a state sum: an outermost arc of a tangle with room is removed from the disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonChart
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonModel
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonMove

/-!
# The bigon move of a state sum

The bigon move in a chart (`MarkedSurface.IsDiskTangle.exists_bigon_move_of_chart_of_model`),
with the chart of a bigon (`MarkedSurface.IsDiskTangle.exists_bigon_chart`) and the value of a
state sum on the two pictures in such a chart (`MarkedSurface.IsStateSum.eq_of_bigon_chart`).

## Main results

* `MarkedSurface.IsDiskTangle.exists_bigon_move`: an outermost arc of a tangle with room and
  without crossings inside the disc is removed from the disc by moving the boundary circle
  across it, and a state sum does not change.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **The bigon move.**  An outermost arc `σ` of a tangle with room, without crossings inside the
disc, is removed from the disc by moving the boundary circle across it.  `A` is the part of the
boundary circle that belongs to the diagram, containing the boundary circle near `Γ₁`.  The new
disc `B'` lies in `B`, has the same part of the boundary off the diagram, `K₀` meets the new
boundary circle in two points less, and the state sum does not change. -/
theorem IsDiskTangle.exists_bigon_move (hN : IsStateSum M N) (hM : M.Finite)
    {D C B Γ K₀ F A σ Γ₁ E : Set S} {u v : S} (h : IsDiskTangle M B Γ K₀ F)
    (hD : IsRoom M D C B Γ F) (hc : tangleCrossings M B Γ K₀ = ∅) (hA : A ⊆ Γ)
    (hAd : IsCurveDiagram M (K₀ ∪ A)) (hAU : ∃ U : Set S, IsOpen U ∧ Γ₁ ⊆ U ∧ Γ ∩ U ⊆ A)
    (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B) (hσΓ : σ ∩ Γ = {u, v})
    (hΓ₁ : Jordan.IsArc Γ₁ u v) (hΓ₁Γ : Γ₁ ⊆ Γ \ F) (hE : IsDisk E (σ ∪ Γ₁)) (hEB : E ⊆ B)
    (hEM : E ∩ M = ∅) (hKE : K₀ ∩ E = σ) :
    ∃ Γ' B' A' : Set S, IsDiskTangle M B' Γ' K₀ F ∧ IsRoom M D C B' Γ' F ∧ B' ⊆ B ∧
      B' \ Γ' ⊆ B \ Γ ∧ (B \ Γ) ∩ M ⊆ B' \ Γ' ∧ A' ⊆ Γ' ∧ Γ' \ A' = Γ \ A ∧
      K₀ ∩ Γ' = (K₀ ∩ Γ) \ {u, v} ∧ (∀ a b, Jordan.IsArc A a b → Jordan.IsArc A' a b) ∧
      (Jordan.IsJordanCurve A → Jordan.IsJordanCurve A') ∧ IsCurveDiagram M (K₀ ∪ A') ∧
      N (K₀ ∪ A) = N (K₀ ∪ A') :=
  h.exists_bigon_move_of_chart_of_model hD hA hAd hAU hσ hσK hσΓ hΓ₁ hE hEB
    (fun _ hU hEU => h.exists_bigon_chart hM hD hc hσ hσK hσΓ hΓ₁ hΓ₁Γ hE hEB hEM hKE hU hEU)
    fun _ _ e he hM hout hK hK' hd hd' => hN.eq_of_bigon_chart e he hM hout hK hK' hd hd'

end MarkedSurface
