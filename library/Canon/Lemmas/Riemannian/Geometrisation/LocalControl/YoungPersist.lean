/-
Persistence of young caps.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap

/-!
# Persistence of young caps

For surgeries of small quality and scale the caps persist up to a universal age, with a universal
bound: neither depends on the non-collapsing, nor on the constants of the canonical
neighbourhoods.

* `Riemannian.Surgery.History.IsMadeByCap.valueBack_cap`: where the trajectory of a point made by
  a cap begins, the point is in the unit ball of that cap.
* `Riemannian.Surgery.History.exists_capsPersist_young`: the persistence.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery.History

open Coord (Space)

universe u

variable {P : SurgeryParams} {s Q : ℝ}

/-- Where its trajectory begins, a point made by a cap is in the unit ball of coordinates of that
cap. -/
theorem IsMadeByCap.valueBack_cap :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsMadeByCap P s Q x →
      H.valueBack (fun B u z => u = B.start ∧ ∃ ψ : Space 3 → B.space.carrier,
        IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ z ∈ ψ '' Metric.closedBall 0 1) s x
  | _, .start _, _, h => h.elim
  | _, .surgery H B old, x, h => by
    rcases h with ⟨rfl, -, -, -, h⟩ | ⟨hlt, -, h⟩
    · simp only [valueBack, if_pos le_rfl]
      exact ⟨trivial, h⟩
    · simp only [valueBack, if_neg hlt.not_ge]
      exact h.valueBack_cap

/-- **Young caps persist.** There are an age `θ₁` and a bound `B` such that, with canonical
neighbourhoods and small quality and scale of surgery, caps persist up to the age `θ₁` with the
bound `B` on balls of any radius `L`. -/
theorem exists_capsPersist_young :
    ∃ θ₁ ∈ Ioc (0 : ℝ) 1, ∃ B : ℝ, ∀ L : ℝ, ∀ C : ℝ, 0 < C → ∀ r₀ : ℝ, 0 < r₀ →
      ∃ δ₀ > 0, ∃ h₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h → P.h ≤ h₀ →
        0 ≤ P.C → P.C ≤ C → r₀ ≤ P.r → ∀ {S : Stage.{u}} {H : History S},
        H.IsBubblingOff P → H.CanonicalBefore P S.finish → H.CapsPersist P θ₁ B L := by
  obtain ⟨θ₁, hθ₁, c, -, B, K, hyoung⟩ := exists_young_cap_chart.{u}
  refine ⟨θ₁, hθ₁, B, fun L C hC r₀ hr₀ => ?_⟩
  have hA : (0 : ℝ) < max L 2 := lt_max_of_lt_right two_pos
  obtain ⟨δ₀, hδ₀, h₀, hh₀, hyoung⟩ := hyoung (max L 2) hA C hC r₀ hr₀ 0
  refine ⟨δ₀, hδ₀, h₀, hh₀,
    fun {P} hδ hδle hh hhle hC0 hPC hPr {S H} hH hcn A HA Φ hE t Q w hw hage => ?_⟩
  obtain ⟨hHA, hle⟩ := hE.isBubblingOff hH
  have hcnA : HA.CanonicalBefore P A.finish :=
    CanonicalBefore.mono hle (hE.forallTimes hcn fun _ _ _ _ h => h)
  have hnew := hw.isNewAt
  obtain ⟨ι, hι, hwι, hb, -, -⟩ := hyoung hδ hδle hh hhle hC0 hPC hPr hHA hcnA
    (hnew.le_start.trans_lt A.start_lt_finish) hage hw.scale_mem.1 hnew.isUnscathed
    ((Metric.closedBall_subset_ball one_lt_two).trans
      (Metric.ball_subset_ball (le_max_right _ _))) hw.valueBack_cap
  refine ⟨ι, hι.mono (le_max_left _ _), hwι, fun u hu y hy => ?_⟩
  have hy' : y ∈ Metric.ball (0 : Space 3) (max L 2) :=
    Metric.ball_subset_ball (le_max_left _ _) hy
  rw [(hHA.curvature_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv hι.unscathed hu
    hy').1]
  exact hb y hy' u hu

end Riemannian.Surgery.History

end
