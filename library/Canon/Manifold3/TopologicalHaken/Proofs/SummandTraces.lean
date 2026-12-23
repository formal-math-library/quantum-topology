/-
Twins and traces in the lift of least developing coordinates of a Haken manifold.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.NoClosedTrace
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.NoTwins
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateExists

/-!
# Twins and traces in the lift

Every cocycle modulo two of the lift to the universal cover is exact, so a naming of least defect
has, in the lift, no closed trace and no twins in one component.

## Main results

* `NormalSurfaces.Haken.twins_and_traces_of_leastDefect`: the two facts.
-/

open Set Topology NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- **In the lift of a naming of least defect of least developing coordinates no trace closes
up and no trace lies in one component with its twin.** -/
theorem twins_and_traces_of_leastDefect {n : ℕ} {g : TetrahedralGluing (Fin n)}
    [PathConnectedSpace g.space]
    (hin : IsHakenInput g) (x₀ : g.space) (x : Fin n × Fin 10 → ℕ)
    (hx : IsLeastDeveloping g (faceTranslation x₀) x) (hcon : g.IsConnectedCoordinates x)
    (hG : ∀ k : FundamentalGroup g.space x₀, k * k = 1 → k = 1)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    (N : Naming g hx.matching) (z : Fin n × Fin 10 → ℕ) (hz : N.IsSummand z)
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect) :
    (∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
      (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
      ¬flagSetoid (endPerm (liftCoordinates (FundamentalGroup g.space x₀) x))
        (sidePerm (liftCoordinates (FundamentalGroup g.space x₀) x))
        ((liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner
          ).sheetPerm (lift_matching (isEdgePlaced_faceTranslation x₀).mul_partner hx.matching))
        ((N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).twin q).1 q.1) ∧
    ∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
      (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).IsTrace q.1 q.2 →
      {r | (N.lift (isEdgePlaced_faceTranslation x₀).mul_partner).traceSetoid q r}.Infinite := by
  have hκ := isEdgePlaced_faceTranslation (g := g) x₀
  have hM := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hin.closed
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hin.closed
  have hexact : ∀ c : Fin n × FundamentalGroup g.space x₀ → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g (faceTranslation x₀) hκ.mul_partner) c →
        IsExactCocycle (liftGluing g (faceTranslation x₀) hκ.mul_partner) c :=
    fun c hc => isExactCocycle_liftGluing (x₀ := x₀) hM.1.semilocallySimplyConnected hrev hc
  have hinf : ∀ q : CellFlag (liftCoordinates (FundamentalGroup g.space x₀) x) × ℕ,
      (N.lift hκ.mul_partner).IsTrace q.1 q.2 →
      {r | (N.lift hκ.mul_partner).traceSetoid q r}.Infinite := fun q hq =>
    hx.infinite_traceSetoid hκ hcon hG hexact hint hz hleast hq
  exact ⟨fun q hq => hx.not_flagSetoid_twin hκ hcon hG hexact hint N hinf q hq, hinf⟩

end NormalSurfaces.Haken
