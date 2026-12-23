/-
No closed trace in the lift of a naming of least defect.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LiftConnected
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSidesLeast
import Canon.Lemmas.NormalSurfaces.Haken.SummandChoice

/-!
# No closed trace

In the lift of least developing coordinates a least side lies on the sides of its twin with as
many points.  So a naming of least defect among those with as many named points has, in the lift,
no closed trace.

## Main results

* `NormalSurfaces.Haken.IsLeastDeveloping.infinite_traceSetoid`: all lifted curves are infinite.

This file contains auxiliary lemmas only.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- **No trace closes up in the lift of a naming of least defect.** -/
theorem IsLeastDeveloping.infinite_traceSetoid {n : ℕ} {G : Type} [Group G]
    {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G} {x : Fin n × Fin 10 → ℕ}
    (hx : IsLeastDeveloping g κ x) (hκ : IsEdgePlaced g κ) (hcon : g.IsConnectedCoordinates x)
    (hG : ∀ a : G, a * a = 1 → a = 1)
    (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
        IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
    (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ.mul_partner).IsTrace p.1 p.2) :
    {q | (N.lift hκ.mul_partner).traceSetoid p q}.Infinite :=
  Naming.infinite_traceSetoid_of_same hκ.mul_partner
    (isExactSurface_lift hκ.mul_partner hx.matching hx.develops)
    (isFlipSimplyConnected_lift hκ hx.develops) (hx.infinite_class_lift hκ hG hcon) hexact
    (fun _ _ _ hf hin hf₂ => hx.sameSides_of_isLeastSide hκ hcon hG hexact hint hin hf₂ hf)
    hx.compatible (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hz
    hleast hp

end NormalSurfaces.Haken
