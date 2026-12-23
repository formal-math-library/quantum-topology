import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Published3.RicciFlow.Noncollapsed

/-!
# Noncollapsing in a Ricci flow with surgery

Some proofs say with `Riemannian.Surgery.Stage.IsNoncollapsedAt` that at one time of a stage of a
Ricci flow with surgery a ball is not collapsed. This is the official noncollapsing condition for
the metric of that time.
-/

namespace Published3.Links

/-- **Noncollapsing.** At a time `t` of a stage of a Ricci flow with surgery, the condition
`Riemannian.Surgery.Stage.IsNoncollapsedAt` on the ball of radius `s` about `x` says that the metric
of the time `t` is `κ`-noncollapsed at `x` on the scale `s`. -/
theorem stage_isNoncollapsedAt_iff (S : Riemannian.Surgery.Stage) {κ t s : ℝ}
    {x : S.space.carrier} :
    S.IsNoncollapsedAt κ t x s ↔ RicciFlow.IsNoncollapsedAt (S.metric t) κ s x := by
  refine forall_congr' fun _ => ⟨fun h => ?_, fun h hm hb => ?_⟩
  · exact @h (borel _) (@BorelSpace.mk _ _ (borel _) rfl)
  · obtain rfl := hb.measurable_eq
    exact h

end Published3.Links
