import Canon.Lemmas.Links3.Proofs.Riemannian.NoncollapsedStage
import Canon.Lemmas.Links3.Proofs.RicciFlow.WithSurgery
import Canon.Lemmas.Links3.RicciFlow.Surgery

/-!
# Noncollapsed Ricci flows with surgery

In the proofs a history of Ricci flows with surgery is noncollapsed if its metrics are noncollapsed
at all times. Officially the curvature has to be bounded not only at one time, but on a parabolic
neighbourhood, before anything is asked of the volume. So the condition of the proofs is the
stronger one.

## Main results

* `Published3.Links.WithSurgery.isNoncollapsed_iff`: the condition of the proofs.
* `Published3.Links.WithSurgery.isNoncollapsed_of_isNoncollapsed`: it implies the official one.
-/

open Set Riemannian.Surgery

namespace Published3.Links.WithSurgery

universe u

/-- A Ricci flow with surgery is `κ`-noncollapsed on the scale `ρ` if at all times its metrics
are. -/
theorem isNoncollapsed_of_forall {P : RicciFlow.Stage.{u}} {F : RicciFlow.WithSurgery P} {κ ρ : ℝ}
    (h : ∀ G ∈ F.parts, ∀ t ∈ Icc G.1.start G.1.finish,
      RicciFlow.IsNoncollapsed (G.1.metric t) κ ρ) : F.IsNoncollapsed κ ρ :=
  fun G hG t ht x r hr hρ hx => h G hG t ht x r hr hρ fun y hy => by
    obtain ⟨Q, z, hz, hle⟩ := hx t ⟨sub_le_self t (sq_nonneg r), le_rfl⟩ y hy
    exact (hz.curvatureNorm_eq ht.1).symm.trans_le hle

variable {S : Stage.{u}} (H : History S) (h : IsHistory H) {κ ρ : ℝ}

/-- A history is `κ`-noncollapsed on all scales up to `ρ` exactly when at all times the metrics of
the official Ricci flow with surgery are `κ`-noncollapsed on the scale `ρ`. -/
theorem isNoncollapsed_iff : H.IsNoncollapsed κ ρ ↔
    ∀ G ∈ (ofHistory H h).parts, ∀ t ∈ Icc G.1.start G.1.finish,
      RicciFlow.IsNoncollapsed (G.1.metric t) κ ρ :=
  forallTimes_iff (q := fun Q t => RicciFlow.IsNoncollapsed (Q.metric t) κ ρ)
    (fun S _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ => stage_isNoncollapsedAt_iff S) H h

/-- **Noncollapsed Ricci flows with surgery.** If a history is `κ`-noncollapsed on all scales up to
`ρ`, then the Ricci flow with surgery that it describes is `κ`-noncollapsed on the scale `ρ`. -/
theorem isNoncollapsed_of_isNoncollapsed (hH : H.IsNoncollapsed κ ρ) :
    (ofHistory H h).IsNoncollapsed κ ρ :=
  isNoncollapsed_of_forall ((isNoncollapsed_iff H h).1 hH)

end Published3.Links.WithSurgery
