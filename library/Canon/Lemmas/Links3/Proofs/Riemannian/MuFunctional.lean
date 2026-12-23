/-
Bounds of Perelman's entropy in the proofs on Ricci flow with surgery.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.PerelmanEntropy
import Canon.Lemmas.Riemannian.Surgery.Entropy.History
import Canon.Published3.Riemannian.MuFunctional

/-!
# Lower bounds of the entropy of a stage

The proofs about Ricci flow with surgery say that the entropy of the metric of a stage is at least
`μ` at a scale `τ`, for every smooth positive density of total mass one. This is the lower bound `μ`
for Perelman's functional `μ(g, τ)`.

## Main result

* `Published3.Links.entropyGe_iff_le_muFunctional`
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- **The entropy of a stage is at least `μ`** at a positive scale exactly when Perelman's
functional of its metric is. -/
theorem entropyGe_iff_le_muFunctional (S : _root_.Riemannian.Surgery.Stage)
    [hm : MeasurableSpace S.space.carrier] [hb : BorelSpace S.space.carrier] {t τ μ : ℝ}
    (hτ : 0 < τ) :
    S.EntropyGe t τ μ ↔ (μ : EReal) ≤ Riemannian.muFunctional (S.metric t) τ := by
  simp only [Riemannian.muFunctional, le_iInf_iff, EReal.coe_le_coe_iff]
  constructor
  · intro h u hu hpos hone
    exact (h u hu hpos hone).trans_eq
      (PerelmanEntropy.entropy_eq _ hτ (hu.of_le (by simp)) hpos)
  · intro h u hu hpos hm' hb' hone
    obtain rfl : hm' = hm := hb'.measurable_eq.trans hb.measurable_eq.symm
    exact (h u hu hpos hone).trans_eq
      (PerelmanEntropy.entropy_eq _ hτ (hu.of_le (by simp)) hpos).symm

end Published3.Links
