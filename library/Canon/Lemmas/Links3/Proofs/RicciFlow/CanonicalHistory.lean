import Canon.Lemmas.Links3.Proofs.RicciFlow.CanonicalPoint
import Canon.Lemmas.Links3.Proofs.RicciFlow.WithSurgery
import Canon.Lemmas.Links3.RicciFlow.ScalarEvolution

/-!
# Canonical neighbourhoods in Ricci flows with surgery

The proofs ask for canonical neighbourhoods of the single metrics, at all times of a history before
a given one. This is less than the canonical neighbourhood assumption for the official Ricci flow
with surgery, in which the necks have to be strong.

## Main results

* `Published3.Links.WithSurgery.canonicalBefore_iff`: the condition of the proofs.
* `Published3.Links.WithSurgery.hasCanonicalNeighbourhoods_metric`: under the official assumption
  the single metrics have canonical neighbourhoods.
* `Published3.Links.WithSurgery.exists_canonicalBefore`: the official assumption implies that of the
  proofs.
-/

open Set Riemannian.Surgery

namespace Published3.Links.WithSurgery

universe u

/-- The canonical neighbourhood assumption of the proofs, as a condition on the stages of the
official Ricci flow with surgery. -/
theorem canonicalBefore_iff {P : SurgeryParams} {b : ℝ} {S : Stage.{u}} (H : History S)
    (h : IsHistory H) : H.CanonicalBefore P b ↔
    ∀ G ∈ (ofHistory H h).parts, ∀ t ∈ Icc G.1.start G.1.finish, t < b →
      HasCanonicalNeighbourhoods (G.1.metric t) P.ε P.C P.r :=
  forallTimes_iff (q := fun Q t => t < b → HasCanonicalNeighbourhoods (Q.metric t) P.ε P.C P.r)
    (fun _ _ => Iff.rfl) H h

/-- If a Ricci flow with surgery satisfies the canonical neighbourhood assumption before the time
`b`, then so do all its metrics before this time. -/
theorem hasCanonicalNeighbourhoods_metric {P : RicciFlow.Stage.{u}} {F : RicciFlow.WithSurgery P}
    {ε C r b : ℝ} (h : F.HasCanonicalNeighbourhoods ε C r b) :
    ∀ G ∈ F.parts, ∀ t ∈ Icc G.1.start G.1.finish, t < b →
      RicciFlow.HasCanonicalNeighbourhoods (G.1.metric t) ε C r :=
  fun G hG t ht htb x hx => (h G hG t ht htb x hx).1.imp_left fun ⟨K, φ, hφ, hx⟩ =>
    ⟨K, φ, hφ.toIsNeck, hx⟩

/-- **The official canonical neighbourhood assumption implies that of the proofs**, for necks of
good quality and large constants. -/
theorem exists_canonicalBefore {ε' : ℝ} (hε' : 0 < ε') : ∃ ε₀ > 0, ∃ D : ℝ,
    ∀ {P : SurgeryParams} {b ε C : ℝ} {S : Stage.{u}} (H : History S) (h : IsHistory H),
      P.ε = ε' → P.C = C ^ 2 → ε ≤ ε₀ → D ≤ C →
      (ofHistory H h).HasCanonicalNeighbourhoods ε C P.r b → H.CanonicalBefore P b := by
  obtain ⟨ε₀, hε₀, D, key⟩ := RicciFlow.exists_hasCanonicalNeighbourhoods_surgery hε'
  refine ⟨ε₀, hε₀, max D 1, fun {P} b ε C S H h hε hC hεε hDC hH => (canonicalBefore_iff H h).2
    fun G hG t ht htb => ?_⟩
  rw [hε, hC]
  refine key (G.1.metric t) hεε ((le_max_left _ _).trans hDC)
    (hasCanonicalNeighbourhoods_metric hH G hG t ht htb) fun x hx _ => ?_
  obtain ⟨-, h1, h2⟩ := hH G hG t ht htb x hx
  rw [RicciFlow.derivWithin_scalarCurvatureAt G.1.isRicciFlowOn ht] at h2
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ ((le_max_right _ _).trans hDC) two_ne_zero) (sq_nonneg _))⟩

end Published3.Links.WithSurgery
