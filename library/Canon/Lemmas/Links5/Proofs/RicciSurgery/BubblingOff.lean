/-
Ricci flows with bubbling-off in the sense of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.RicciSurgery.CanFlowTo
import Canon.Lemmas.Links5.Proofs.RicciSurgery.Surgery
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Published5.RicciSurgery.BubblingOff

/-!
# Two definitions of Ricci flows with bubbling-off

`Published5.RicciSurgery.SurgeryFlow.IsBubblingOff` says what a Ricci flow with bubbling-off is, as
the sources define it. The proofs work with another notion,
`Riemannian.Surgery.History.IsBubblingOff`, which sees the flow from one of its manifolds. They
differ as follows. A flow of the first kind that also satisfies the conditions of the second notion
named here is one of the second kind, by `Links5.exists_isBubblingOff`.

* In the second notion, all manifolds are orientable and nonempty, and the flow ends at a given time
  at the latest.
* The flow starts at the time `0`, and there the curvature tensor has norm at most `1`. Nothing is
  said about the volume of the balls.
* The curvature is pinched if `R ≥ -3 / (1 + t)` and `R ≥ X (log X + log (1 + t) - 3)`, where `-X`
  is twice the least sectional curvature. In the first notion this is `R ≥ -6 / (1 + 4 t)` and
  `R ≥ X (log (X / 2) + log (1 + t) - 3)`. Neither condition implies the other.
* Each component that appears in a surgery has a point with scalar curvature at most `2 r⁻²`.
  `Links5.exists_isSurgery` compares the surgeries.
* The canonical neighbourhoods and the lower bounds of the volume are separate conditions,
  `Riemannian.Surgery.History.CanonicalBefore` and `Riemannian.Surgery.History.IsNoncollapsed`.
-/

open Set Riemannian Riemannian.Coord
open scoped Manifold

noncomputable section

universe u

namespace Links5

open Published5.RicciSurgery (SurgeryFlow scalarCurvature)

/-- The flows of a Ricci flow with surgery, if its manifolds are orientable. -/
def stage (F : SurgeryFlow.{u}) (ho : ∀ i, Nonempty (Manifold.Orientation (𝓡 3) (F.carrier i)))
    (i : Fin (F.card + 1)) : Surgery.Stage.{u} where
  space := stageManifold F ho i
  start := F.start i
  finish := F.finish i
  metric := F.metric i
  flow := F.isRicciFlowOn i

/-- **A Ricci flow with bubbling-off is one in the sense of the proofs**, if its necks and caps are
close enough to the round cylinder and to the standard cap and it satisfies the conditions that only
the proofs have. -/
theorem exists_isBubblingOff {η : ℝ} (hη : 0 < η) : ∃ δ₀ > 0,
    ∀ (P : Surgery.SurgeryParams) (F : SurgeryFlow.{u})
      (ho : ∀ i, Nonempty (Manifold.Orientation (𝓡 3) (F.carrier i))) {ε C δ δ' κ : ℝ},
      P.δ = η → δ ≤ δ₀ → δ' ≤ δ₀ → F.start 0 = 0 →
      F.IsBubblingOff ε C P.r δ δ' P.h P.Θ κ (StandardCap.capMetric 3) →
      F.finish (Fin.last _) ≤ P.T → (∀ x, curvatureNorm (F.metric 0 0) x ≤ 1) →
      (∀ i : Fin F.card,
        HamiltonIvey.IsPinched (F.metric i.succ (F.start i.succ)) (F.start i.succ)) →
      (∀ (i : Fin F.card) (q : F.carrier i.succ), ∃ p ∈ connectedComponent q,
        scalarCurvature (F.metric i.succ (F.start i.succ)) p ≤ 2 * (P.r ^ 2)⁻¹) →
      ∀ i, Nonempty (F.carrier i) → ∃ H : Surgery.History (stage F ho i), H.IsBubblingOff P := by
  obtain ⟨δ₀, hδ₀, hsur⟩ := exists_isSurgery.{u} hη
  refine ⟨δ₀, hδ₀, fun P F ho ε C δ δ' κ hP hδ hδ' h0 hF hT hn hp hle i => ?_⟩
  have hv (i) : (stage F ho i).IsValid P := by
    have hi : 0 ≤ F.start i := by
      induction i using Fin.induction with
      | zero => exact h0.ge
      | succ i ih =>
        exact (ih.trans (stage F ho i.castSucc).start_lt_finish.le).trans_eq (F.start_succ i).symm
    have hi' : F.finish i ≤ P.T := by
      clear hi
      induction i using Fin.reverseInduction with
      | last => exact hT
      | cast i ih =>
        exact (F.start_succ i).ge.trans ((stage F ho i.succ).start_lt_finish.le.trans ih)
    have hpi : HamiltonIvey.IsPinched (F.metric i (F.start i)) (F.start i) := by
      cases i using Fin.cases with
      | zero =>
        rw [h0]
        exact HamiltonIvey.isPinched_zero fun x v hv =>
          (HamiltonIvey.defectAt_le_curvatureNorm _ x v hv).trans (hn x)
      | succ i => exact hp i
    exact ⟨hi, hi', fun t ht => hpi.of_isRicciFlowOn (F.isRicciFlowOn i) hi ht,
      fun t ht x => (scalarCurvature_eq_scal _ x).symm.trans_le (hF.scalarCurvature_le i ⟨t, ht⟩ x)⟩
  induction i using Fin.induction with
  | zero => exact fun _ => ⟨.start _, h0, hv 0, hn⟩
  | succ i ih =>
    intro hne
    obtain ⟨n, e, c, hs, -⟩ := hF.exists_isSurgery i
    obtain ⟨x, -⟩ := hs.isGreatest.1
    obtain ⟨H, hH⟩ := ih ⟨x⟩
    have : Nonempty (stage F ho i.succ).space.carrier := hne
    obtain ⟨old, -, -, h⟩ := hsur P (stage F ho i.castSucc) (stage F ho i.succ) hP hδ hδ'
      (F.start_succ i) hs (hle i)
    exact ⟨.surgery H _ old, hH, h, hv _⟩

end Links5

end
