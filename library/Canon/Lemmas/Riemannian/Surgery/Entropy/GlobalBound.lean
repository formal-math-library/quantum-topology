/-
The global bound of the entropy at all times of a history.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.History

/-!
# The global bound of the entropy at all times

The local bound of the entropy across surgeries takes a bound of the entropy at all times of the
history as a hypothesis. It follows from one of the initial metric and the loss at one surgery.

* `Riemannian.Surgery.History.forallTimes_entropyGe`: the bound.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Riemannian.Surgery

universe u

/-- **The entropy at all times.** A bound `μ` of the initial entropy at the scales up to `b` holds
at all times up to the horizon at the scales up to `b - T`, less the losses at the surgeries. -/
theorem History.forallTimes_entropyGe {P : SurgeryParams} {b b' c μ D : ℝ}
    (hΘ : Real.exp 4 ≤ P.Θ) (hD : 0 ≤ D) (hb : b' ≤ b - P.T)
    (hloss : ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
      IsSurgery P A B old → A.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
      HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
      ∀ τ ∈ Ioc 0 b, ∀ ν ≤ μ, A.EntropyGe A.finish τ ν → B.EntropyGe B.start τ (ν - D))
    {S : Stage.{u}} {H : History S} (hH : H.IsBubblingOff P) (hCN : H.CanonicalBefore P c)
    (hc : S.start < c) (hinit : ∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) :
    H.ForallTimes fun S t => ∀ τ ∈ Ioc 0 b', S.EntropyGe t τ (μ - D * (1 + 326 * P.T * P.Θ)) := by
  have hΘ0 : 0 < P.Θ := (Real.exp_pos 4).trans_le hΘ
  have last : ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P c →
      S.start < c → (∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) →
      ∀ t ∈ Icc S.start S.finish, ∀ τ ∈ Ioc 0 b',
        S.EntropyGe t τ (μ - D * (1 + 326 * P.T * P.Θ)) := by
    intro S H hH hCN hc hinit t ht τ hτ
    have htT : t ≤ P.T := ht.2.trans hH.isValid.finish_le
    refine (History.entropyGe hΘ hD hloss hH hCN hc hinit ht
      ⟨hτ.1, by linarith [hτ.2]⟩).mono ?_
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hΘ0.le) hD]
  induction H with
  | start S => exact last hH hCN hc hinit
  | surgery H B old ih =>
    rename_i A
    have hlt : A.start < B.start := hH.2.1.time_eq ▸ A.start_lt_finish
    exact ⟨ih hH.1 hCN.1 (hlt.trans hc) hinit, last hH hCN hc hinit⟩

end Riemannian.Surgery
