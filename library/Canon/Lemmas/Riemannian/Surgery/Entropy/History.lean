/-
The entropy of a bubbling-off solution, and non-collapsing.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.Interval
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Surgery.Existence.SurgerySpacing

/-!
# Entropy and non-collapsing along a bubbling-off solution

Along each stage a bound of Perelman's entropy at the scale `τ + (t - start)` passes to the scale
`τ` at `t`. The surgeries are `1 / (326 Θ)` apart. So, if each lowers a bound of the entropy at
the scales in `(0, b]` by at most `D`, a bound `μ` of the initial entropy passes to every time `t`
at the scales in `(0, b - t]` with a loss of at most `(1 + 326 t Θ) D`, and the solution is not
collapsed at the radii `r` with `(c r)² ≤ b - t`. With `Θ` a multiple of `h⁻²` and a loss
`D = O(h⁸)` this tends to `0` with `h`. Canonical neighbourhoods are only needed at the times of
the surgeries, on both sides.

* `Riemannian.Surgery.Stage.EntropyGe`.
* `Riemannian.Surgery.History.entropyGe`, `History.exists_mul_pow_le_volume`.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- The entropy of the metric of the stage at time `t` at the scale `τ` is at least `μ`. -/
def Stage.EntropyGe (S : Stage.{u}) (t τ μ : ℝ) : Prop :=
  ∀ w : S.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w → (∀ x, 0 < w x) →
    ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ∫ x, w x ∂(Riemannian.volumeMeasure (S.metric t)) = 1 →
        μ ≤ Global.entropy (S.metric t) τ w

/-- A smaller bound holds as well. -/
theorem Stage.EntropyGe.mono {S : Stage.{u}} {t τ μ μ' : ℝ} (h : S.EntropyGe t τ μ)
    (hle : μ' ≤ μ) : S.EntropyGe t τ μ' := fun w hw hpos _ _ hone => hle.trans (h w hw hpos hone)

/-- A bound at the start of a stage passes to the later times of it. -/
theorem Stage.EntropyGe.of_start {S : Stage.{u}} {t τ μ : ℝ} (ht : t ∈ Icc S.start S.finish)
    (hτ : 0 < τ) (h : S.EntropyGe S.start (τ + (t - S.start)) μ) : S.EntropyGe t τ μ :=
  fun _ hw hpos _ _ hone => le_entropy_of_flow S.flow ht hτ (fun u hu hpos => h u hu hpos) hw hpos hone

variable {P : SurgeryParams}
  {S : Stage.{u}} {H : History S} {b c μ D : ℝ}

/-- **The entropy at the starts of the stages.** The surgery input is `hloss`. -/
theorem History.entropyGe_start (hΘ : Real.exp 4 ≤ P.Θ) (hD : 0 ≤ D)
    (hloss : ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
      IsSurgery P A B old → A.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
      HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
      ∀ τ ∈ Ioc 0 b, ∀ ν ≤ μ, A.EntropyGe A.finish τ ν → B.EntropyGe B.start τ (ν - D)) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P c → S.start < c →
      (∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) → ∀ τ ∈ Ioc 0 (b - S.start),
        S.EntropyGe S.start τ (μ - D * (1 + 326 * S.start * P.Θ)) := by
  have hΘ0 : 0 < P.Θ := (Real.exp_pos 4).trans_le hΘ
  intro S H
  induction H with
  | start S =>
    intro hH _ _ hinit τ hτ
    obtain ⟨h0, -, -⟩ := hH
    rw [show (History.start S).first = S from rfl] at hinit
    rw [h0] at hτ ⊢
    exact (hinit τ (by simpa using hτ)).mono (by linarith)
  | surgery H B old ih =>
    rename_i A
    intro hH hCN hc hinit τ hτ
    obtain ⟨hHA, hsurg, hB⟩ := hH
    have hA := hHA.isValid
    have hlt := A.start_lt_finish
    have hBt := hsurg.time_eq
    have hCN' := hCN.1
    have hnew : HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r :=
      hCN.2 _ (left_mem_Icc.2 B.start_lt_finish.le) hc
    have hlast : HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r := by
      have hfin : A.finish ∈ Icc A.start A.finish := right_mem_Icc.2 hlt.le
      cases H with
      | start => exact hCN' _ hfin (by linarith)
      | surgery => exact hCN'.2 _ hfin (by linarith)
    have hτ' : τ + (A.finish - A.start) ∈ Ioc 0 (b - A.start) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hτb : τ ∈ Ioc 0 b := ⟨hτ.1, by linarith [hτ.2, hB.start_nonneg]⟩
    cases H with
    | start =>
      obtain ⟨h0, -, -⟩ := hHA
      have hbd : A.EntropyGe A.finish τ μ := by
        refine Stage.EntropyGe.of_start (right_mem_Icc.2 hlt.le) (by linarith [hτ.1]) ?_
        have h := hinit (τ + (A.finish - A.start)) ⟨hτ'.1, by linarith [hτ'.2]⟩
        rwa [show ((History.start A).surgery B old).first = A from rfl, ← h0] at h
      refine (hloss A B old hsurg hA hB hlast hnew τ hτb μ le_rfl hbd).mono ?_
      linarith [mul_nonneg hD (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 326)
        hB.start_nonneg) hΘ0.le)]
    | surgery H' A' old' =>
      obtain ⟨-, hsurg', -⟩ := id hHA
      have hspace : 1 ≤ 326 * (A.finish - A.start) * P.Θ :=
        one_le_mul_sub_mul_threshold hA.start_nonneg A.flow hA.pinched hΘ hA.scal_le
          hsurg'.scal_le_half hsurg.exists_scal_eq
      have hbd := Stage.EntropyGe.of_start (right_mem_Icc.2 hlt.le) (by linarith [hτ.1])
        (ih hHA hCN' (by linarith) hinit _ hτ')
      have hν := mul_nonneg hD (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 326) hA.start_nonneg) hΘ0.le))
      refine (hloss A B old hsurg hA hB hlast hnew τ hτb _ (by linarith) hbd).mono ?_
      have hcount := mul_le_mul_of_nonneg_left hspace hD
      rw [hBt]
      linarith

/-- **The entropy along a bubbling-off solution.** -/
theorem History.entropyGe (hΘ : Real.exp 4 ≤ P.Θ) (hD : 0 ≤ D)
    (hloss : ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
      IsSurgery P A B old → A.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
      HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
      ∀ τ ∈ Ioc 0 b, ∀ ν ≤ μ, A.EntropyGe A.finish τ ν → B.EntropyGe B.start τ (ν - D))
    (hH : H.IsBubblingOff P) (hCN : H.CanonicalBefore P c) (hc : S.start < c) (hinit : ∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) {t : ℝ}
    (ht : t ∈ Icc S.start S.finish) {τ : ℝ} (hτ : τ ∈ Ioc 0 (b - t)) :
    S.EntropyGe t τ (μ - D * (1 + 326 * t * P.Θ)) := by
  have hΘ0 : 0 < P.Θ := (Real.exp_pos 4).trans_le hΘ
  refine (Stage.EntropyGe.of_start ht (by linarith [hτ.1]) (History.entropyGe_start hΘ hD hloss
    hH hCN hc hinit _ ⟨by linarith [hτ.1, ht.1], by linarith [hτ.2]⟩)).mono ?_
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.1 hΘ0.le) hD
  linarith

/-- **Non-collapsing of a bubbling-off solution.** There are constants `c₀` and `C` such that a
ball of radius `r` at time `t` with `(c₀ r)² ≤ b - t` and `|Rm| ≤ r⁻²` contains balls of all
radii `s ≤ r` about its centre of volume at least `exp (μ - D (1 + 326 t Θ) - C) s³`. -/
theorem History.exists_mul_pow_le_volume : ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ,
    ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S} {b c μ D : ℝ},
      Real.exp 4 ≤ P.Θ → 0 ≤ D →
      (∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
        IsSurgery P A B old → A.IsValid P → B.IsValid P →
        HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
        HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
        ∀ τ ∈ Ioc 0 b, ∀ ν ≤ μ, A.EntropyGe A.finish τ ν → B.EntropyGe B.start τ (ν - D)) →
      H.IsBubblingOff P → H.CanonicalBefore P c → S.start < c →
      (∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) → ∀ t ∈ Icc S.start S.finish,
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] (x : S.space.carrier)
        (r : ℝ), 0 < r → (c₀ * r) ^ 2 ≤ b - t →
        (∀ y ∈ Riemannian.ball (S.metric t) x r,
          curvatureNorm (S.metric t) y ≤ (r ^ 2)⁻¹) →
        ∀ s ∈ Ioc 0 r, ENNReal.ofReal (Real.exp (μ - D * (1 + 326 * t * P.Θ) - C) * s ^ 3) ≤
          Riemannian.volumeMeasure (S.metric t) (Riemannian.ball (S.metric t) x s) := by
  obtain ⟨c₀, hc₀, C, hC⟩ := exists_mul_pow_le_volume_of_le_entropy 3
  refine ⟨c₀, hc₀, C, fun hΘ hD hloss hH hCN hc hinit t ht _ _ x r hr hτ hRm =>
    hC _ x r _ hr hRm fun w hw hpos hone =>
      History.entropyGe hΘ hD hloss hH hCN hc hinit ht ⟨pow_pos (mul_pos hc₀.1 hr) 2, hτ⟩
        w hw hpos hone⟩

end Riemannian.Surgery
