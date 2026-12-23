/-
The normalised metric at a late time of a bubbling-off solution.
-/
import Canon.Lemmas.Riemannian.Geometrisation.VolumeDecay
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Global.Variation
import Canon.Lemmas.Riemannian.Surgery.Existence.History

/-!
# Normalised metrics of bubbling-off solutions

Let the caps of a bubbling-off solution have non-negative scalar curvature, and let it start with
`R ≥ -3/(2d)` and volume `V₀`.  Then `R ≥ -3/(2(t+d))` at all times, `V (t) (t+d)^(-3/2)` does not
increase across the surgeries either, and so the metric `g (t) / (4 (t + d))` has `R ≥ -6` and at
most the volume of `g (0) / (4 d)`.  A history on a finite horizon suffices for the long-time
argument: between dyadic times the normalised volume drops little somewhere.

## Main results

* `Riemannian.Surgery.History.normalised_bounds`: the two bounds.
* `Riemannian.Surgery.History.exists_normalised_metric`: the normalised metric.
* `LongTime.exists_dyadic_drop_le`: a dyadic interval with small drop.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace LongTime

/-- A function that is non-negative at `2^N t₀` drops on one of the dyadic intervals from `t₀` up
to there by at most the `N`th part of its value at `t₀`. -/
theorem exists_dyadic_drop_le {f : ℝ → ℝ} {t₀ : ℝ} {N : ℕ} (hN : 0 < N)
    (h0 : 0 ≤ f (2 ^ N * t₀)) :
    ∃ i < N, f (2 ^ i * t₀) - f (2 ^ (i + 1) * t₀) ≤ f t₀ / N := by
  by_contra! h
  have hsum := Finset.sum_range_sub' (fun i => f (2 ^ i * t₀)) N
  have hlt : ∑ _i ∈ Finset.range N, f t₀ / N <
      ∑ i ∈ Finset.range N, (f (2 ^ i * t₀) - f (2 ^ (i + 1) * t₀)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN.ne') fun i hi =>
      h i (Finset.mem_range.1 hi)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')] at hlt
  simp only [pow_zero, one_mul] at hlt
  linarith

end LongTime

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams} {A B S : Stage.{u}} {d : ℝ}

/-- The volume of a stage at a time. -/
noncomputable def Stage.volume (S : Stage.{u}) (t : ℝ) : ℝ :=
  letI : MeasurableSpace S.space.carrier := borel _
  haveI : BorelSpace S.space.carrier := ⟨rfl⟩
  (Riemannian.volumeMeasure (S.metric t)).real univ

/-- The volume may be taken for any Borel structure. -/
theorem Stage.volume_eq (S : Stage.{u}) [m : MeasurableSpace S.space.carrier]
    [BorelSpace S.space.carrier] (t : ℝ) :
    S.volume t = (Riemannian.volumeMeasure (S.metric t)).real univ := by
  borelize S.space.carrier
  rfl

/-- The bound on the scalar curvature that the normalisation needs, at a time of a stage. -/
def Stage.HasScalBound (S : Stage.{u}) (d t : ℝ) : Prop :=
  ∀ x, -3 / (2 * (t + d)) ≤ Global.scal (S.metric t) x

/-- The bound on the scalar curvature is kept on a stage. -/
theorem Stage.hasScalBound (hd : 0 < S.start + d) (h : S.HasScalBound d S.start) {t : ℝ}
    (ht : t ∈ Icc S.start S.finish) : S.HasScalBound d t := fun x => by
  have := S.flow.neg_div_le_scal (n := 3) (by norm_num) hd (fun y => by simpa using h y) ht x
  simpa using this

/-- The normalised volume does not increase on a stage. -/
theorem Stage.antitoneOn_volume (hd : 0 < S.start + d) (h : S.HasScalBound d S.start) :
    AntitoneOn (fun t => S.volume t * (t + d) ^ (-(3 : ℝ) / 2)) (Icc S.start S.finish) := by
  let : MeasurableSpace S.space.carrier := borel _
  have : BorelSpace S.space.carrier := ⟨rfl⟩
  have hc : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  have h3 : ∀ y, -((3 : ℕ) : ℝ) / (2 * (S.start + d)) ≤ Global.scal (S.metric S.start) y :=
    fun y => by rw [hc]; exact h y
  have := S.flow.antitoneOn_normalisedVolume (n := 3) (by norm_num) hd
    (fun t ht => (Global.hasDerivWithinAt_volume S.flow ht).continuousWithinAt)
    (fun t ht => (Global.hasDerivWithinAt_volume S.flow (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) h3
  rw [hc] at this
  exact this

/-- Both bounds pass a surgery whose caps have non-negative scalar curvature. -/
theorem IsSurgery.bounds_start {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}
    (h : IsSurgery P A B old) (hd : 0 < A.finish + d)
    (hcap : ∀ x ∉ old.source, 0 ≤ Global.scal (B.metric B.start) x)
    (hA : A.HasScalBound d A.finish) :
    B.HasScalBound d B.start ∧ B.volume B.start ≤ A.volume A.finish := by
  have hts : B.start = A.finish := h.time_eq
  refine ⟨fun x => ?_, ?_⟩
  · rw [hts] at hcap
    by_cases hx : x ∈ old.source
    · rw [Global.scal_comp_eq h.contMDiffOn_old h.isometry hx, hts]
      exact hA (old x)
    · rw [hts]
      exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)).trans (hcap x hx)
  · borelize A.space.carrier B.space.carrier
    have hV := h.volume_le
    rw [← Stage.volume_eq, ← Stage.volume_eq] at hV
    exact hV

namespace History

/-- Every cap of the history has non-negative scalar curvature when it is put in. -/
def CapsNonneg : {S : Stage.{u}} → History S → Prop
  | _, .start _ => True
  | _, .surgery H B old => H.CapsNonneg ∧ ∀ x ∉ old.source, 0 ≤ Global.scal (B.metric B.start) x

/-- **The normalised bounds along a history.** -/
theorem normalised_bounds (hd : 0 < d) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CapsNonneg →
      H.first.HasScalBound d 0 → ∀ t ∈ Icc S.start S.finish, S.HasScalBound d t ∧
        S.volume t * (t + d) ^ (-(3 : ℝ) / 2) ≤ H.first.volume 0 * d ^ (-(3 : ℝ) / 2) := by
  intro S H
  induction H with
  | start S =>
    intro hbo _ h0 t ht
    obtain ⟨hs, -, -⟩ := hbo
    have h0' : S.HasScalBound d S.start := hs.symm ▸ h0
    have hd' : 0 < S.start + d := by linarith
    refine ⟨Stage.hasScalBound hd' h0' ht, ?_⟩
    have := Stage.antitoneOn_volume hd' h0' (left_mem_Icc.2 S.start_lt_finish.le) ht ht.1
    simpa [History.first, hs] using this
  | @surgery A H B old ih =>
    intro hbo hcaps h0 t ht
    obtain ⟨hA, hsurg, hB⟩ := hbo
    obtain ⟨hR, hV⟩ := ih hA hcaps.1 h0 A.finish (right_mem_Icc.2 A.start_lt_finish.le)
    have hdA : 0 < A.finish + d := by linarith [hB.start_nonneg, hsurg.time_eq]
    obtain ⟨hR', hV'⟩ := hsurg.bounds_start hdA hcaps.2 hR
    have hd' : 0 < B.start + d := by rwa [hsurg.time_eq]
    refine ⟨Stage.hasScalBound hd' hR' ht, ?_⟩
    have hanti := Stage.antitoneOn_volume hd' hR' (left_mem_Icc.2 B.start_lt_finish.le) ht ht.1
    simp only at hanti
    refine hanti.trans (le_trans ?_ hV)
    rw [hsurg.time_eq] at hV' ⊢
    exact mul_le_mul_of_nonneg_right hV' (Real.rpow_nonneg hdA.le _)

/-- **The normalised metric.** If a bubbling-off solution starts from `λ g₀` with `R ≥ -6` for
`g₀`, `d = λ / 4`, then at every time `g (t) / (4 (t + d))` has `R ≥ -6` and volume at most that of
`g (0) / (4 d)`. -/
theorem exists_normalised_metric {H : History S} [MeasurableSpace S.space.carrier]
    [BorelSpace S.space.carrier] (hd : 0 < d) (hH : H.IsBubblingOff P)
    (hcaps : H.CapsNonneg) (h0 : H.first.HasScalBound d 0) {t : ℝ}
    (ht : t ∈ Icc S.start S.finish) :
    (∀ x, -6 ≤ Global.scal (scaleMetric (S.metric t) (4 * (t + d))⁻¹) x) ∧
      (Riemannian.volumeMeasure (scaleMetric (S.metric t) (4 * (t + d))⁻¹)).real univ ≤
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) := by
  obtain ⟨hR, hV⟩ := normalised_bounds hd hH hcaps h0 t ht
  have htd : 0 < t + d := by linarith [hH.isValid.start_nonneg, ht.1]
  have hc : 0 < (4 * (t + d))⁻¹ := by positivity
  refine ⟨fun x => ?_, ?_⟩
  · rw [Global.scal_scaleMetric hc, inv_inv]
    have h := mul_le_mul_of_nonneg_left (hR x) (by positivity : (0 : ℝ) ≤ 4 * (t + d))
    refine le_trans (le_of_eq ?_) h
    field_simp
    norm_num
  · have hvol := (Stage.volume_eq S t).symm
    rw [Measure.real, volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real, hvol]
    have e : (√((4 * (t + d))⁻¹) : ℝ) ^ 3 =
        (4 : ℝ) ^ (-(3 : ℝ) / 2) * (t + d) ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul
        (by positivity), ← Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) htd.le]
      norm_num
    rw [e, Real.mul_rpow (by norm_num) hd.le, mul_assoc, mul_comm ((t + d) ^ _) (S.volume t),
      mul_left_comm (H.first.volume 0)]
    exact mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg (by norm_num) _)

end History

end Riemannian.Surgery
