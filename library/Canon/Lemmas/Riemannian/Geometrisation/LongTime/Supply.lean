/-
The supply of almost geometric metrics from histories on long horizons.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Component
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBound
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Truncation

/-!
# Almost geometric metrics from the flow with surgery

Let bubbling-off solutions from a multiple of `g₀` exist up to every horizon with `M` embedded at
all times.  On a long horizon the normalised volume drops little between `t / 2` and `t` for some
late time `t`.  If the curvature is locally controlled at late times, and at a time of small drop
every point that is not thin at a level `j` has curvature at least `-c j⁻²` on the ball of radius
`c j` and is then almost hyperbolic, the normalised metric at `t`, restricted to `M`, is almost
geometric with `θ j = c j³/(j+1)`, has `R ≥ -6` and no more volume than `g₀`.

## Main results

* `Geometrisation.supply_almostGeometric`: the first hypothesis of
  `Geometrisation.exists_hasConstantCurvature_of_almostGeometric`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

namespace Geometrisation

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Supply.** The property `Good k d` stands for what the estimates ask of the histories: the
smallness of their parameters against the level `k`, the initial scale `d` and the horizon, and
canonical neighbourhoods and non-collapsing. -/
theorem supply_almostGeometric {c rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hc : ∀ j, 0 < c j ∧ c j ≤ 1)
    (Good : ℕ → ℝ → SurgeryParams → ∀ S : Stage.{u}, History S → Prop)
    (hGood : ∀ k d P, History.IsTruncationStable (Good k d P))
    (hflow : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∃ d > 0, ∀ k : ℕ, ∀ T > 0, ∃ (P : SurgeryParams) (S : Stage.{u}) (H : History S),
        S.finish = T ∧ H.IsBubblingOff P ∧ H.CapsNonneg ∧ H.first.HasScalBound d 0 ∧
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤
          (Riemannian.volumeMeasure g₀).real univ ∧
        Good k d P S H ∧
        H.ForallTimes fun A _ => ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x))
    (hlocal : ∀ k : ℕ, ∃ ε > 0, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (d : ℝ),
      0 < d → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 → Good k d P S H →
      d ≤ ε * S.finish → ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        HasLocalControl (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) k rbar K)
    (hcurv : ∀ k : ℕ, ∃ ε > 0, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (d : ℝ),
      0 < d → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 → Good k d P S H →
      d ≤ ε * S.finish → ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)))
    (hlarge : ∀ k : ℕ, ∃ ε > 0, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (d : ℝ),
      0 < d → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 → Good k d P S H →
      d ≤ ε * S.finish →
      H.volumeAt (S.finish / 2) * (S.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
        S.volume S.finish * (S.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier], ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)) →
        IsHyperbolicNear (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) k x) :
    ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g (fun j => c j ^ 3 / (j + 1)) rbar K k := by
  intro g₀ h6 k
  obtain ⟨d, hd, hd'⟩ := hflow g₀ h6
  obtain ⟨ε₁, hε₁, h₁⟩ := hlocal k
  obtain ⟨ε₂, hε₂, h₂⟩ := hcurv k
  obtain ⟨ε₃, hε₃, h₃⟩ := hlarge k
  set ε := min ε₁ (min ε₂ ε₃) with hεdef
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  set V := (Riemannian.volumeMeasure g₀).real univ
  set t₀ := d / ε
  have ht₀ : 0 < t₀ := div_pos hd hε
  -- the number of dyadic steps
  set V₁ := V * (4 : ℝ) ^ ((3 : ℝ) / 2)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ V₁ / N ≤ ε := by
    obtain ⟨n, hn⟩ := exists_nat_ge (V₁ / ε)
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [(div_le_iff₀ hε).1 hn]
  obtain ⟨P, S, H, hfin, hbo, hcaps, h0, hV, hgood, hemb⟩ :=
    hd' k (2 ^ N * t₀) (by positivity)
  -- the normalised volume
  set f : ℝ → ℝ := fun t => H.volumeAt t * (t + d) ^ (-(3 : ℝ) / 2) with hf
  have htN : ∀ i ≤ N, 2 ^ i * t₀ ∈ Ioc 0 S.finish := fun i hi =>
    ⟨by positivity, hfin ▸ mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hi) ht₀.le⟩
  have hfN : 0 ≤ f (2 ^ N * t₀) := by
    simp only [hf]
    rw [← hfin, History.volumeAt_of_start_le S.start_lt_finish.le]
    refine mul_nonneg ?_ (Real.rpow_nonneg (by rw [hfin]; positivity) _)
    borelize S.space.carrier
    rw [Stage.volume_eq]
    exact measureReal_nonneg
  have hf0 : f t₀ ≤ V₁ := by
    obtain ⟨A, H₀, hA, hbo₀, hcaps₀, hs₀, hv₀, -, -, hle⟩ :=
      hbo.exists_truncation (d := d) (t := t₀) (by simpa using htN 0 (Nat.zero_le _))
    have hb := (History.normalised_bounds hd hbo₀ (hcaps₀ hcaps) (hs₀ h0) t₀
      ⟨hA ▸ A.start_lt_finish.le, hA.ge⟩).2
    rw [hv₀] at hb
    refine ((mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)).trans hb).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg (by norm_num) _))
    rw [Real.mul_rpow (by norm_num) hd.le, mul_assoc, mul_assoc,
      mul_comm (d ^ (-(3 : ℝ) / 2)), ← mul_assoc ((4 : ℝ) ^ _), ← Real.rpow_add (by norm_num)]
    norm_num
  obtain ⟨i, hi, hdrop⟩ := LongTime.exists_dyadic_drop_le (f := f) hN0 hfN
  set t := 2 ^ (i + 1) * t₀ with ht
  have hhalf : t / 2 = 2 ^ i * t₀ := by rw [ht, pow_succ]; ring
  have ht0 : 0 < t := (htN _ hi).1
  -- the history up to `t`
  obtain ⟨A, H', hA, hbo', hcaps', hs', hv', hstable, hbefore, hle⟩ :=
    hbo.exists_truncation (d := d) (htN _ hi)
  have hgood' := hstable _ (hGood k d P) hgood
  have hemb' := hstable (fun _ H => H.ForallTimes fun A _ => ∃ e : M → A.space.carrier,
      ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ Function.Injective e ∧
        ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x))
    (History.isTruncationStable_forallTimes fun _ _ _ _ _ _ hp => hp) hemb
  obtain ⟨e, he, heinj, hed⟩ : ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
      Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x) := by
    cases H' with
    | start A => exact hemb' _ (right_mem_Icc.2 A.start_lt_finish.le)
    | surgery H' A old => exact hemb'.2 _ (right_mem_Icc.2 A.start_lt_finish.le)
  have hdt : ∀ ε' ≥ ε, d ≤ ε' * A.finish := fun ε' hε' => by
    have h1 : d ≤ ε * t := calc
      d = ε * t₀ := by simp only [t₀]; field_simp
      _ ≤ ε * t := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left ht₀.le (one_le_pow₀ one_le_two)) hε.le
    rw [hA]
    exact h1.trans (mul_le_mul_of_nonneg_right hε' ht0.le)
  have hsmall : H'.volumeAt (A.finish / 2) * (A.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
      A.volume A.finish * (A.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε := by
    rw [hA, hbefore _ (half_lt_self ht0)]
    have hmono := mul_le_mul_of_nonneg_right hle
      (Real.rpow_nonneg (by linarith : 0 ≤ t + d) (-(3 : ℝ) / 2))
    refine le_trans ?_ ((hdrop.trans (div_le_div_of_nonneg_right hf0 N.cast_nonneg)).trans hN)
    simp only [hf, ← hhalf]
    linarith
  borelize A.space.carrier
  obtain ⟨hR, hvol⟩ := History.exists_normalised_metric hd hbo' (hcaps' hcaps) (hs' h0)
    (right_mem_Icc.2 A.start_lt_finish.le)
  rw [hv'] at hvol
  have hgeo : IsAlmostGeometric (scaleMetric (A.metric A.finish) (4 * (A.finish + d))⁻¹)
      (fun j => c j ^ 3 / (j + 1)) rbar K k := by
    refine ⟨fun j hj x => ?_, h₁ P A H' d hd hbo' (hcaps' hcaps) (hs' h0) hgood'
      (hdt _ (min_le_left _ _))⟩
    by_cases hx : IsThinAt (scaleMetric (A.metric A.finish) (4 * (A.finish + d))⁻¹) j x
    · exact .inl hx
    · have hb := h₂ P A H' d hd hbo' (hcaps' hcaps) (hs' h0) hgood'
        (hdt _ ((min_le_right _ _).trans (min_le_left _ _))) j hj x hx
      exact .inr ⟨le_volume_ball_one_of_not_isThinAt hx (hc j).1 (hc j).2 hb,
        h₃ P A H' d hd hbo' (hcaps' hcaps) (hs' h0) hgood'
          (hdt _ ((min_le_right _ _).trans (min_le_right _ _)))
          (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))) j hj x hx hb⟩
  obtain ⟨g, hgR, hgV, hggeo⟩ := exists_comap_isAlmostGeometric he heinj hed hgeo
  exact ⟨g, hgR (-6) hR, ((hgV.trans hvol).trans hV).trans (le_add_of_nonneg_right (by positivity)),
    hggeo⟩

end Geometrisation
