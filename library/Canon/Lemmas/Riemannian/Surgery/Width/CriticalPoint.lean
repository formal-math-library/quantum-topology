/-
Strong convergence of almost critical sequences of the perturbed energy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.FastSubsequence
import Canon.Lemmas.Riemannian.Surgery.Width.FirstVariation
import Canon.Lemmas.Riemannian.Surgery.Width.PerturbedDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Almost critical sequences converge strongly

Let `u k` be maps of the plane into a compact set where the field `G` of inner products is bounded,
with bounded perturbed energy of exponent `a = 1 + ε`, converging uniformly, and almost critical
along their differences.  Strong monotonicity makes the derivatives Cauchy in the weighted
`L^{2a}` sense, so a subsequence of them converges almost everywhere with an integrable majorant of
the energy densities.  Energy, first variation and weak derivative pass to such a limit.

## Main definitions

* `Riemannian.Width.derivPair`: the two columns of a linear map of the plane.
* `Riemannian.Width.growth`: `σ (1 + s / σ) ^ (1 + ε)`, the size of the density.

## Main results

* `Riemannian.Width.perturbedVariation_eq_integral`, `perturbedEnergy_eq_integral`.
* `Riemannian.Width.exists_subseq_tendsto_fderiv`: the strong convergence.
* `Riemannian.Width.tendsto_integral_variation`, `tendsto_integral_perturbedDensity`,
  `integral_smul_apply_eq_neg`: what passes to the limit.
-/

open MeasureTheory Filter Set Complex
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The values of a linear map of the plane at `1` and `I`. -/
def derivPair (T : ℂ →L[ℝ] E) : E × E := (T 1, T I)

/-- The size of the perturbed density at the squared length `s`. -/
def growth (σ ε s : ℝ) : ℝ := σ * (1 + s / σ) ^ (1 + ε)

theorem derivPair_sub (S T : ℂ →L[ℝ] E) : derivPair (S - T) = derivPair S - derivPair T := rfl

/-- The pair of columns is at most twice the operator norm, squared. -/
theorem pairSq_derivPair_le (T : ℂ →L[ℝ] E) : pairSq (derivPair T) ≤ 2 * ‖T‖ ^ 2 := by
  have h1 : ‖T 1‖ ≤ ‖T‖ := by simpa using T.le_opNorm 1
  have h2 : ‖T I‖ ≤ ‖T‖ := by simpa using T.le_opNorm I
  simp only [pairSq, derivPair]
  nlinarith [norm_nonneg (T 1), norm_nonneg (T I)]

/-- The operator norm is controlled by the pair of columns. -/
theorem sq_norm_le_pairSq_derivPair (T : ℂ →L[ℝ] E) : ‖T‖ ^ 2 ≤ 2 * pairSq (derivPair T) := by
  have h : ‖T‖ ≤ ‖T 1‖ + ‖T I‖ := T.opNorm_le_bound (by positivity) fun z => by
    have hz : T z = z.re • T 1 + z.im • T I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (abs_re_le_norm z) (norm_nonneg _)).trans_eq (mul_comm _ _))
      ((mul_le_mul_of_nonneg_right (abs_im_le_norm z) (norm_nonneg _)).trans_eq (mul_comm _ _))
  simp only [pairSq, derivPair]
  nlinarith [norm_nonneg T, sq_nonneg (‖T 1‖ - ‖T I‖)]

theorem growth_nonneg {σ ε s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) : 0 ≤ growth σ ε s := by
  unfold growth; positivity

/-- The size at a sum is at most four times the sum of the sizes. -/
theorem growth_add_le {σ ε s t : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : growth σ ε (s + t) ≤ 4 * (growth σ ε s + growth σ ε t) := by
  have key : ∀ p q : ℝ, 0 ≤ p → p ≤ q → growth σ ε (p + q) ≤ 4 * growth σ ε q := by
    intro p q hp hpq
    have hq : 0 ≤ q / σ := div_nonneg (hp.trans hpq) hσ.le
    calc growth σ ε (p + q) ≤ σ * (2 * (1 + q / σ)) ^ (1 + ε) := by
          have h0 : 0 ≤ (p + q) / σ := div_nonneg (by linarith) hσ.le
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ (by linarith)) hσ.le
          have : p / σ ≤ q / σ := div_le_div_of_nonneg_right hpq hσ.le
          rw [add_div]
          linarith
      _ ≤ 4 * growth σ ε q := by
          rw [growth, Real.mul_rpow two_pos.le (by linarith)]
          have h4 : (2 : ℝ) ^ (1 + ε) ≤ 4 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) + ε ≤ 2)).trans_eq
              (by rw [Real.rpow_two]; norm_num)
          calc σ * ((2 : ℝ) ^ (1 + ε) * (1 + q / σ) ^ (1 + ε))
              ≤ σ * (4 * (1 + q / σ) ^ (1 + ε)) := by gcongr
            _ = _ := by ring
  rcases le_total s t with h | h
  · linarith [key s t hs h, growth_nonneg (ε := ε) hσ hs]
  · have := key t s ht h
    rw [add_comm s t]
    linarith [growth_nonneg (ε := ε) hσ ht]

/-- The size is monotone, and scales at most with the square of a factor at least one. -/
theorem growth_le_of_le_mul {σ ε s t k : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (h : s ≤ k * t) : growth σ ε s ≤ k ^ 2 * growth σ ε t := by
  have ht' : 0 ≤ t / σ := div_nonneg ht hσ.le
  calc growth σ ε s ≤ σ * (k * (1 + t / σ)) ^ (1 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hσ.le
        rw [mul_add, mul_one, mul_div_assoc']
        exact add_le_add hk (div_le_div_of_nonneg_right h hσ.le)
    _ ≤ k ^ 2 * growth σ ε t := by
        rw [growth, Real.mul_rpow (by linarith) (by positivity)]
        calc σ * (k ^ (1 + ε) * (1 + t / σ) ^ (1 + ε))
            ≤ σ * (k ^ 2 * (1 + t / σ) ^ (1 + ε)) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le hk (by linarith)).trans_eq (Real.rpow_two k)
          _ = _ := by ring

/-- The size of a pair is controlled by the weighted power of the operator norm and the area. -/
theorem growth_derivPair_le {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℂ →L[ℝ] E) :
    growth σ ε (pairSq (derivPair T)) ≤ 16 * (σ + σ ^ (-ε) * ‖T‖ ^ (2 + 2 * ε)) := by
  refine (growth_le_of_le_mul hσ hε hε1 (pairSq_nonneg _) one_le_two (sq_nonneg ‖T‖)
    (pairSq_derivPair_le T)).trans ?_
  set s := ‖T‖ ^ 2 / σ
  have hs : 0 ≤ s := by positivity
  have h1 : (1 + s) ^ (1 + ε) ≤ 4 * (1 + s ^ (1 + ε)) := by
    have := growth_add_le (σ := 1) one_pos hε hε1 zero_le_one hs
    rcases le_total s 1 with h | h
    · calc (1 + s) ^ (1 + ε) ≤ (2 : ℝ) ^ (1 + ε) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ ≤ _ := by
            have := Real.rpow_nonneg hs (1 + ε)
            rw [Real.rpow_two]
            linarith
    · calc (1 + s) ^ (1 + ε) ≤ (2 * s) ^ (1 + ε) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ = (2 : ℝ) ^ (1 + ε) * s ^ (1 + ε) := Real.mul_rpow two_pos.le hs
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * s ^ (1 + ε) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (Real.rpow_nonneg hs _)
        _ ≤ _ := by rw [Real.rpow_two]; linarith
  have h2 : σ * s ^ (1 + ε) = σ ^ (-ε) * ‖T‖ ^ (2 + 2 * ε) := by
    rw [Real.div_rpow (sq_nonneg _) hσ.le, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      mul_add, mul_one, Real.rpow_add hσ, Real.rpow_one, Real.rpow_neg hσ.le]
    field_simp
  calc (2 : ℝ) ^ 2 * growth σ ε (‖T‖ ^ 2) ≤ (2 : ℝ) ^ 2 * (σ * (4 * (1 + s ^ (1 + ε)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hσ.le) (by positivity)
    _ = _ := by rw [← h2]; ring

/-- The weighted power of the operator norm is controlled by the size of the pair. -/
theorem rpow_norm_le_growth {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℂ →L[ℝ] E) :
    σ ^ (-ε) * ‖T‖ ^ (2 + 2 * ε) ≤ 4 * growth σ ε (pairSq (derivPair T)) := by
  set s := pairSq (derivPair T) with hs'
  have hs : 0 ≤ s := pairSq_nonneg _
  have h1 : ‖T‖ ^ (2 + 2 * ε) ≤ (2 * s) ^ (1 + ε) := by
    calc ‖T‖ ^ (2 + 2 * ε) = (‖T‖ ^ 2) ^ (1 + ε) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (sq_norm_le_pairSq_derivPair T) (by linarith)
  calc σ ^ (-ε) * ‖T‖ ^ (2 + 2 * ε) ≤ σ ^ (-ε) * (2 * s) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hσ.le _)
    _ = σ * (2 * s / σ) ^ (1 + ε) := by
        rw [Real.div_rpow (by positivity) hσ.le, Real.rpow_neg hσ.le, Real.rpow_add hσ,
          Real.rpow_one]
        field_simp
    _ ≤ growth σ ε (2 * s) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hσ.le
        linarith
    _ ≤ 2 ^ 2 * growth σ ε s :=
        growth_le_of_le_mul hσ hε hε1 (by positivity) one_le_two hs le_rfl
    _ = _ := by norm_num

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : Set E}
  {c L ε : ℝ}

/-- The variation is bounded by the sizes of the derivatives. -/
theorem IsBoundedForm.abs_variation_le (h : IsBoundedForm G D K c L) {σ : ℝ} (hσ : 0 < σ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {x : E} (hx : x ∈ K) (P : E × E) (ξ : E) (R : E × E) :
    |variation G D σ ε x P ξ R| ≤
      4 * (L * (1 + L)) * (1 + ‖ξ‖) * (growth σ ε (pairSq P) + growth σ ε (pairSq R)) := by
  have hL : 0 < L := h.pos.trans_le h.le
  set s := pairSq P + pairSq R
  have hs : 0 ≤ s := add_nonneg (pairSq_nonneg _) (pairSq_nonneg _)
  have hw : weight σ ε (pairForm (G x) P P) ≤ (1 + L) * (1 + s / σ) ^ ε := by
    have h0 := h.pairForm_nonneg hx P
    have hup : pairForm (G x) P P ≤ L * s := (h.upper_pair hx P).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pairSq_nonneg R)) hL.le)
    refine (Real.rpow_le_rpow (by positivity) (?_ : 1 + pairForm (G x) P P / σ ≤
      (1 + L) * (1 + s / σ)) hε).trans ?_
    · have h1 : pairForm (G x) P P / σ ≤ L * (s / σ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hup hσ.le
      have h2 : 0 ≤ s / σ := div_nonneg hs hσ.le
      nlinarith
    · rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by linarith) hε1) (by positivity)
  have hl : |pairForm (G x) P R + pairForm (D x ξ) P P / 2| ≤ L * (1 + ‖ξ‖) * s := by
    have e1 := abs_pairForm_le (P := P) (Q := R) (h.upper x hx) hL.le (p := 1 / 2) (q := 1 / 2)
      (by norm_num) (by norm_num)
    have e2 := abs_pairForm_le (P := P) (Q := P) (h.deriv x hx ξ) (by positivity) (p := 1 / 2)
      (q := 1 / 2) (by norm_num) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have hP := pairSq_nonneg P
    have hR := pairSq_nonneg R
    simp only [s]
    nlinarith [mul_nonneg (mul_nonneg hL.le (norm_nonneg ξ)) hP,
      mul_nonneg (mul_nonneg hL.le (norm_nonneg ξ)) hR, mul_nonneg hL.le hP, mul_nonneg hL.le hR]
  rw [variation, abs_mul, weight, abs_of_nonneg (Real.rpow_nonneg
    (by have := h.pairForm_nonneg hx P; positivity) ε)]
  calc _ ≤ (1 + L) * (1 + s / σ) ^ ε * (L * (1 + ‖ξ‖) * s) :=
        mul_le_mul hw hl (abs_nonneg _) (by positivity)
    _ ≤ (1 + L) * (1 + s / σ) ^ ε * (L * (1 + ‖ξ‖) * (σ * (1 + s / σ))) := by
        gcongr
        rw [mul_add, mul_one, mul_div_cancel₀ _ hσ.ne']
        linarith
    _ = L * (1 + L) * (1 + ‖ξ‖) * growth σ ε s := by
        rw [growth, add_comm (1 : ℝ) ε, Real.rpow_add_one (by positivity)]
        ring
    _ ≤ L * (1 + L) * (1 + ‖ξ‖) * (4 * (growth σ ε (pairSq P) + growth σ ε (pairSq R))) :=
        mul_le_mul_of_nonneg_left (growth_add_le hσ hε hε1 (pairSq_nonneg _) (pairSq_nonneg _))
          (by positivity)
    _ = _ := by ring

/-- The perturbed density is non-negative and at most a multiple of the size. -/
theorem IsBoundedForm.abs_perturbedDensity_le (h : IsBoundedForm G D K c L) {σ : ℝ} (hσ : 0 < σ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {x : E} (hx : x ∈ K) (P : E × E) :
    |perturbedDensity σ ε (pairForm (G x) P P)| ≤ (1 + L) ^ 2 * growth σ ε (pairSq P) := by
  have h0 := h.pairForm_nonneg hx P
  have he : 0 ≤ pairForm (G x) P P / 2 / σ := by positivity
  have hp := le_perturb (a := 1 + ε) (by linarith) he
  rw [perturbedDensity, abs_mul, abs_of_pos hσ, abs_of_nonneg (he.trans hp)]
  refine le_trans ?_ (growth_le_of_le_mul hσ hε hε1 h0 (k := 1 + L)
    (by linarith [h.pos.trans_le h.le]) (pairSq_nonneg P) ((h.upper_pair hx P).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pairSq_nonneg P))))
  rw [growth, perturb, show 1 + 2 * (pairForm (G x) P P / 2 / σ) = 1 + pairForm (G x) P P / σ by
    ring]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 ?_) hσ.le
  have h1 : 0 ≤ (1 + pairForm (G x) P P / σ) ^ (1 + ε) := by positivity
  nlinarith

/-- The first variation, written with the pointwise variation. -/
theorem perturbedVariation_eq_integral {u ξ : ℂ → E}
    (hs : ∀ z v w, G (u z) v w = G (u z) w v) :
    perturbedVariation G (1 + ε) u ξ = ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (u z)
      (derivPair (fderiv ℝ u z)) (ξ z) (derivPair (fderiv ℝ ξ z)) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he : (2 : ℝ) * roundEnergyDensity G u z =
      pairForm (G (u z)) (derivPair (fderiv ℝ u z)) (derivPair (fderiv ℝ u z)) / roundDensity z := by
    simp only [roundEnergyDensity, meanDensity, pairForm, derivPair]
    ring
  simp only [variation, weight, he, add_sub_cancel_left, meanVariation, pairForm, derivPair,
    hs z (fderiv ℝ ξ z 1), hs z (fderiv ℝ ξ z I)]
  ring

/-- The perturbed energy, written with the pointwise density. -/
theorem perturbedEnergy_eq_integral (u : ℂ → E) :
    perturbedEnergy G (1 + ε) u = ∫ z, perturbedDensity (roundDensity z) ε
      (pairForm (G (u z)) (derivPair (fderiv ℝ u z)) (derivPair (fderiv ℝ u z))) :=
  rfl

/-- The pointwise variation is continuous in all its arguments on `K`. -/
theorem continuous_variation (hε : 0 ≤ ε)
    (hGc : ContinuousOn G K) (hDc : ContinuousOn D K) {X : Type*} [TopologicalSpace X]
    {σ : X → ℝ} {x ξ : X → E} {P R : X → E × E} (hσ : Continuous σ) (hσ0 : ∀ z, 0 < σ z)
    (hx : Continuous x) (hxK : ∀ z, x z ∈ K) (hP : Continuous P) (hξ : Continuous ξ)
    (hR : Continuous R) :
    Continuous fun z => variation G D (σ z) ε (x z) (P z) (ξ z) (R z) := by
  have hg : Continuous fun z => G (x z) := hGc.comp_continuous hx hxK
  have hd : Continuous fun z => D (x z) (ξ z) := (hDc.comp_continuous hx hxK).clm_apply hξ
  have hS : Continuous fun z => pairForm (G (x z)) (P z) (P z) :=
    ((hg.clm_apply hP.fst).clm_apply hP.fst).add ((hg.clm_apply hP.snd).clm_apply hP.snd)
  exact ((continuous_const.add (hS.div hσ fun z => (hσ0 z).ne')).rpow_const
    fun _ => Or.inr hε).mul
    ((((hg.clm_apply hP.fst).clm_apply hR.fst).add ((hg.clm_apply hP.snd).clm_apply hR.snd)).add
      ((((hd.clm_apply hP.fst).clm_apply hP.fst).add
        ((hd.clm_apply hP.snd).clm_apply hP.snd)).div_const 2))

/-- The pair of derivatives of a continuously differentiable map is continuous. -/
theorem continuous_derivPair_fderiv {u : ℂ → E} (hu : ContDiff ℝ 1 u) :
    Continuous fun z => derivPair (fderiv ℝ u z) :=
  ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).prodMk
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The size of the derivative, as a function on the plane, is continuous. -/
theorem continuous_growth_pairSq {u : ℂ → E} (hε : 0 ≤ ε) (hu : ContDiff ℝ 1 u) :
    Continuous fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))) := by
  have hP := continuous_derivPair_fderiv hu
  exact continuous_roundDensity.mul ((continuous_const.add (((hP.fst.norm.pow 2).add
    (hP.snd.norm.pow 2)).div continuous_roundDensity fun z => (roundDensity_pos z).ne')).rpow_const
      fun _ => Or.inr (by linarith))

/-- A map with bounded energy density against the round area has integrable size. -/
theorem IsBoundedForm.integrable_growth (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u : ℂ → E} (hu : ContDiff ℝ 1 u) (huK : ∀ z, u z ∈ K) {B : ℝ}
    (hB : ∀ z, roundEnergyDensity G u z ≤ B) :
    Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))) := by
  refine (integrable_roundDensity.const_mul ((2 + 2 * |B| / c) ^ 2)).mono'
    (continuous_growth_pairSq hε hu).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hσ := roundDensity_pos z
  have hc := h.pos
  set P := derivPair (fderiv ℝ u z)
  have hS : pairForm (G (u z)) P P = 2 * roundDensity z * roundEnergyDensity G u z := by
    rw [roundEnergyDensity, mul_assoc, mul_div_cancel₀ _ hσ.ne']
    simp only [P, pairForm, derivPair, meanDensity]
    ring
  have hP : pairSq P ≤ (1 + 2 * |B| / c) * roundDensity z := by
    have h1 := h.lower_pair (huK z) P
    have h2 : roundEnergyDensity G u z ≤ |B| := (hB z).trans (le_abs_self B)
    have h3 : c * pairSq P ≤ 2 * roundDensity z * |B| := by
      rw [hS] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    refine le_add_of_nonneg_of_le hσ.le ((le_div_iff₀ hc).2 ?_)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (growth_nonneg hσ (pairSq_nonneg _))]
  calc growth (roundDensity z) ε (pairSq P)
      ≤ roundDensity z * (1 + (1 + 2 * |B| / c)) ^ (1 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (by have := pairSq_nonneg P; positivity) ?_ (by linarith)) hσ.le
        have := (div_le_iff₀ hσ).2 hP
        linarith
    _ ≤ _ := by
        rw [← add_assoc, one_add_one_eq_two, mul_comm _ (roundDensity z)]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le
          (by have : 0 ≤ 2 * |B| / c := by positivity
              linarith) (by linarith : 1 + ε ≤ (2 : ℝ))).trans_eq (Real.rpow_two _)) hσ.le

/-- A multiple of a sum of sizes dominates the variation along any test map. -/
theorem IsBoundedForm.integrable_variation (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hGc : ContinuousOn G K) (hDc : ContinuousOn D K) {u ξ : ℂ → E} (hu : ContDiff ℝ 1 u)
    (huK : ∀ z, u z ∈ K) (hξ : ContDiff ℝ 1 ξ) {N : ℝ} (hN : ∀ z, ‖ξ z‖ ≤ N)
    (hui : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))))
    (hξi : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) :
    Integrable fun z => variation G D (roundDensity z) ε (u z) (derivPair (fderiv ℝ u z)) (ξ z)
      (derivPair (fderiv ℝ ξ z)) := by
  refine ((hui.add hξi).const_mul (4 * (L * (1 + L)) * (1 + N))).mono'
    (continuous_variation hε hGc hDc continuous_roundDensity roundDensity_pos hu.continuous huK
      (continuous_derivPair_fderiv hu) hξ.continuous
      (continuous_derivPair_fderiv hξ)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hL : 0 < L := h.pos.trans_le h.le
  rw [Real.norm_eq_abs]
  refine (h.abs_variation_le (roundDensity_pos z) hε hε1 (huK z) _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hN z]) (by positivity))
    (add_nonneg (growth_nonneg (roundDensity_pos z) (pairSq_nonneg _))
      (growth_nonneg (roundDensity_pos z) (pairSq_nonneg _)))

/-- The size at the pair measured with the forms is controlled by the size at the pair. -/
theorem IsBoundedForm.growth_pairForm_le (h : IsBoundedForm G D K c L) {σ : ℝ} (hσ : 0 < σ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {x : E} (hx : x ∈ K) (P : E × E) :
    σ * (1 + pairForm (G x) P P / σ) ^ (1 + ε) ≤ (1 + L) ^ 2 * growth σ ε (pairSq P) :=
  growth_le_of_le_mul hσ hε hε1 (h.pairForm_nonneg hx P) (k := 1 + L)
    (by linarith [h.pos.trans_le h.le]) (pairSq_nonneg P)
    ((h.upper_pair hx P).trans (mul_le_mul_of_nonneg_right (by linarith) (pairSq_nonneg P)))

/-- A difference of maps of integrable size has integrable size. -/
theorem integrable_growth_sub (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {u v : ℂ → E} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v)
    (hui : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))))
    (hvi : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ v z)))) :
    Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (fun w => u w - v w) z))) := by
  refine ((hui.add hvi).const_mul 16).mono'
    (continuous_growth_pairSq hε (hu.sub hv)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hσ := roundDensity_pos z
  rw [Real.norm_eq_abs, abs_of_nonneg (growth_nonneg hσ (pairSq_nonneg _)),
    fderiv_fun_sub (hu.differentiable one_ne_zero z) (hv.differentiable one_ne_zero z),
    derivPair_sub]
  set P := derivPair (fderiv ℝ u z)
  set Q := derivPair (fderiv ℝ v z)
  calc growth (roundDensity z) ε (pairSq (P - Q))
      ≤ 2 ^ 2 * growth (roundDensity z) ε (pairSq P + pairSq Q) :=
        growth_le_of_le_mul hσ hε hε1 (pairSq_nonneg _) one_le_two
          (add_nonneg (pairSq_nonneg _) (pairSq_nonneg _)) (pairSq_sub_le P Q)
    _ ≤ 2 ^ 2 * (4 * (growth (roundDensity z) ε (pairSq P) + growth (roundDensity z) ε (pairSq Q))) :=
        mul_le_mul_of_nonneg_left (growth_add_le hσ hε hε1 (pairSq_nonneg _) (pairSq_nonneg _))
          (by norm_num)
    _ = _ := by simp only [Pi.add_apply]; ring

/-- **The derivatives form a Cauchy sequence.** Maps with bounded perturbed energy that converge
uniformly and are almost critical along their differences have derivatives that are Cauchy in the
weighted `L^{2a}` sense. -/
theorem IsBoundedForm.exists_forall_integral_fderiv_sub_le (h : IsBoundedForm G D K c L)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hGc : ContinuousOn G K) (hDc : ContinuousOn D K) {u : ℕ → ℂ → E}
    (hu : ∀ k, ContDiff ℝ 1 (u k)) (huK : ∀ k z, u k z ∈ K)
    (hui : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))))
    {M : ℝ} (hM : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ M)
    {f : ℂ → E} (huf : TendstoUniformly u f atTop)
    (hcrit : ∀ δ > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≥ N,
      |∫ z, variation G D (roundDensity z) ε (u i z) (derivPair (fderiv ℝ (u i) z)) (u j z - u k z)
        (derivPair (fderiv ℝ (fun w => u j w - u k w) z))| ≤ δ) :
    ∀ δ > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∫ z, roundDensity z ^ (-ε) *
      ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε) ≤ δ := by
  obtain ⟨κ, hκ, A, hA, hmono⟩ := h.variation_sub_ge
  intro δ hδ
  have hL : 0 < L := h.pos.trans_le h.le
  have hM0 : 0 ≤ M := le_trans
    (integral_nonneg fun z => growth_nonneg (roundDensity_pos z) (pairSq_nonneg _)) (hM 0)
  set C := A * ((1 + L) ^ 2 * (2 * M)) + 1
  have hC : 0 < C := by positivity
  set η := min 1 (κ * δ / (6 * (2 + C))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨N₁, hN₁⟩ := hcrit η hη0
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (Metric.tendstoUniformly_iff.1 huf (η / 2) (by positivity))
  refine ⟨max N₁ N₂, fun j hj k hk => ?_⟩
  have hdist : ∀ z, ‖u j z - u k z‖ ≤ η := fun z => by
    have e1 := hN₂ j ((le_max_right _ _).trans hj) z
    have e2 := hN₂ k ((le_max_right _ _).trans hk) z
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (u j z) (u k z) (f z)]
  set w : ℂ → E := fun z => u j z - u k z
  set gj := fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u j) z)))
  set gk := fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z)))
  set Vj := fun z => variation G D (roundDensity z) ε (u j z) (derivPair (fderiv ℝ (u j) z)) (w z)
    (derivPair (fderiv ℝ w z))
  set Vk := fun z => variation G D (roundDensity z) ε (u k z) (derivPair (fderiv ℝ (u k) z)) (w z)
    (derivPair (fderiv ℝ w z))
  have hwi := integrable_growth_sub hε hε1 (hu j) (hu k) (hui j) (hui k)
  have hVj : Integrable Vj :=
    h.integrable_variation hε hε1 hGc hDc (hu j) (huK j) ((hu j).sub (hu k)) hdist (hui j) hwi
  have hVk : Integrable Vk :=
    h.integrable_variation hε hε1 hGc hDc (hu k) (huK k) ((hu j).sub (hu k)) hdist (hui k) hwi
  have hpt : ∀ z, κ / 6 * (roundDensity z ^ (-ε) *
      ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε)) ≤
      Vj z - Vk z + A * η * (1 + L) ^ 2 * (gj z + gk z) := by
    intro z
    have hσ := roundDensity_pos z
    set σ := roundDensity z
    set P := derivPair (fderiv ℝ (u j) z)
    set Q := derivPair (fderiv ℝ (u k) z)
    have hw : derivPair (fderiv ℝ w z) = P - Q := by
      rw [fderiv_fun_sub ((hu j).differentiable one_ne_zero z)
        ((hu k).differentiable one_ne_zero z), derivPair_sub]
    have hs0 : 0 ≤ pairSq (P - Q) := pairSq_nonneg _
    have h1 := hmono σ hσ ε ⟨hε, hε1⟩ (u j z) (huK j z) (u k z) (huK k z) P Q
    have h2 : σ ^ (-ε) * ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε) ≤
        6 * (pairSq (P - Q) * (1 + (pairSq (P - Q) / σ) ^ ε)) := by
      set s := pairSq (P - Q)
      have e0 : ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε) ≤ (2 * s) ^ (1 + ε) := by
        calc _ = (‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ 2) ^ (1 + ε) := by
              rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
          _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _)
              ((sq_norm_le_pairSq_derivPair _).trans_eq (by rw [derivPair_sub]))
              (by linarith)
      calc σ ^ (-ε) * ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε)
          ≤ σ ^ (-ε) * (2 * s) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left e0 (Real.rpow_nonneg hσ.le _)
        _ = 2 ^ (1 + ε) * (s * (s / σ) ^ ε) := by
            rw [Real.mul_rpow two_pos.le hs0, Real.rpow_add' hs0 (by linarith), Real.rpow_one,
              Real.div_rpow hs0 hσ.le, Real.rpow_neg hσ.le]
            ring
        _ ≤ 6 * (s * (1 + (s / σ) ^ ε)) := by
            have h4 : (2 : ℝ) ^ (1 + ε) ≤ 6 :=
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (1 : ℝ) + ε ≤ 2)).trans
                (by rw [Real.rpow_two]; norm_num)
            exact mul_le_mul h4 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hs0)
              (by positivity) (by norm_num)
    have h3 : A * ‖u j z - u k z‖ * (σ * ((1 + pairForm (G (u j z)) P P / σ) ^ (1 + ε) +
        (1 + pairForm (G (u k z)) Q Q / σ) ^ (1 + ε))) ≤
        A * η * ((1 + L) ^ 2 * (gj z + gk z)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hdist z) hA) ?_ ?_ (by positivity)
      · rw [mul_add, mul_add]
        exact add_le_add (h.growth_pairForm_le hσ hε hε1 (huK j z) P)
          (h.growth_pairForm_le hσ hε hε1 (huK k z) Q)
      · have := h.pairForm_nonneg (huK j z) P
        have := h.pairForm_nonneg (huK k z) Q
        positivity
    have h4 : κ / 6 * (σ ^ (-ε) * ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε)) ≤
        κ * (pairSq (P - Q) * (1 + (pairSq (P - Q) / σ) ^ ε)) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    simp only [Vj, Vk, hw]
    linarith
  have hnn : ∀ z, 0 ≤ κ / 6 * (roundDensity z ^ (-ε) *
      ‖fderiv ℝ (u j) z - fderiv ℝ (u k) z‖ ^ (2 + 2 * ε)) := fun z => by
    have := roundDensity_pos z; positivity
  have hle := integral_mono_of_nonneg (Eventually.of_forall hnn)
    ((hVj.sub hVk).add (((hui j).add (hui k)).const_mul (A * η * (1 + L) ^ 2)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add' (hVj.sub hVk) (((hui j).add (hui k)).const_mul _),
    integral_sub' hVj hVk, integral_const_mul, integral_add' (hui j) (hui k)] at hle
  have e1 := (abs_le.1 (hN₁ j ((le_max_left _ _).trans hj) j ((le_max_left _ _).trans hj) k
    ((le_max_left _ _).trans hk))).2
  have e2 := (abs_le.1 (hN₁ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) k
    ((le_max_left _ _).trans hk))).1
  have e3 : A * η * (1 + L) ^ 2 * ((∫ z, gj z) + ∫ z, gk z) ≤ A * η * (1 + L) ^ 2 * (2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith [hM j, hM k]) (by positivity)
  have e4 : η * (2 + C) ≤ κ / 6 * δ := by
    calc η * (2 + C) ≤ κ * δ / (6 * (2 + C)) * (2 + C) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < κ / 6)
  simp only [Vj, Vk, w, gj, gk, C] at *
  linarith

/-- **Strong convergence.** After passing to a subsequence the derivatives of such maps converge
almost everywhere and in the weighted `L^{2a}` sense, with an integrable majorant of their sizes. -/
theorem IsBoundedForm.exists_subseq_tendsto_fderiv [FiniteDimensional ℝ E]
    (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hGc : ContinuousOn G K)
    (hDc : ContinuousOn D K) {u : ℕ → ℂ → E} (hu : ∀ k, ContDiff ℝ 1 (u k))
    (huK : ∀ k z, u k z ∈ K) (hui : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))))
    {M : ℝ} (hM : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ M)
    {f : ℂ → E} (huf : TendstoUniformly u f atTop)
    (hcrit : ∀ δ > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≥ N,
      |∫ z, variation G D (roundDensity z) ε (u i z) (derivPair (fderiv ℝ (u i) z)) (u j z - u k z)
        (derivPair (fderiv ℝ (fun w => u j w - u k w) z))| ≤ δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℂ → ℂ →L[ℝ] E, AEStronglyMeasurable P volume ∧
      (∀ᵐ z, Tendsto (fun k => fderiv ℝ (u (φ k)) z) atTop (𝓝 (P z))) ∧
      (∃ g : ℂ → ℝ, Integrable g ∧ (∀ z, 0 ≤ g z) ∧
        (∀ k, ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u (φ k)) z))) ≤ g z) ∧
        ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (P z))) ≤ g z) ∧
      Tendsto (fun k => ∫ z, roundDensity z ^ (-ε) *
        ‖fderiv ℝ (u (φ k)) z - P z‖ ^ (2 + 2 * ε)) atTop (𝓝 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hσc : Continuous fun z => roundDensity z ^ (-ε) :=
    continuous_roundDensity.rpow_const fun z => Or.inl (roundDensity_pos z).ne'
  have hint : ∀ k, Integrable fun z =>
      roundDensity z ^ (-ε) * ‖fderiv ℝ (u k) z‖ ^ (2 + 2 * ε) := fun k =>
    ((hui k).const_mul 4).mono' (hσc.mul (((hu k).continuous_fderiv one_ne_zero).norm.rpow_const
      fun _ => Or.inr (by linarith))).aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (roundDensity_pos z).le _) (Real.rpow_nonneg (norm_nonneg _) _))]
        exact rpow_norm_le_growth (roundDensity_pos z) hε hε1 _)
  obtain ⟨φ, hφ, P, hPm, hP, ⟨g, hgi, hg0, hg, hgP⟩, hlim⟩ := exists_subseq_ae_tendsto_dominated
    (f := fun k z => fderiv ℝ (u k) z) (w := fun z => roundDensity z ^ (-ε)) (p := 2 + 2 * ε)
    (by linarith) (fun z => Real.rpow_pos_of_pos (roundDensity_pos z) _) hσc.aestronglyMeasurable
    (fun k => ((hu k).continuous_fderiv one_ne_zero).aestronglyMeasurable) hint
    (h.exists_forall_integral_fderiv_sub_le hε hε1 hGc hDc hu huK hui hM huf hcrit)
  refine ⟨φ, hφ, P, hPm, hP, ⟨fun z => 16 * (roundDensity z + g z),
    (integrable_roundDensity.add hgi).const_mul 16,
    fun z => by have := roundDensity_pos z; have := hg0 z; positivity, fun k => ?_, ?_⟩, hlim⟩
  · filter_upwards [hg k] with z hz
    exact (growth_derivPair_le (roundDensity_pos z) hε hε1 _).trans (by linarith)
  · filter_upwards [hgP] with z hz
    exact (growth_derivPair_le (roundDensity_pos z) hε hε1 _).trans (by linarith)

/-! ### What passes to the limit -/

/-- Values of continuous linear maps converge when the maps and the vectors do. -/
theorem tendsto_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℕ → E →L[ℝ] F}
    {T₀ : E →L[ℝ] F} {v : ℕ → E} {v₀ : E} (hT : Tendsto T atTop (𝓝 T₀))
    (hv : Tendsto v atTop (𝓝 v₀)) : Tendsto (fun k => T k (v k)) atTop (𝓝 (T₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hT.prodMk_nhds hv)

variable {u : ℕ → ℂ → E} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {g : ℂ → ℝ}

/-- The first variation along a test map passes to the limit. -/
theorem IsBoundedForm.tendsto_integral_variation (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hK : IsClosed K) (hGc : ContinuousOn G K) (hDc : ContinuousOn D K)
    (hu : ∀ k, ContDiff ℝ 1 (u k)) (huK : ∀ k z, u k z ∈ K)
    (huf : ∀ z, Tendsto (fun k => u k z) atTop (𝓝 (f z)))
    (hP : ∀ᵐ z, Tendsto (fun k => fderiv ℝ (u k) z) atTop (𝓝 (P z))) (hgi : Integrable g)
    (hg : ∀ k, ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ g z)
    {ξ : ℂ → E} (hξ : ContDiff ℝ 1 ξ) {N : ℝ} (hN : ∀ z, ‖ξ z‖ ≤ N)
    (hξi : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) :
    Tendsto (fun k => ∫ z, variation G D (roundDensity z) ε (u k z)
        (derivPair (fderiv ℝ (u k) z)) (ξ z) (derivPair (fderiv ℝ ξ z))) atTop
      (𝓝 (∫ z, variation G D (roundDensity z) ε (f z) (derivPair (P z)) (ξ z)
        (derivPair (fderiv ℝ ξ z)))) := by
  have hL : 0 < L := h.pos.trans_le h.le
  refine tendsto_integral_of_dominated_convergence
    (fun z => 4 * (L * (1 + L)) * (1 + N) *
      (g z + growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))))
    (fun k => (continuous_variation hε hGc hDc continuous_roundDensity roundDensity_pos
      (hu k).continuous (huK k) (continuous_derivPair_fderiv (hu k)) hξ.continuous
      (continuous_derivPair_fderiv hξ)).aestronglyMeasurable)
    ((hgi.add hξi).const_mul _) (fun k => ?_) ?_
  · filter_upwards [hg k] with z hz
    rw [Real.norm_eq_abs]
    refine (h.abs_variation_le (roundDensity_pos z) hε hε1 (huK k z) _ _ _).trans ?_
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN z)
    have hg1 := growth_nonneg (ε := ε) (roundDensity_pos z)
      (pairSq_nonneg (derivPair (fderiv ℝ ξ z)))
    have hg2 := growth_nonneg (ε := ε) (roundDensity_pos z)
      (pairSq_nonneg (derivPair (fderiv ℝ (u k) z)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hN z]) (by positivity))
      (by linarith) (by positivity) (by positivity)
  · filter_upwards [hP] with z hz
    have hx : Tendsto (fun k => u k z) atTop (𝓝[K] (f z)) :=
      tendsto_nhdsWithin_iff.2 ⟨huf z, Eventually.of_forall fun k => huK k z⟩
    have hfK : f z ∈ K := hK.mem_of_tendsto (huf z) (Eventually.of_forall fun k => huK k z)
    have hGz := (hGc (f z) hfK).tendsto.comp hx
    have hDz := (hDc (f z) hfK).tendsto.comp hx
    have h1 : ∀ e, Tendsto (fun k => fderiv ℝ (u k) z e) atTop (𝓝 (P z e)) := fun e =>
      ((ContinuousLinearMap.apply ℝ E e).continuous.tendsto _).comp hz
    have hd := tendsto_clm_apply hDz (tendsto_const_nhds (x := ξ z))
    simp only [variation, weight, pairForm, derivPair]
    have hS := (tendsto_clm_apply (tendsto_clm_apply hGz (h1 1)) (h1 1)).add (tendsto_clm_apply (tendsto_clm_apply hGz (h1 I)) (h1 I))
    exact (((hS.div_const _).const_add 1).rpow_const (Or.inr hε)).mul
      (((tendsto_clm_apply (tendsto_clm_apply hGz (h1 1)) tendsto_const_nhds).add
        (tendsto_clm_apply (tendsto_clm_apply hGz (h1 I)) tendsto_const_nhds)).add
      (((tendsto_clm_apply (tendsto_clm_apply hd (h1 1)) (h1 1)).add (tendsto_clm_apply (tendsto_clm_apply hd (h1 I)) (h1 I))).div_const 2))

/-- The perturbed energy passes to the limit. -/
theorem IsBoundedForm.tendsto_integral_perturbedDensity (h : IsBoundedForm G D K c L)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : IsClosed K) (hGc : ContinuousOn G K)
    (hu : ∀ k, ContDiff ℝ 1 (u k)) (huK : ∀ k z, u k z ∈ K)
    (huf : ∀ z, Tendsto (fun k => u k z) atTop (𝓝 (f z)))
    (hP : ∀ᵐ z, Tendsto (fun k => fderiv ℝ (u k) z) atTop (𝓝 (P z))) (hgi : Integrable g)
    (hg : ∀ k, ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ g z) :
    Tendsto (fun k => perturbedEnergy G (1 + ε) (u k)) atTop
      (𝓝 (∫ z, perturbedDensity (roundDensity z) ε
        (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))))) := by
  simp only [perturbedEnergy_eq_integral]
  have hc : Continuous fun x : ℝ => perturb (1 + ε) x := by
    unfold perturb
    exact (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
  refine tendsto_integral_of_dominated_convergence (fun z => (1 + L) ^ 2 * g z) (fun k => ?_)
    (hgi.const_mul _) (fun k => ?_) ?_
  · have hG : Continuous fun z => G (u k z) := hGc.comp_continuous (hu k).continuous (huK k)
    have hd := continuous_derivPair_fderiv (hu k)
    exact (continuous_roundDensity.mul (hc.comp
      (((((hG.clm_apply hd.fst).clm_apply hd.fst).add ((hG.clm_apply hd.snd).clm_apply
        hd.snd)).div_const 2).div continuous_roundDensity
          fun z => (roundDensity_pos z).ne'))).aestronglyMeasurable
  · filter_upwards [hg k] with z hz
    exact (h.abs_perturbedDensity_le (roundDensity_pos z) hε hε1 (huK k z) _).trans
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  · filter_upwards [hP] with z hz
    have hx : Tendsto (fun k => u k z) atTop (𝓝[K] (f z)) :=
      tendsto_nhdsWithin_iff.2 ⟨huf z, Eventually.of_forall fun k => huK k z⟩
    have hGz := (hGc (f z) (hK.mem_of_tendsto (huf z)
      (Eventually.of_forall fun k => huK k z))).tendsto.comp hx
    have h1 : ∀ e, Tendsto (fun k => fderiv ℝ (u k) z e) atTop (𝓝 (P z e)) := fun e =>
      ((ContinuousLinearMap.apply ℝ E e).continuous.tendsto _).comp hz
    simp only [perturbedDensity, pairForm, derivPair]
    exact ((hc.tendsto _).comp ((((tendsto_clm_apply (tendsto_clm_apply hGz (h1 1)) (h1 1)).add
      (tendsto_clm_apply (tendsto_clm_apply hGz (h1 I)) (h1 I))).div_const 2).div_const _)).const_mul _

/-- A map of the plane with a weighted power bound is locally integrable, with the bound below. -/
theorem norm_le_mul_growth_add {σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (T : ℂ →L[ℝ] E) :
    ‖T‖ ≤ 1 + 2 * growth σ ε (pairSq (derivPair T)) := by
  set s := pairSq (derivPair T)
  have hs : 0 ≤ s := pairSq_nonneg _
  have h0 : 0 ≤ s / σ := div_nonneg hs hσ.le
  have h1 : s ≤ growth σ ε s := by
    calc s ≤ σ * (1 + s / σ) := by rw [mul_add, mul_one, mul_div_cancel₀ _ hσ.ne']; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by linarith)
          (by linarith)) hσ.le
  nlinarith [sq_norm_le_pairSq_derivPair T, norm_nonneg T, sq_nonneg (‖T‖ - 1)]

/-- **Integration by parts passes to the limit**: the limit derivative is the weak derivative of
the limit map. -/
theorem integral_smul_apply_eq_neg [FiniteDimensional ℝ E] (hε : 0 ≤ ε)
    (hu : ∀ k, ContDiff ℝ 1 (u k)) {B : ℝ} (hB : ∀ k z, ‖u k z‖ ≤ B)
    (huf : ∀ z, Tendsto (fun k => u k z) atTop (𝓝 (f z)))
    (hP : ∀ᵐ z, Tendsto (fun k => fderiv ℝ (u k) z) atTop (𝓝 (P z))) (hgi : Integrable g)
    (hg : ∀ k, ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ g z)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (v : ℂ) :
    ∫ z, χ z • P z v = -∫ z, fderiv ℝ χ z v • f z := by
  have hχ' : Continuous fun z => fderiv ℝ χ z v :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi1 : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hi2 : Integrable fun z => fderiv ℝ χ z v :=
    hχ'.integrable_of_hasCompactSupport (hχc.fderiv_apply ℝ v)
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have h1 : Tendsto (fun k => ∫ z, χ z • fderiv ℝ (u k) z v) atTop (𝓝 (∫ z, χ z • P z v)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖v‖ * (|χ z| + 2 * C * g z))
      (fun k => (hχ.continuous.smul (((hu k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).aestronglyMeasurable)
      ((hi1.abs.add (hgi.const_mul _)).const_mul _) (fun k => ?_) ?_
    · filter_upwards [hg k] with z hz
      have hT := norm_le_mul_growth_add (E := E) (roundDensity_pos z) hε (fderiv ℝ (u k) z)
      have hcz := hC z
      have h0 := growth_nonneg (ε := ε) (roundDensity_pos z)
        (pairSq_nonneg (derivPair (fderiv ℝ (u k) z)))
      rw [norm_smul]
      calc ‖χ z‖ * ‖fderiv ℝ (u k) z v‖ ≤ ‖χ z‖ * ((1 + 2 * g z) * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
              (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖v‖ * (‖χ z‖ + ‖χ z‖ * (2 * g z)) := by ring
        _ ≤ _ := by
            rw [Real.norm_eq_abs] at hcz ⊢
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (norm_nonneg _)
            calc |χ z| * (2 * g z) ≤ C * (2 * g z) :=
                  mul_le_mul_of_nonneg_right hcz (by linarith)
              _ = _ := by ring
    · filter_upwards [hP] with z hz
      exact (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hz).const_smul (χ z)
  have h2 : Tendsto (fun k => ∫ z, fderiv ℝ χ z v • u k z) atTop
      (𝓝 (∫ z, fderiv ℝ χ z v • f z)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ χ z v‖ * B)
      (fun k => (hχ'.smul (hu k).continuous).aestronglyMeasurable) (hi2.norm.mul_const B)
      (fun k => Eventually.of_forall fun z => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB k z) (norm_nonneg _))
      (Eventually.of_forall fun z => (huf z).const_smul _)
  have heq : ∀ k, ∫ z, χ z • fderiv ℝ (u k) z v = -∫ z, fderiv ℝ χ z v • u k z := fun k =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((hχ'.smul (hu k).continuous).integrable_of_hasCompactSupport
        ((hχc.fderiv_apply ℝ v).smul_right))
      ((hχ.continuous.smul (((hu k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hχc.smul_right)
      ((hχ.continuous.smul (hu k).continuous).integrable_of_hasCompactSupport hχc.smul_right)
      (fun x _ => hχ.differentiable one_ne_zero x) (fun x _ => (hu k).differentiable one_ne_zero x)
  simp only [heq] at h1
  exact tendsto_nhds_unique h1 h2.neg

end Riemannian.Width
