/-
Descent: sweep-outs without almost critical high slices can be pushed below the width.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm
import Canon.Lemmas.Riemannian.Surgery.Width.SphereLimit
import Canon.Lemmas.Riemannian.Surgery.Width.Value
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a sweep-out down

Let all slices of a sweep-out have perturbed energy at most `γ + L h`, and let each slice within
`η h` of `γ` admit a test variation of bounded size along which the first variation is at least
`c` in absolute value.  For small `h` a smooth combination of these variations, constant in the
plane and cut off at the ends, pushes all slices below `γ`: the expansion to second order only
needs a bound of the energies, and retracting onto the manifold does not increase the energy.

## Main results

* `Riemannian.Width.perturbedEnergy_comp_le`: contractions decrease the perturbed energy.
* `Riemannian.Width.IsBoundedForm.perturbedEnergy_add_smul_le`: the expansion of the energy.
* `Riemannian.Width.exists_descent`: the pushing lemma.
* `Riemannian.Width.exists_almost_critical_slices`: nearly optimal members of a class have almost
  critical slices near the width.
-/

open MeasureTheory Filter Set Complex Metric
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} {c L ε : ℝ}

/-- The variation of a multiple. -/
theorem variation_smul (σ ε : ℝ) (x : E) (P : E × E) (t : ℝ) (ξ : E) (R : E × E) :
    variation G D σ ε x P (t • ξ) (t • R) = t * variation G D σ ε x P ξ R := by
  simp only [variation, pairForm, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The variation of a sum. -/
theorem variation_add (σ ε : ℝ) (x : E) (P : E × E) (ξ η : E) (R S : E × E) :
    variation G D σ ε x P (ξ + η) (R + S) =
      variation G D σ ε x P ξ R + variation G D σ ε x P η S := by
  simp only [variation, pairForm, Prod.fst_add, Prod.snd_add, map_add, add_apply]
  ring

/-- The variation of a linear combination. -/
theorem variation_sum {ι : Type*} (s : Finset ι) (σ ε : ℝ) (x : E) (P : E × E) (t : ι → ℝ)
    (ξ : ι → E) (R : ι → E × E) :
    variation G D σ ε x P (∑ i ∈ s, t i • ξ i) (∑ i ∈ s, t i • R i) =
      ∑ i ∈ s, t i * variation G D σ ε x P (ξ i) (R i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have := variation_smul (G := G) (D := D) σ ε x P 0 0 0
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, variation_add,
      variation_smul, ih]

/-- A retraction that contracts the forms decreases the perturbed energy. -/
theorem perturbedEnergy_comp_le (hp : ∀ x v, 0 ≤ G x v v) {π : E → E} {w : ℂ → E}
    (hw : Differentiable ℝ w) (hπ : ∀ z, DifferentiableAt ℝ π (w z))
    (hcontr : ∀ z v, G (π (w z)) (fderiv ℝ π (w z) v) (fderiv ℝ π (w z) v) ≤ G (w z) v v)
    {a : ℝ} (ha : 1 ≤ a)
    (hi : Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G w z)) :
    perturbedEnergy G a (π ∘ w) ≤ perturbedEnergy G a w := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (roundDensity_pos z).le
    ((roundEnergyDensity_nonneg hp _ z).trans (le_perturb ha (roundEnergyDensity_nonneg hp _ z))))
    hi (Eventually.of_forall fun z => mul_le_mul_of_nonneg_left ?_ (roundDensity_pos z).le)
  have he : roundEnergyDensity G (π ∘ w) z ≤ roundEnergyDensity G w z := by
    refine div_le_div_of_nonneg_right ?_ (roundDensity_pos z).le
    simp only [meanDensity, fderiv_comp z (hπ z) (hw z), ContinuousLinearMap.comp_apply,
      Function.comp_apply]
    linarith [hcontr z (fderiv ℝ w z 1), hcontr z (fderiv ℝ w z I)]
  have h0 := roundEnergyDensity_nonneg hp (π ∘ w) z
  have h1 := add_mul_le_perturb ha h0 (e' := roundEnergyDensity G w z) (h0.trans he)
  have h2 : 0 ≤ (1 + 2 * roundEnergyDensity G (π ∘ w) z) ^ (a - 1) *
      (roundEnergyDensity G w z - roundEnergyDensity G (π ∘ w) z) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sub_nonneg.2 he)
  linarith

/-- The perturbed density along a map with integrable size is integrable. -/
theorem IsBoundedForm.integrable_perturbedDensity (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hGc : ContinuousOn G K) {w : ℂ → E} (hw : ContDiff ℝ 1 w) (hwK : ∀ z, w z ∈ K)
    (hwi : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z)))) :
    Integrable fun z => perturbedDensity (roundDensity z) ε
      (pairForm (G (w z)) (derivPair (fderiv ℝ w z)) (derivPair (fderiv ℝ w z))) := by
  refine (hwi.const_mul ((1 + L) ^ 2)).mono' ?_ (Eventually.of_forall fun z =>
    h.abs_perturbedDensity_le (roundDensity_pos z) hε hε1 (hwK z) _)
  have hG : Continuous fun z => G (w z) := hGc.comp_continuous hw.continuous hwK
  have hd := continuous_derivPair_fderiv hw
  have hc : Continuous fun x : ℝ => perturb (1 + ε) x := by
    unfold perturb
    exact (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
  exact (continuous_roundDensity.mul (hc.comp
    (((((hG.clm_apply hd.fst).clm_apply hd.fst).add ((hG.clm_apply hd.snd).clm_apply
      hd.snd)).div_const 2).div continuous_roundDensity
        fun z => (roundDensity_pos z).ne'))).aestronglyMeasurable

/-- **The expansion of the energy to second order**, with constants that only depend on the forms
and on the bound of the variation. -/
theorem IsBoundedForm.perturbedEnergy_add_smul_le (h : IsBoundedForm G D K c L)
    (hGc : ContinuousOn G K) (hDc : ContinuousOn D K) (N : ℝ) :
    ∃ A ≥ 0, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 → ∀ u ξ : ℂ → E, ContDiff ℝ 1 u →
      ContDiff ℝ 1 ξ → (∀ z, u z ∈ K) → (∀ z, ‖ξ z‖ ≤ N) → (∀ z, u z + τ • ξ z ∈ K) →
      (Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z)))) →
      (Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) →
      perturbedEnergy G (1 + ε) (fun z => u z + τ • ξ z) ≤ perturbedEnergy G (1 + ε) u +
        τ * (∫ z, variation G D (roundDensity z) ε (u z) (derivPair (fderiv ℝ u z)) (ξ z)
          (derivPair (fderiv ℝ ξ z))) +
        A * τ ^ 2 * ((∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z)))) +
          ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) := by
  obtain ⟨A, hA, hexp⟩ := h.perturbedDensity_add_le N
  refine ⟨4 * A, by positivity, ?_⟩
  intro ε hε τ hτ u ξ hu hξ huK hN hK hui hξi
  have hd : ∀ z, derivPair (fderiv ℝ (fun w => u w + τ • ξ w) z) =
      derivPair (fderiv ℝ u z) + τ • derivPair (fderiv ℝ ξ z) := fun z => by
    have h1 : HasFDerivAt (fun w => u w + τ • ξ w) (fderiv ℝ u z + τ • fderiv ℝ ξ z) z :=
      (hu.differentiable one_ne_zero z).hasFDerivAt.add
        ((hξ.differentiable one_ne_zero z).hasFDerivAt.const_smul τ)
    rw [h1.fderiv]
    rfl
  have hv := h.integrable_variation hε.1 hε.2 hGc hDc hu huK hξ hN hui hξi
  have hwi : Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (fun w => u w + τ • ξ w) z))) := by
    refine ((hui.add hξi).const_mul 16).mono'
      (continuous_growth_pairSq hε.1 (hu.add (hξ.const_smul τ))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have hσ := roundDensity_pos z
    rw [Real.norm_eq_abs, abs_of_nonneg (growth_nonneg hσ (pairSq_nonneg _)), hd z]
    set P := derivPair (fderiv ℝ u z)
    set R := derivPair (fderiv ℝ ξ z)
    have h2 : pairSq (P + τ • R) ≤ 2 * (pairSq P + pairSq R) := by
      have h3 : pairSq (-(τ • R)) ≤ pairSq R := by
        simp only [pairSq, Prod.fst_neg, Prod.snd_neg, norm_neg, Prod.smul_fst, Prod.smul_snd,
          norm_smul, Real.norm_eq_abs, mul_pow]
        exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg τ]))
          (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg τ]))
      have h4 := pairSq_sub_le P (-(τ • R))
      rw [sub_neg_eq_add] at h4
      linarith
    refine (growth_le_of_le_mul hσ hε.1 hε.2 (pairSq_nonneg _) one_le_two
      (add_nonneg (pairSq_nonneg _) (pairSq_nonneg _)) h2).trans ?_
    have := growth_add_le hσ hε.1 hε.2 (pairSq_nonneg P) (pairSq_nonneg R)
    simp only [Pi.add_apply]
    linarith
  rw [perturbedEnergy_eq_integral, perturbedEnergy_eq_integral]
  have hp0 := h.integrable_perturbedDensity hε.1 hε.2 hGc hu huK hui
  have hp1 := h.integrable_perturbedDensity hε.1 hε.2 hGc (hu.add (hξ.const_smul τ)) hK hwi
  refine (integral_mono hp1 ((hp0.add (hv.const_mul τ)).add
    ((hui.add hξi).const_mul (4 * A * τ ^ 2))) fun z => ?_).trans_eq ?_
  · have hσ := roundDensity_pos z
    have h1 := hexp (roundDensity z) hσ ε hε τ hτ (u z) (huK z) (ξ z) (hN z) (hK z)
      (derivPair (fderiv ℝ u z)) (derivPair (fderiv ℝ ξ z))
    have h2 := growth_add_le hσ hε.1 hε.2 (pairSq_nonneg (derivPair (fderiv ℝ u z)))
      (pairSq_nonneg (derivPair (fderiv ℝ ξ z)))
    show perturbedDensity _ ε (pairForm _ (derivPair (fderiv ℝ (fun w => u w + τ • ξ w) z))
      (derivPair (fderiv ℝ (fun w => u w + τ • ξ w) z))) ≤ _
    rw [hd z]
    refine h1.trans ?_
    simp only [Pi.add_apply]
    refine add_le_add le_rfl ?_
    calc A * τ ^ 2 * (roundDensity z * (1 + (pairSq (derivPair (fderiv ℝ u z)) +
          pairSq (derivPair (fderiv ℝ ξ z))) / roundDensity z) ^ (1 + ε))
        ≤ A * τ ^ 2 * (4 * (growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ u z))) +
          growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z))))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · rw [integral_add' (hp0.add (hv.const_mul τ)) ((hui.add hξi).const_mul _),
      integral_add' hp0 (hv.const_mul τ), integral_const_mul, integral_const_mul,
      integral_add' hui hξi]

/-- The size at a combination with non-negative weights of sum at most one. -/
theorem growth_pairSq_sum_le {ι : Type*} (s : Finset ι) {σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) {t : ι → ℝ} (ht : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∑ i ∈ s, t i ≤ 1)
    (T : ι → ℂ →L[ℝ] E) :
    growth σ ε (pairSq (derivPair (∑ i ∈ s, t i • T i))) ≤
      16 * σ + 64 * ∑ i ∈ s, t i * growth σ ε (pairSq (derivPair (T i))) := by
  set p := 2 + 2 * ε
  have hp : 1 ≤ p := by simp only [p]; linarith
  have hJ : ‖∑ i ∈ s, t i • T i‖ ^ p ≤ ∑ i ∈ s, t i * ‖T i‖ ^ p := by
    classical
    have hle : ‖∑ i ∈ s, t i • T i‖ ≤ ∑ i ∈ s, t i * ‖T i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i hi => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht i hi)])
    refine (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)).trans ?_
    -- fill the weights up to one at the value zero
    let w : Option ι → ℝ := fun o => o.elim (1 - ∑ i ∈ s, t i) t
    let x : Option ι → ℝ := fun o => o.elim 0 fun i => ‖T i‖
    have := (convexOn_rpow hp).map_sum_le (t := s.insertNone) (w := w) (p := x)
      (fun o ho => by
        cases o with
        | none => exact sub_nonneg.2 ht1
        | some i => exact ht i (by simpa using ho))
      (by rw [Finset.sum_insertNone]; simp [w])
      (fun o _ => by cases o <;> simp [x])
    simpa [Finset.sum_insertNone, w, x, Real.zero_rpow (by linarith : p ≠ 0), smul_eq_mul]
      using this
  calc growth σ ε (pairSq (derivPair (∑ i ∈ s, t i • T i)))
      ≤ 16 * (σ + σ ^ (-ε) * ∑ i ∈ s, t i * ‖T i‖ ^ p) :=
        (growth_derivPair_le hσ hε hε1 _).trans (by gcongr)
    _ ≤ 16 * (σ + ∑ i ∈ s, t i * (4 * growth σ ε (pairSq (derivPair (T i))))) := by
        gcongr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_assoc, mul_comm _ (t i), mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_norm_le_growth hσ hε hε1 (T i)) (ht i hi)
    _ = _ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring

/-- The derivative in the plane of a smooth family is continuous in both variables. -/
theorem continuous_fderiv_slice {u : ℝ → ℂ → E} (hu : ContDiff ℝ ∞ (Function.uncurry u)) (v : ℂ) :
    Continuous fun q : ℝ × ℂ => fderiv ℝ (u q.1) q.2 v := by
  have hd : ∀ q : ℝ × ℂ, fderiv ℝ (u q.1) q.2 v = fderiv ℝ (Function.uncurry u) q (0, v) :=
    fun q => by
      have h := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
      have hc := (hu.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp q.2 h
      exact congrArg (fun T : ℂ →L[ℝ] E => T v) hc.fderiv
  simp only [hd]
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The slices of a sweep-out have uniformly bounded size against the round area. -/
theorem IsSweepOut.exists_growth_le (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε)
    (hs : ∀ x v w, G x v w = G x w v) (hG : Continuous G) {K' : Set E} {u : ℝ → ℂ → E}
    (hu : IsSweepOut K' u) (hK' : K' ⊆ K) :
    ∃ B, 0 ≤ B ∧
      ∀ s z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u s) z))) ≤
        B * roundDensity z := by
  obtain ⟨B, hB⟩ := hu.exists_bound hs hG
  have hc := h.pos
  refine ⟨(1 + 2 * |B| / c) ^ (1 + ε), by positivity, fun s z => ?_⟩
  have hσ := roundDensity_pos z
  set P := derivPair (fderiv ℝ (u s) z)
  have hS : pairForm (G (u s z)) P P = 2 * roundDensity z * roundEnergyDensity G (u s) z := by
    rw [roundEnergyDensity, mul_assoc, mul_div_cancel₀ _ hσ.ne']
    simp only [P, pairForm, derivPair, meanDensity]
    ring
  have h1 := h.lower_pair (hK' (hu.2.2.1 s z)) P
  rw [hS] at h1
  have h2 : roundEnergyDensity G (u s) z ≤ |B| := (hB s z).trans (le_abs_self B)
  rw [growth, mul_comm _ (roundDensity z)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by have := pairSq_nonneg P; positivity) ?_ (by linarith)) hσ.le
  rw [add_le_add_iff_left, div_le_div_iff₀ hσ hc]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * roundDensity z by positivity)]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The first variation of the slices of a sweep-out along a fixed map depends continuously on the
time. -/
theorem IsSweepOut.continuous_perturbedVariation (h : IsBoundedForm G (fderiv ℝ G) K c L) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hs : ∀ x v w, G x v w = G x w v) (hG : ContDiff ℝ ∞ G) {K' : Set E}
    {u : ℝ → ℂ → E} (hu : IsSweepOut K' u) (hK' : K' ⊆ K) {ξ : ℂ → E} (hξ : IsSphereMap ξ)
    {N : ℝ} (hN : ∀ z, ‖ξ z‖ ≤ N) :
    Continuous fun s => perturbedVariation G (1 + ε) (u s) ξ := by
  simp only [perturbedVariation_eq_integral (fun z => hs _)]
  obtain ⟨B, hB0, hB⟩ := hu.exists_growth_le h hε hs hG.continuous hK'
  have hG' : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hu1 : ∀ s, ContDiff ℝ 1 (u s) := fun s => (hu.isSphereMap s).1.of_le (by simp)
  have hξ1 : ContDiff ℝ 1 ξ := hξ.1.of_le (by simp)
  refine continuous_of_dominated (fun s => (continuous_variation hε hG.continuous.continuousOn
      hG'.continuousOn continuous_roundDensity roundDensity_pos (hu1 s).continuous
      (fun z => hK' (hu.2.2.1 s z)) (continuous_derivPair_fderiv (hu1 s)) hξ1.continuous
      (continuous_derivPair_fderiv hξ1)).aestronglyMeasurable)
    (bound := fun z => 4 * (L * (1 + L)) * (1 + N) * (B * roundDensity z +
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))))
    (fun s => Eventually.of_forall fun z => ?_)
    (((integrable_roundDensity.const_mul B).add (hξ.integrable_growth hε)).const_mul _)
    (Eventually.of_forall fun z => ?_)
  · have hσ := roundDensity_pos z
    have hL : 0 < L := h.pos.trans_le h.le
    rw [Real.norm_eq_abs]
    refine (h.abs_variation_le hσ hε hε1 (hK' (hu.2.2.1 s z)) _ _ _).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hN z]) (by positivity))
      (add_le_add (hB s z) le_rfl)
      (add_nonneg (growth_nonneg hσ (pairSq_nonneg _)) (growth_nonneg hσ (pairSq_nonneg _))) ?_
    have : 0 ≤ N := (norm_nonneg _).trans (hN z)
    positivity
  · have hd : ∀ v : ℂ, Continuous fun s => fderiv ℝ (u s) z v := fun v =>
      (continuous_fderiv_slice hu.1 v).comp (continuous_id.prodMk continuous_const)
    exact continuous_variation hε hG.continuous.continuousOn hG'.continuousOn continuous_const
      (fun _ => roundDensity_pos z) (hu.1.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s => hK' (hu.2.2.1 s z)) ((hd 1).prodMk (hd I)) continuous_const continuous_const

omit [FiniteDimensional ℝ E] in
/-- The perturbed energy of the slices of a sweep-out depends continuously on the time. -/
theorem IsSweepOut.continuous_perturbedEnergy (h : IsBoundedForm G D K c L) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hs : ∀ x v w, G x v w = G x w v) (hG : Continuous G) {K' : Set E}
    {u : ℝ → ℂ → E} (hu : IsSweepOut K' u) (hK' : K' ⊆ K) :
    Continuous fun s => perturbedEnergy G (1 + ε) (u s) := by
  simp only [perturbedEnergy_eq_integral]
  obtain ⟨B, hB0, hB⟩ := hu.exists_growth_le h hε hs hG hK'
  have hc : Continuous fun x : ℝ => perturb (1 + ε) x := by
    unfold perturb
    exact (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
  have hd : ∀ v : ℂ, Continuous fun q : ℝ × ℂ => fderiv ℝ (u q.1) q.2 v :=
    continuous_fderiv_slice hu.1
  have hcont : Continuous fun q : ℝ × ℂ => perturbedDensity (roundDensity q.2) ε
      (pairForm (G (u q.1 q.2)) (derivPair (fderiv ℝ (u q.1) q.2))
        (derivPair (fderiv ℝ (u q.1) q.2))) := by
    have hG0 : Continuous fun q : ℝ × ℂ => G (u q.1 q.2) := hG.comp hu.1.continuous
    exact (continuous_roundDensity.comp continuous_snd).mul (hc.comp
      (((((hG0.clm_apply (hd 1)).clm_apply (hd 1)).add ((hG0.clm_apply (hd I)).clm_apply
        (hd I))).div_const 2).div (continuous_roundDensity.comp continuous_snd)
          fun q => (roundDensity_pos q.2).ne'))
  refine continuous_of_dominated
    (fun s => (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (bound := fun z => (1 + L) ^ 2 * (B * roundDensity z))
    (fun s => Eventually.of_forall fun z => ?_)
    ((integrable_roundDensity.const_mul B).const_mul _)
    (Eventually.of_forall fun z => hcont.comp (continuous_id.prodMk continuous_const))
  exact (h.abs_perturbedDensity_le (roundDensity_pos z) hε hε1 (hK' (hu.2.2.1 s z)) _).trans
    (mul_le_mul_of_nonneg_left (hB s z) (sq_nonneg _))

omit [FiniteDimensional ℝ E] in
/-- The first variation at a constant map vanishes. -/
theorem perturbedVariation_const (a : ℝ) (p : E) (ξ : ℂ → E) :
    perturbedVariation G a (fun _ => p) ξ = 0 := by
  simp [perturbedVariation, meanVariation]

/-- **Pushing down.**  If all slices of a sweep-out have perturbed energy at most `γ + Λ h` and
each slice of energy at least `γ - η h` has first variation at least `κ` along some test map of
size `N`, then, for small `h`, a nearby sweep-out has all slices strictly below `γ`. -/
theorem exists_descent {U : Set E} {π : E → E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hπ : ContDiffOn ℝ ∞ π U) (hπK : MapsTo π U K) (hπid : ∀ x ∈ K, π x = x)
    (hG : ContDiff ℝ ∞ G) (hs : ∀ x v w, G x v w = G x w v) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v)
    (hcontr : ∀ x ∈ U, ∀ v, G (π x) (fderiv ℝ π x v) (fderiv ℝ π x v) ≤ G x v v)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (γ Λ : ℝ) {η : ℝ} (hη : 0 < η) {κ : ℝ} (hκ : 0 < κ) (N : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ u, IsSweepOut K u →
      (∀ s, perturbedEnergy G (1 + ε) (u s) ≤ γ + Λ * h) →
      (∀ s, γ - η * h ≤ perturbedEnergy G (1 + ε) (u s) → ∃ ξ, IsSphereMap ξ ∧
        (∀ z, ‖ξ z‖ ≤ N) ∧
        (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ N ∧
        κ ≤ |perturbedVariation G (1 + ε) (u s) ξ|) →
      ∃ u', IsSweepOut K u' ∧ (∀ s z, dist (u s z) (u' s z) ≤ δ) ∧
        ∀ s, perturbedEnergy G (1 + ε) (u' s) ≤ γ - η * h / 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp : ∀ x v, 0 ≤ G x v v := fun x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos x v hv).le
  -- a compact neighbourhood, and the size of the allowed step
  obtain ⟨r₁, hr₁, hr₁U⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening r₁ K
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := self_subset_cthickening K
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous (hπ.continuousOn.mono hr₁U)) δ hδ
  obtain ⟨c, L, hb⟩ := exists_isBoundedForm isOpen_univ hK' (subset_univ K')
    (hG.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (fun x _ => hs x) fun x _ => hpos x
  have hGc : ContinuousOn G K' := hG.continuous.continuousOn
  have hDc : ContinuousOn (fderiv ℝ G) K' := (hG.continuous_fderiv (by simp)).continuousOn
  set N₀ := max N 0
  obtain ⟨A, hA, hexp⟩ := hb.perturbedEnergy_add_smul_le hGc hDc N₀
  set σ₀ := ∫ z, roundDensity z
  set Tu := (1 + 1 / c) ^ 2 * (2 * (1 + ε) * (|γ| + |Λ|) + σ₀)
  set Tξ := 16 * σ₀ + 64 * N₀
  set J := 2 * (|Λ| + η) / κ
  have hJ : 0 < J := by positivity
  have hσ₀ : 0 ≤ σ₀ := integral_nonneg fun z => (roundDensity_pos z).le
  have hT0 : 0 ≤ Tu + Tξ := by positivity
  set h₀ := min (min 1 (1 / J)) (min (min r₁ r₂ / (2 * J * (N₀ + 1)))
    (η / (2 * (A * J ^ 2 * (Tu + Tξ) + 1))))
  refine ⟨h₀, by positivity, ?_⟩
  intro h hh u hu hup hhigh
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  set τ := J * h
  have hτ0 : 0 < τ := mul_pos hJ hh0
  have hτ1 : |τ| ≤ 1 := by
    rw [abs_of_pos hτ0]
    calc τ ≤ J * (1 / J) :=
          mul_le_mul_of_nonneg_left (hh.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
            hJ.le
      _ = 1 := by field_simp
  have hτr : τ * N₀ < min r₁ r₂ := by
    have h1 : h ≤ min r₁ r₂ / (2 * J * (N₀ + 1)) :=
      hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 0 ≤ N₀ := le_max_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [lt_min hr₁ hr₂]
  have hsmall : A * τ ^ 2 * (Tu + Tξ) ≤ η * h / 2 := by
    have h1 : h ≤ η / (2 * (A * J ^ 2 * (Tu + Tξ) + 1)) :=
      hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : A * τ ^ 2 * (Tu + Tξ) = A * J ^ 2 * (Tu + Tξ) * h * h := by ring
    rw [h2, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hh0.le
  have hu' : IsSweepOut K u := hu
  obtain ⟨huS, ⟨v, hvS, huv⟩, huK, hleft, hright⟩ := hu
  have huK' : ∀ s z, u s z ∈ K' := fun s z => hKK' (huK s z)
  have hus : ∀ s, IsSphereMap (u s) := hu'.isSphereMap
  -- the high slices
  set High := Icc (0 : ℝ) 1 ∩ {s | γ - η * h ≤ perturbedEnergy G (1 + ε) (u s)}
  have hHc : IsClosed High := isClosed_Icc.inter (isClosed_le continuous_const
    (hu'.continuous_perturbedEnergy hb hε hε1 hs hG.continuous hKK'))
  have hconst : ∀ s, (s ≤ 0 ∨ 1 ≤ s) → perturbedEnergy G (1 + ε) (u s) < γ - η * h := by
    intro s hse
    by_contra hcon
    obtain ⟨ξ, -, -, -, h4⟩ := hhigh s (not_lt.1 hcon)
    have : ∃ p, u s = fun _ => p := by
      rcases hse with h1 | h1
      · exact ⟨_, funext fun z => hleft s h1 z⟩
      · exact ⟨_, funext fun z => hright s h1 z⟩
    obtain ⟨p, hp'⟩ := this
    rw [hp', perturbedVariation_const, abs_zero] at h4
    linarith
  have hneg : ∀ s : High, ∃ ξ η' : ℂ → E, ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ η' ∧
      (∀ z ≠ 0, ξ z = η' z⁻¹) ∧ (∀ z, ‖ξ z‖ ≤ N₀) ∧
      (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ N₀ ∧
      perturbedVariation G (1 + ε) (u s) ξ ≤ -κ := by
    rintro ⟨s, hsI, hsH⟩
    obtain ⟨ξ, ⟨hξs, η', hη', hξη⟩, hξN, hξg, hξκ⟩ := hhigh s hsH
    rcases le_abs'.1 hξκ with h1 | h1
    · exact ⟨ξ, η', hξs, hη', hξη, fun z => (hξN z).trans (le_max_left _ _),
        hξg.trans (le_max_left _ _), h1⟩
    · refine ⟨fun z => -ξ z, fun z => -η' z, hξs.neg, hη'.neg,
        fun z hz => by simp only [hξη z hz], fun z => by
          rw [norm_neg]; exact (hξN z).trans (le_max_left _ _), ?_, ?_⟩
      · refine le_of_eq_of_le ?_ (hξg.trans (le_max_left _ _))
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp [fderiv_fun_neg, derivPair, pairSq]
      · have e : perturbedVariation G (1 + ε) (u s) (fun z => -ξ z) =
            -perturbedVariation G (1 + ε) (u s) ξ := by
          rw [perturbedVariation, perturbedVariation, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [meanVariation, fderiv_fun_neg, neg_apply, map_neg]
          ring
        linarith
  choose ξ η' hξs hη' hξη hξN hξg hξneg using hneg
  have hξm : ∀ i, IsSphereMap (ξ i) := fun i => ⟨hξs i, η' i, hη' i, hξη i⟩
  set O : High → Set ℝ := fun i =>
    Ioo 0 1 ∩ {s | perturbedVariation G (1 + ε) (u s) (ξ i) < -(κ / 2)}
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_Ioo.inter (isOpen_lt
    (hu'.continuous_perturbedVariation hb hε hε1 hs hG hKK' (hξm i) (hξN i)) continuous_const)
  have hcover : High ⊆ ⋃ i, O i := fun s hs' => mem_iUnion.2 ⟨⟨s, hs'⟩, ⟨
    lt_of_not_ge fun h1 => absurd hs'.2 (not_le.2 (hconst s (Or.inl h1))),
    lt_of_not_ge fun h1 => absurd hs'.2 (not_le.2 (hconst s (Or.inr h1)))⟩,
    show perturbedVariation G (1 + ε) (u s) (ξ ⟨s, hs'⟩) < -(κ / 2) by
      linarith [hξneg ⟨s, hs'⟩]⟩
  obtain ⟨t, ht⟩ := (isCompact_Icc.of_isClosed_subset hHc inter_subset_left).elim_finite_subcover
    O hO hcover
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ)) hHc
    (fun i : (t : Set High) => O i) (fun i => hO _)
    (ht.trans fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => contMDiff_iff_contDiff.1 (χ i).contMDiff
  have hχsum : ∀ s, ∑ i, χ i s ≤ 1 := fun s =>
    (finsum_eq_sum_of_fintype _).symm.trans_le (χ.sum_le_one s)
  have hχ0 : ∀ i s, s ∉ Ioo (0 : ℝ) 1 → χ i s = 0 := fun i s hs' =>
    image_eq_zero_of_notMem_tsupport fun hm => hs' (hχ i hm).1
  have hχneg : ∀ i s, χ i s * perturbedVariation G (1 + ε) (u s) (ξ i) ≤ χ i s * -(κ / 2) := by
    intro i s
    by_cases hm : s ∈ O i
    · exact mul_le_mul_of_nonneg_left hm.2.le (χ.nonneg i s)
    · rw [image_eq_zero_of_notMem_tsupport fun hx => hm (hχ i hx)]
      simp
  -- the combined variation and the pushed sweep-out
  set Ξ : ℝ → ℂ → E := fun s z => ∑ i, χ i s • ξ i z
  have hΞd : ∀ s z, fderiv ℝ (Ξ s) z = ∑ i, χ i s • fderiv ℝ (ξ i) z := fun s z => by
    exact (HasFDerivAt.fun_sum fun i _ =>
      ((hξs _).differentiable (by simp) z).hasFDerivAt.const_smul (χ i s)).fderiv
  have hΞN : ∀ s z, ‖Ξ s z‖ ≤ N₀ := fun s z => by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      ((Finset.sum_mul _ _ N₀).symm.trans_le (mul_le_of_le_one_left (le_max_right _ _) (hχsum s)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg i s)]
    exact mul_le_mul_of_nonneg_left (hξN _ z) (χ.nonneg i s)
  have hnear : ∀ x ∈ K, ∀ d : E, ‖d‖ ≤ N₀ →
      x + τ • d ∈ K' ∧ dist x (π (x + τ • d)) ≤ δ := by
    intro x hx d hd
    have h1 : dist (x + τ • d) x < min r₁ r₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
      exact (mul_le_mul_of_nonneg_left hd hτ0.le).trans_lt hτr
    have hm : x + τ • d ∈ K' :=
      mem_cthickening_of_dist_le _ x r₁ K hx (h1.le.trans (min_le_left _ _))
    refine ⟨hm, ?_⟩
    rw [show dist x (π (x + τ • d)) = dist (π x) (π (x + τ • d)) by rw [hπid x hx]]
    exact (hr₂' x (hKK' hx) _ hm (by rw [dist_comm]; exact h1.trans_le (min_le_right _ _))).le
  refine ⟨fun s z => π (u s z + τ • Ξ s z), ?_, fun s z => (hnear _ (huK s z) _ (hΞN s z)).2, ?_⟩
  · have hvK : ∀ s z, v s z ∈ K ∧ ‖∑ i, χ i s • η' i z‖ ≤ N₀ := by
      intro s z
      have hd : DenseRange (fun w : ({0}ᶜ : Set ℂ) => (w : ℂ)) :=
        (dense_compl_singleton 0).denseRange_val
      refine hd.induction_on
        (p := fun z => v s z ∈ K ∧ ‖∑ i, χ i s • η' i z‖ ≤ N₀) z
        ((hK.isClosed.preimage (hvS.comp (contDiff_prodMk_right s)).continuous).inter
          (isClosed_le (continuous_norm.comp (continuous_finsetSum _ fun i _ =>
            (hη' _).continuous.const_smul _)) continuous_const)) fun w => ?_
      have h1 := huv s (w : ℂ)⁻¹ (inv_ne_zero w.2)
      rw [inv_inv] at h1
      refine ⟨h1 ▸ huK s _, ?_⟩
      have h2 : ∑ i, χ i s • η' i (w : ℂ) = Ξ s (w : ℂ)⁻¹ := Finset.sum_congr rfl fun i _ => by
        rw [hξη i _ (inv_ne_zero w.2), inv_inv]
      rw [h2]
      exact hΞN s _
    refine ⟨?_, ⟨fun s z => π (v s z + τ • ∑ i, χ i s • η' i z), ?_, fun s z hz => ?_⟩,
      fun s z => hπK (hr₁U (hnear _ (huK s z) _ (hΞN s z)).1), fun s hs' z => ?_, fun s hs' z => ?_⟩
    · exact hπ.comp_contDiff (huS.add ((ContDiff.sum fun i _ =>
        ((hχs i).comp contDiff_fst).smul ((hξs _).comp contDiff_snd)).const_smul τ))
        fun q => hr₁U (hnear _ (huK q.1 q.2) _ (hΞN q.1 q.2)).1
    · exact hπ.comp_contDiff (hvS.add ((ContDiff.sum fun i _ =>
        ((hχs i).comp contDiff_fst).smul ((hη' _).comp contDiff_snd)).const_smul τ))
        fun q => hr₁U (hnear _ (hvK q.1 q.2).1 _ (hvK q.1 q.2).2).1
    · simp only [Ξ, huv s z hz, hξη _ z hz]
    all_goals
      simp only [Ξ, fun i => hχ0 i s (fun h' => by linarith [h'.1, h'.2]),
        fun i => hχ0 i (0 : ℝ) (fun h' => by linarith [h'.1]),
        fun i => hχ0 i (1 : ℝ) (fun h' => by linarith [h'.2]), zero_smul, Finset.sum_const_zero,
        smul_zero, add_zero]
    · rw [hleft s hs' z]
    · rw [hright s hs' z]
  intro s
  -- the energy of a pushed slice
  have hu1 : ContDiff ℝ 1 (u s) := (hus s).1.of_le (by simp)
  have hΞm : IsSphereMap (Ξ s) :=
    ⟨ContDiff.sum fun i _ => (hξs _).const_smul _, fun z => ∑ i, χ i s • η' i z,
      ContDiff.sum fun i _ => (hη' _).const_smul _, fun z hz => by simp only [Ξ, hξη _ z hz]⟩
  have hw : IsSphereMap fun z => u s z + τ • Ξ s z := by
    obtain ⟨ha, a, ha', hua⟩ := hus s
    obtain ⟨hb', b, hb'', hΞb⟩ := hΞm
    exact ⟨ha.add (hb'.const_smul τ), fun z => a z + τ • b z, ha'.add (hb''.const_smul τ),
      fun z hz => by simp only [hua z hz, hΞb z hz]⟩
  have hwK : ∀ z, u s z + τ • Ξ s z ∈ K' := fun z => (hnear _ (huK s z) _ (hΞN s z)).1
  have h1 := perturbedEnergy_comp_le hp (w := fun z => u s z + τ • Ξ s z) (π := π)
    (hw.1.differentiable (by simp))
    (fun z => (hπ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hr₁U (hwK z))))
    (fun z => hcontr _ (hr₁U (hwK z))) (a := 1 + ε) (by linarith)
    (hw.integrable_perturb hs hp hG.continuous (by linarith)).1
  have h2 := hexp ε ⟨hε, hε1⟩ τ hτ1 (u s) (Ξ s) hu1 (hΞm.1.of_le (by simp)) (huK' s) (hΞN s) hwK
    ((hus s).integrable_growth hε) (hΞm.integrable_growth hε)
  have h3 : ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u s) z))) ≤ Tu := by
    refine (hb.integral_growth_le hε hε1 hGc hu1 (huK' s) ((hus s).integrable_growth hε)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)
        (sq_nonneg _))
    have : Λ * h ≤ |Λ| := by
      calc Λ * h ≤ |Λ| * h := mul_le_mul_of_nonneg_right (le_abs_self Λ) hh0.le
        _ ≤ |Λ| * 1 := mul_le_mul_of_nonneg_left hh1 (abs_nonneg Λ)
        _ = |Λ| := mul_one _
    linarith [hup s, le_abs_self γ]
  have h4 : ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (Ξ s) z))) ≤ Tξ := by
    calc _ ≤ ∫ z, (16 * roundDensity z + 64 * ∑ i, χ i s *
          growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (ξ i) z)))) := by
          refine integral_mono (hΞm.integrable_growth hε) ((integrable_roundDensity.const_mul _).add
            ((integrable_finsetSum _ fun i _ =>
              ((hξm _).integrable_growth hε).const_mul _).const_mul _)) fun z => ?_
          rw [hΞd s z]
          exact growth_pairSq_sum_le _ (roundDensity_pos z) hε hε1 (fun i _ => χ.nonneg i s)
            (hχsum s) _
      _ ≤ Tξ := by
          rw [integral_add (integrable_roundDensity.const_mul _) ((integrable_finsetSum _
            fun i _ => ((hξm _).integrable_growth hε).const_mul _).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun i _ => ((hξm _).integrable_growth hε).const_mul _]
          simp only [integral_const_mul, Tξ]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hξg _) (χ.nonneg i s)).trans
            ((Finset.sum_mul _ _ N₀).symm.trans_le
              (mul_le_of_le_one_left (le_max_right _ _) (hχsum s)))
  have h5 : ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (u s z)
      (derivPair (fderiv ℝ (u s) z)) (Ξ s z) (derivPair (fderiv ℝ (Ξ s) z)) =
      ∑ i, χ i s * perturbedVariation G (1 + ε) (u s) (ξ i) := by
    simp only [perturbedVariation_eq_integral (fun z => hs _), ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hb.integrable_variation hε hε1 hGc hDc hu1 (huK' s)
      ((hξs _).of_le (by simp)) (hξN _) ((hus s).integrable_growth hε)
      ((hξm _).integrable_growth hε)).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hΞd s z]
    rw [show derivPair (∑ i, χ i s • fderiv ℝ (ξ i) z) =
        ∑ i, χ i s • derivPair (fderiv ℝ (ξ i) z) from by
      simp only [derivPair]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum], variation_sum]
  have h6 : (∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (u s z)
      (derivPair (fderiv ℝ (u s) z)) (Ξ s z) (derivPair (fderiv ℝ (Ξ s) z))) ≤
      (∑ i, χ i s) * -(κ / 2) := by
    rw [h5, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hχneg i s
  have hrest : A * τ ^ 2 * ((∫ z, growth (roundDensity z) ε
      (pairSq (derivPair (fderiv ℝ (u s) z)))) +
      ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (Ξ s) z)))) ≤ η * h / 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)).trans hsmall
  have hτv := mul_le_mul_of_nonneg_left h6 hτ0.le
  show perturbedEnergy G (1 + ε) (π ∘ fun z => u s z + τ • Ξ s z) ≤ _
  refine h1.trans (h2.trans ?_)
  by_cases hsH : s ∈ High
  · have hone : ∑ i, χ i s = 1 :=
      (finsum_eq_sum_of_fintype _).symm.trans (χ.sum_eq_one hsH)
    rw [hone] at hτv
    have : τ * (1 * -(κ / 2)) = -((|Λ| + η) * h) := by
      simp only [τ, J]
      field_simp
    nlinarith [hup s, mul_le_mul_of_nonneg_right (le_abs_self Λ) hh0.le]
  · have hlow : perturbedEnergy G (1 + ε) (u s) < γ - η * h := by
      by_cases hsI : s ∈ Icc (0 : ℝ) 1
      · exact not_le.1 fun h' => hsH ⟨hsI, h'⟩
      · refine hconst s ?_
        by_contra h'
        simp only [not_or, not_le] at h'
        exact hsI ⟨h'.1.le, h'.2.le⟩
    have : τ * ((∑ i, χ i s) * -(κ / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ0.le (mul_nonpos_of_nonneg_of_nonpos
        (Finset.sum_nonneg fun i _ => χ.nonneg i s) (by linarith))
    linarith

/-- **Almost critical slices.** Let members of the class have all slices within `Λ h` above the
perturbed width, with a property `Q h` for those within `η h` of it, for all small `h`.  Then
there are slices of energy tending to the width, with the property, that are almost critical. -/
theorem exists_almost_critical_slices {U : Set E} {π : E → E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hπ : ContDiffOn ℝ ∞ π U) (hπK : MapsTo π U K) (hπid : ∀ x ∈ K, π x = x)
    (hG : ContDiff ℝ ∞ G) (hs : ∀ x v w, G x v w = G x w v) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v)
    (hcontr : ∀ x ∈ U, ∀ v, G (π x) (fderiv ℝ π x v) (fderiv ℝ π x v) ≤ G x v v)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {𝒮 : Set (ℝ → ℂ → E)} (h𝒮 : ∀ u ∈ 𝒮, IsSweepOut K u) {δ : ℝ}
    (hδ : 0 < δ)
    (hclosed : ∀ u ∈ 𝒮, ∀ u', IsSweepOut K u' → (∀ s z, dist (u s z) (u' s z) ≤ δ) → u' ∈ 𝒮)
    {Λ η : ℝ} (hη : 0 < η) {Q : ℝ → (ℂ → E) → Prop}
    (hsel : ∀ᶠ h in 𝓝[>] 0, ∃ u ∈ 𝒮, ∀ s,
      perturbedEnergy G (1 + ε) (u s) ≤ perturbedWidth G (1 + ε) 𝒮 + Λ * h ∧
      (perturbedWidth G (1 + ε) 𝒮 - η * h ≤ perturbedEnergy G (1 + ε) (u s) → Q h (u s))) :
    ∃ (h : ℕ → ℝ) (w : ℕ → ℂ → E), Tendsto h atTop (𝓝[>] 0) ∧
      (∀ k, IsSphereMap (w k) ∧ (∀ z, w k z ∈ K) ∧ Q (h k) (w k)) ∧
      Tendsto (fun k => perturbedEnergy G (1 + ε) (w k)) atTop
        (𝓝 (perturbedWidth G (1 + ε) 𝒮)) ∧
      ∀ N : ℝ, ∀ ζ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ ξ : ℂ → E, IsSphereMap ξ → (∀ z, ‖ξ z‖ ≤ N) →
        (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ N →
        |perturbedVariation G (1 + ε) (w k) ξ| ≤ ζ := by
  have hp : ∀ x v, 0 ≤ G x v v := fun x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos x v hv).le
  set γ := perturbedWidth G (1 + ε) 𝒮
  have step : ∀ k : ℕ, ∃ (h : ℝ) (w : ℂ → E), (0 < h ∧ h ≤ 1 / (k + 1)) ∧
      (IsSphereMap w ∧ (∀ z, w z ∈ K) ∧ Q h w) ∧
      (γ - η * h ≤ perturbedEnergy G (1 + ε) w ∧ perturbedEnergy G (1 + ε) w ≤ γ + Λ * h) ∧
      ∀ ξ, IsSphereMap ξ → (∀ z, ‖ξ z‖ ≤ k) →
        (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ k →
        |perturbedVariation G (1 + ε) w ξ| ≤ 1 / (k + 1) := by
    intro k
    obtain ⟨h₀, hh₀, hdes⟩ := exists_descent hK hU hKU hπ hπK hπid hG hs hpos hcontr hε hε1 γ Λ hη
      (show (0 : ℝ) < 1 / (k + 1) by positivity) k hδ
    obtain ⟨h, ⟨u, hu, hb⟩, hh⟩ := (hsel.and
      (Ioo_mem_nhdsGT (lt_min hh₀ (show (0 : ℝ) < 1 / (k + 1) by positivity)))).exists
    obtain ⟨s, hs1, hs2⟩ : ∃ s, γ - η * h ≤ perturbedEnergy G (1 + ε) (u s) ∧
        ∀ ξ, IsSphereMap ξ → (∀ z, ‖ξ z‖ ≤ k) →
          (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ k →
          |perturbedVariation G (1 + ε) (u s) ξ| ≤ 1 / (k + 1) := by
      by_contra hno
      simp only [not_exists, not_and, not_forall, not_le] at hno
      obtain ⟨u', hu', hd, hE⟩ := hdes h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ u (h𝒮 u hu)
        (fun s => (hb s).1) fun s hs' => by
          obtain ⟨ξ, h1, h2, h3, h4⟩ := hno s hs'
          exact ⟨ξ, h1, h2, h3, h4.le⟩
      have := perturbedWidth_le hp (show (1 : ℝ) ≤ 1 + ε by linarith) (hclosed u hu u' hu' hd) hE
      nlinarith [mul_pos hη hh.1]
    exact ⟨h, u s, ⟨hh.1, (hh.2.trans_le (min_le_right _ _)).le⟩,
      ⟨(h𝒮 u hu).isSphereMap s, (h𝒮 u hu).2.2.1 s, (hb s).2 hs1⟩, ⟨hs1, (hb s).1⟩, hs2⟩
  choose h w hh hw hE hcrit using step
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto h atTop (𝓝 0) := squeeze_zero (fun k => (hh k).1.le) (fun k => (hh k).2) h1
  refine ⟨h, w, tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => (hh k).1⟩, hw, ?_,
    fun N ζ hζ => ?_⟩
  · have hl := (hlim.const_mul η).const_sub γ
    have hu := (hlim.const_mul Λ).const_add γ
    rw [mul_zero, sub_zero] at hl
    rw [mul_zero, add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun k => (hE k).1) fun k => (hE k).2
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
      ((h1.eventually (eventually_le_nhds hζ)).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop N))
    exact ⟨k₀, fun k hk ξ hξ hN hg => (hcrit k ξ hξ (fun z => (hN z).trans (hk₀ k hk).2)
      (hg.trans (hk₀ k hk).2)).trans (hk₀ k hk).1⟩

end Riemannian.Width
