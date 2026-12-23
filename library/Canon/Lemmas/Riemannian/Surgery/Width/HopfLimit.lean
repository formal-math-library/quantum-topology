/-
The Hopf density of a limit of maps with two derivatives.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerLimit
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalPoint
import Canon.Lemmas.Riemannian.Surgery.Width.HopfJet
import Canon.Lemmas.Riemannian.Surgery.Width.HopfModulus

/-!
# The Hopf density at a limit with two derivatives

Let smooth maps converge on a disc to a two-jet.  If the limit has no first variation along
fields of compact support, then its weighted Hopf density satisfies the weak stress equation
against tests supported in the disc.  Its truncated Hopf density differs from its translates in
`L¹` by at most the shift times the weighted tension and defects and `L` times the energy.

## Main definitions

* `Riemannian.Width.jetWeightedHopf`, `Riemannian.Width.jetStressDefect`,
  `Riemannian.Width.jetStress`: the terms of the stress equation as functions of a jet.
* `Riemannian.Width.jetVariationAlong`: the variation along a derivative.

## Main results

* `Riemannian.Width.IsJetLimit.stress_equation`: the equation.
* `Riemannian.Width.IsJetLimit.integral_truncHopf_sub_translate_le`: the modulus.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology
open StableMappingClass.Moduli

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ}

variable (G) in
/-- The weighted conjugate Hopf density of a jet. -/
def jetWeightedHopf (ε : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) : ℂ :=
  ((1 + 2 * jetEnergy G z x P) ^ ε : ℝ) * jetHopf G x P

variable (G) in
/-- The stress defect of a jet. -/
def jetStressDefect (ε : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) : ℝ :=
  (1 + 2 * jetEnergy G z x P) ^ ε * jetEnergy G z x P - perturb (1 + ε) (jetEnergy G z x P)

omit [FiniteDimensional ℝ E] in
/-- On the jet of a map these are the two sides for the map. -/
theorem jetStress_eq (ε : ℝ) (v : ℂ → E) (z : ℂ) :
    jetWeightedHopf G ε z (v z) (fderiv ℝ v z) = weightedHopf G (1 + ε) v z ∧
      jetStressDefect G ε z (v z) (fderiv ℝ v z) = stressDefect G (1 + ε) v z := by
  simp [jetWeightedHopf, jetStressDefect, weightedHopf, stressDefect, jetEnergy_eq, jetHopf_eq]

omit [FiniteDimensional ℝ E] in
/-- A metric is positive semidefinite. -/
theorem apply_self_nonneg_of_isMetricOn (hG : IsMetricOn G univ) (x v : E) : 0 ≤ G x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hG.pos _ (mem_univ x) v hv).le

omit [FiniteDimensional ℝ E] in
/-- The jet functions are continuous. -/
theorem continuous_jetHopf_terms (hG : IsMetricOn G univ) {ε : ℝ} (hε : 0 ≤ ε) {Y : Type*}
    [TopologicalSpace Y] {z : Y → ℂ} {x : Y → E} {p : Y → ℂ →L[ℝ] E} (hz : Continuous z)
    (hx : Continuous x) (hp : Continuous p) :
    (Continuous fun j => jetEnergy G (z j) (x j) (p j)) ∧
    (Continuous fun j => jetHopf G (x j) (p j)) ∧
    (Continuous fun j => jetWeightedHopf G ε (z j) (x j) (p j)) ∧
    Continuous fun j => jetStressDefect G ε (z j) (x j) (p j) := by
  have hg : Continuous fun j => G (x j) :=
    (contDiffOn_univ.1 hG.contDiffOn).continuous.comp hx
  have hpair : ∀ a b : ℂ, Continuous fun j => G (x j) (p j a) (p j b) := fun a b =>
    (hg.clm_apply (hp.clm_apply continuous_const)).clm_apply (hp.clm_apply continuous_const)
  have he : Continuous fun j => jetEnergy G (z j) (x j) (p j) :=
    (((hpair 1 1).add (hpair I I)).div_const 2).div (continuous_roundDensity.comp hz)
      fun j => (roundDensity_pos (z j)).ne'
  have hw : Continuous fun j => (1 + 2 * jetEnergy G (z j) (x j) (p j)) ^ ε :=
    (continuous_const.add (continuous_const.mul he)).rpow_const fun _ => Or.inr hε
  have hΦ : Continuous fun j => jetHopf G (x j) (p j) :=
    equivRealProdCLM.symm.continuous.comp
      ((((hpair 1 1).sub (hpair I I)).div_const 2).prodMk (hpair 1 I).neg)
  refine ⟨he, hΦ, (continuous_ofReal.comp hw).mul hΦ, (hw.mul he).sub ?_⟩
  exact (((continuous_const.add (continuous_const.mul he)).rpow_const
    fun _ => Or.inr (by linarith)).sub continuous_const).div_const _

omit [FiniteDimensional ℝ E] in
/-- Bounds of the weight and the jet functions by the energy density. -/
theorem jetStress_le (hG : IsMetricOn G univ) {ε : ℝ} (hε : 0 ≤ ε) (z : ℂ) (x : E)
    (P : ℂ →L[ℝ] E) :
    ‖jetWeightedHopf G ε z x P‖ ≤
        (1 + 2 * jetEnergy G z x P) ^ ε * (roundDensity z * jetEnergy G z x P) ∧
      0 ≤ jetStressDefect G ε z x P ∧
      jetStressDefect G ε z x P ≤ (1 + 2 * jetEnergy G z x P) ^ ε * jetEnergy G z x P := by
  have he : 0 ≤ jetEnergy G z x P := IsMetricOn.jetEnergy_nonneg hG z x P
  have hw : 0 ≤ (1 + 2 * jetEnergy G z x P) ^ ε := Real.rpow_nonneg (by linarith) _
  refine ⟨?_, ?_, ?_⟩
  · rw [jetWeightedHopf, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left
      (norm_jetHopf_le hG.symm (apply_self_nonneg_of_isMetricOn hG x)) hw
  · have h := perturb_le_rpow_mul (a := 1 + ε) (by linarith) he
    rw [add_sub_cancel_left] at h
    rw [jetStressDefect]
    linarith
  · have h := le_perturb (a := 1 + ε) (by linarith) he
    rw [jetStressDefect]
    linarith

/-- On a disc and a compact set of values the weight grows at most linearly, and the energy at
most quadratically, in the derivative. -/
theorem exists_weight_bound (hG : IsMetricOn G univ) {K : Set E} (hK : IsCompact K) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ P : ℂ →L[ℝ] E,
      roundDensity z * jetEnergy G z x P ≤ C * ‖P‖ ^ 2 ∧ jetEnergy G z x P ≤ C * ‖P‖ ^ 2 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 → (1 + 2 * jetEnergy G z x P) ^ ε ≤ 1 + C * ‖P‖ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_jet_bound hG hK
  set M := (1 + r ^ 2) ^ 2 / 4
  set C₁ := C₀ + M * C₀
  have hM : 0 ≤ M := by positivity
  refine ⟨C₁ + Real.sqrt (2 * C₁), by positivity, fun z hz x hx P => ?_⟩
  have hρe := (hC x hx z P 0).1
  have hρ := roundDensity_pos z
  have he : 0 ≤ jetEnergy G z x P := IsMetricOn.jetEnergy_nonneg hG z x P
  have hρM : 1 ≤ M * roundDensity z := by
    have hn : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
    have hzr : 1 + normSq z ≤ 1 + r ^ 2 := by
      rw [normSq_eq_norm_sq]
      linarith [pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2]
    rw [roundDensity, show M * (4 / (1 + normSq z) ^ 2) = (1 + r ^ 2) ^ 2 / (1 + normSq z) ^ 2 by
      simp only [M]; ring, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hn.le hzr 2
  have h1 : jetEnergy G z x P ≤ M * C₀ * ‖P‖ ^ 2 := by
    calc jetEnergy G z x P ≤ M * roundDensity z * jetEnergy G z x P :=
          le_mul_of_one_le_left he hρM
      _ = M * (roundDensity z * jetEnergy G z x P) := by ring
      _ ≤ M * (C₀ * ‖P‖ ^ 2) := mul_le_mul_of_nonneg_left hρe hM
      _ = M * C₀ * ‖P‖ ^ 2 := by ring
  have h0 : 0 ≤ Real.sqrt (2 * C₁) := Real.sqrt_nonneg _
  refine ⟨hρe.trans ?_, h1.trans ?_, fun ε hε hε2 => ?_⟩
  · have : 0 ≤ M * C₀ := by positivity
    gcongr
    simp only [C₁]
    linarith
  · gcongr
    simp only [C₁]
    linarith
  · refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hε2).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hs : Real.sqrt (2 * C₁) ^ 2 = 2 * C₁ := Real.sq_sqrt (by positivity)
    have hP := norm_nonneg P
    have h2 : 2 * jetEnergy G z x P ≤ 2 * C₁ * ‖P‖ ^ 2 := by
      have : M * C₀ * ‖P‖ ^ 2 ≤ C₁ * ‖P‖ ^ 2 := by
        gcongr
        simp only [C₁]
        linarith
      linarith
    have h3 : Real.sqrt (2 * C₁) * ‖P‖ ≤ (C₁ + Real.sqrt (2 * C₁)) * ‖P‖ := by
      gcongr
      have : 0 ≤ C₁ := by positivity
      linarith
    nlinarith [mul_nonneg h0 hP, pow_le_pow_left₀ (mul_nonneg h0 hP) h3 2]

variable {r : ℝ} {v : ℕ → ℂ → E} {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
  {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The limit has values in every compact set that the maps share. -/
theorem IsJetLimit.exists_mem (h : IsJetLimit r v u P H) :
    ∃ K : Set E, IsCompact K ∧ (∀ n, ∀ z ∈ ball (0 : ℂ) r, v n z ∈ K) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), u z ∈ K := by
  obtain ⟨K, hK, hv⟩ := h.exists_isCompact
  refine ⟨K, hK, hv, ?_⟩
  filter_upwards [h.ae_tendsto, ae_restrict_mem measurableSet_ball] with z hz hzb
  exact hK.isClosed.mem_of_tendsto hz (Eventually.of_forall fun n => hv n z hzb)

variable (G) in
/-- The density of the stress equation of a jet against a test field `X`. -/
def jetStress (ε : ℝ) (X : ℂ → ℂ) (z : ℂ) (x : E) (p : ℂ →L[ℝ] E) : ℂ :=
  jetWeightedHopf G ε z x p * wirtingerBar X z +
    ((roundDensity z * jetStressDefect G ε z x p : ℝ) : ℂ) * wirtinger X z +
    (jetStressDefect G ε z x p : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z * X z

variable (G) in
/-- The variation at a one-jet `(x, p)` along the field `q (X)` of a second jet `(q, Q)`. -/
def jetVariationAlong (ε : ℝ) (X : ℂ → ℂ) (z : ℂ) (x : E) (p q : ℂ →L[ℝ] E)
    (Q : ℂ →L[ℝ] ℂ →L[ℝ] E) : ℝ :=
  variation G (fderiv ℝ G) (roundDensity z) ε x (derivPair p) (q (X z))
    (derivPair (q.comp (fderiv ℝ X z) + Q.flip (X z)))

/-- A polynomial bound. -/
theorem mul_add_pow_le (m t : ℝ) :
    (1 + m) * (m * (m + t) + m ^ 3) ≤ 10 * (1 + m ^ 4 + t ^ 2) := by
  nlinarith [sq_nonneg (m - t), sq_nonneg (m ^ 2 - t), sq_nonneg (m ^ 2 - 1),
    sq_nonneg (m ^ 2 - m), sq_nonneg (m - 1)]

/-- On a disc and a compact set of values both densities grow at most like `1 + |p|⁴ + |Q|²`. -/
theorem exists_stress_bound (hG : IsMetricOn G univ) {K : Set E} (hK : IsCompact K) (r : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ (p q : ℂ →L[ℝ] E)
      (Q : ℂ →L[ℝ] ℂ →L[ℝ] E),
      ‖jetStress G ε X z x p‖ ≤ C * (1 + ‖p‖ ^ 4 + ‖Q‖ ^ 2) ∧
      |jetVariationAlong G ε X z x p q Q| ≤ C * (1 + ‖(p, q)‖ ^ 4 + ‖Q‖ ^ 2) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x =>
    (hG.contDiffAt (mem_univ x)).continuousAt
  have hDGc : Continuous (fderiv ℝ G) :=
    ((contDiffOn_univ.1 hG.contDiffOn).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv
      one_ne_zero
  obtain ⟨hwc, hwc'⟩ := continuousOn_wirtinger isOpen_univ (hX.of_le (by simp)).contDiffOn
  simp only [continuousOn_univ] at hwc hwc'
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (((hwc'.norm.add hwc.norm).add hX.continuous.norm).add
      (hX.continuous_fderiv (by simp)).norm).continuousOn
  obtain ⟨C, hC0, hC⟩ := exists_weight_bound hG hK r
  obtain ⟨B, hB0, hB⟩ := exists_forall_norm_le hK (f := G) hGc.continuousOn
  obtain ⟨B', hB'0, hB'⟩ := exists_forall_norm_le hK (f := fderiv ℝ G) hDGc.continuousOn
  set A' := max A 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  refine ⟨9 * A' * (1 + C) ^ 2 + 20 * (B + B') * A' * (1 + C), by positivity,
    fun z hz x hx p q Q => ?_⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ : ‖wirtingerBar X z‖ ≤ A' ∧ ‖wirtinger X z‖ ≤ A' ∧
      ‖X z‖ ≤ A' ∧ ‖fderiv ℝ X z‖ ≤ A' := by
    have h1 := (hA z (ball_subset_closedBall hz)).trans (le_max_left A 0)
    simp only [Pi.add_apply] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg (wirtingerBar X z), norm_nonneg (wirtinger X z), norm_nonneg (X z),
        norm_nonneg (fderiv ℝ X z)]
  obtain ⟨hρe, -, hw⟩ := hC z hz x hx p
  have hw' := hw ε hε hε2
  have hw0 : 0 ≤ (1 + 2 * jetEnergy G z x p) ^ ε :=
    Real.rpow_nonneg (by linarith [IsMetricOn.jetEnergy_nonneg hG z x p]) _
  have hρ := roundDensity_pos z
  constructor
  · obtain ⟨hF, hd0, hd⟩ := jetStress_le hG hε z x p
    set T := (1 + C) ^ 2 * (1 + ‖p‖ ^ 4) with hT
    have hT0 : 0 ≤ T := by positivity
    have hwT : (1 + 2 * jetEnergy G z x p) ^ ε * (C * ‖p‖ ^ 2) ≤ 2 * T := by
      refine (mul_le_mul_of_nonneg_right hw' (by positivity)).trans ?_
      have h1 : ‖p‖ ^ 2 ≤ 1 + ‖p‖ ^ 4 := by nlinarith [sq_nonneg (‖p‖ ^ 2 - 1)]
      have h2 : ‖p‖ ^ 3 ≤ 1 + ‖p‖ ^ 4 := by
        nlinarith [sq_nonneg (‖p‖ ^ 2 - ‖p‖), sq_nonneg (‖p‖ ^ 2 - 1)]
      calc (1 + C * ‖p‖) * (C * ‖p‖ ^ 2) = C * ‖p‖ ^ 2 + C ^ 2 * ‖p‖ ^ 3 := by ring
        _ ≤ C * (1 + ‖p‖ ^ 4) + C ^ 2 * (1 + ‖p‖ ^ 4) := by gcongr
        _ = (C + C ^ 2) * (1 + ‖p‖ ^ 4) := by ring
        _ ≤ 2 * (1 + C) ^ 2 * (1 + ‖p‖ ^ 4) := by gcongr; nlinarith
        _ = 2 * T := by rw [hT]; ring
    have hF' : ‖jetWeightedHopf G ε z x p‖ ≤ 2 * T :=
      hF.trans ((mul_le_mul_of_nonneg_left hρe hw0).trans hwT)
    have hρd : roundDensity z * jetStressDefect G ε z x p ≤ 2 * T :=
      ((mul_le_mul_of_nonneg_left hd hρ.le).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hρe hw0).trans hwT)
    have h3 : jetStressDefect G ε z x p * ‖wirtinger (fun w => (roundDensity w : ℂ)) z‖ ≤ 2 * T :=
      (mul_le_mul_of_nonneg_left (norm_wirtinger_roundDensity_le z) hd0).trans
        ((mul_comm _ _).trans_le hρd)
    rw [jetStress]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hd0, abs_of_nonneg (mul_nonneg hρ.le hd0)]
    calc _ ≤ 2 * T * A' + 2 * T * A' + 2 * T * A' :=
          add_le_add (add_le_add (mul_le_mul hF' hA1 (norm_nonneg _) (by positivity))
            (mul_le_mul hρd hA2 (norm_nonneg _) (by positivity)))
            (mul_le_mul h3 hA3 (norm_nonneg _) (by positivity))
      _ ≤ 9 * A' * (1 + C) ^ 2 * (1 + ‖p‖ ^ 4) := by
          rw [hT]
          nlinarith [mul_nonneg hA'0 hT0]
      _ ≤ _ := by
          refine mul_le_mul (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)
  · set m := ‖(p, q)‖
    have hm0 : 0 ≤ m := norm_nonneg _
    have hp : ‖p‖ ≤ m := norm_fst_le (p, q)
    set R := q.comp (fderiv ℝ X z) + Q.flip (X z)
    have hR : ‖R‖ ≤ A' * (m + ‖Q‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [mul_add]
      refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        ((Q.flip.le_opNorm _).trans ?_)
      · rw [mul_comm A']
        gcongr
        exact norm_snd_le (p, q)
      · rw [ContinuousLinearMap.opNorm_flip, mul_comm A']
        gcongr
    have hev : ∀ (T : ℂ →L[ℝ] E) (a : ℂ), ‖a‖ = 1 → ‖T a‖ ≤ ‖T‖ := fun T a ha => by
      simpa [ha] using T.le_opNorm a
    have hGx : ∀ a : ℂ, ‖a‖ = 1 → |G x (p a) (R a)| ≤ B * (m * (A' * (m + ‖Q‖))) := fun a ha =>
      (abs_apply_le_norm_mul _ (hB x hx) _ _).trans (by
        gcongr
        · exact (hev p a ha).trans hp
        · exact (hev R a ha).trans hR)
    have hξ : ‖q (X z)‖ ≤ m * A' := (q.le_opNorm _).trans (by gcongr; exact norm_snd_le (p, q))
    have hDx : ∀ a : ℂ, ‖a‖ = 1 →
        |fderiv ℝ G x (q (X z)) (p a) (p a)| ≤ B' * (m * A') * (m * m) := fun a ha =>
      (abs_apply_le_norm_mul _ (((fderiv ℝ G x).le_opNorm _).trans
        (mul_le_mul (hB' x hx) hξ (norm_nonneg _) hB'0)) _ _).trans (by
          gcongr <;> exact (hev p a ha).trans hp)
    have hwe : weight (roundDensity z) ε (pairForm (G x) (derivPair p) (derivPair p)) =
        (1 + 2 * jetEnergy G z x p) ^ ε := by
      simp only [weight, pairForm, derivPair, jetEnergy]
      congr 1
      ring
    have habs : |pairForm (G x) (derivPair p) (derivPair R) +
        pairForm (fderiv ℝ G x (q (X z))) (derivPair p) (derivPair p) / 2| ≤
          2 * (B + B') * A' * (m * (m + ‖Q‖) + m ^ 3) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      have h1 := (abs_add_le _ _).trans (add_le_add (hGx 1 norm_one) (hGx I norm_I))
      have h2 := (abs_add_le _ _).trans (add_le_add (hDx 1 norm_one) (hDx I norm_I))
      simp only [pairForm, derivPair]
      nlinarith [mul_nonneg (mul_nonneg hB'0 hA'0) (mul_nonneg hm0 (add_nonneg hm0
        (norm_nonneg Q))), mul_nonneg (mul_nonneg hB0 hA'0) (pow_nonneg hm0 3),
        mul_nonneg (mul_nonneg hB'0 hA'0) (pow_nonneg hm0 3)]
    have hwm : (1 + 2 * jetEnergy G z x p) ^ ε ≤ (1 + C) * (1 + m) := by
      refine hw'.trans ?_
      linarith [mul_le_mul_of_nonneg_left hp hC0]
    rw [jetVariationAlong, variation, hwe, abs_mul, abs_of_nonneg hw0]
    calc (1 + 2 * jetEnergy G z x p) ^ ε * _
        ≤ (1 + C) * (1 + m) * (2 * (B + B') * A' * (m * (m + ‖Q‖) + m ^ 3)) :=
          mul_le_mul hwm habs (abs_nonneg _) (by positivity)
      _ = 2 * (B + B') * A' * (1 + C) * ((1 + m) * (m * (m + ‖Q‖) + m ^ 3)) := by ring
      _ ≤ 2 * (B + B') * A' * (1 + C) * (10 * (1 + m ^ 4 + ‖Q‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_add_pow_le m _) ?_
          positivity
      _ = 20 * (B + B') * A' * (1 + C) * (1 + m ^ 4 + ‖Q‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

omit [FiniteDimensional ℝ E] in
/-- Both densities are continuous in the jet. -/
theorem continuous_stress (hG : IsMetricOn G univ) {ε : ℝ} (hε : 0 ≤ ε) {X : ℂ → ℂ}
    (hX : ContDiff ℝ ∞ X) :
    (Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetStress G ε X j.1 j.2.1 j.2.2.1) ∧
      Continuous fun j : ℂ × E × ((ℂ →L[ℝ] E) × (ℂ →L[ℝ] E)) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        jetVariationAlong G ε X j.1 j.2.1 j.2.2.1.1 j.2.2.1.2 j.2.2.2 := by
  obtain ⟨hwc, hwc'⟩ := continuousOn_wirtinger isOpen_univ (hX.of_le (by simp)).contDiffOn
  obtain ⟨hρw, -⟩ := continuousOn_wirtinger (f := fun w => (roundDensity w : ℂ)) isOpen_univ
    ((ofRealCLM.contDiff.comp contDiff_roundDensity).contDiffOn)
  simp only [continuousOn_univ] at hwc hwc' hρw
  obtain ⟨-, -, hFc, hdc⟩ := continuous_jetHopf_terms hG hε
    (z := fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.1) continuous_fst
    continuous_snd.fst continuous_snd.snd.fst
  have hG1 : ContDiff ℝ 1 G := (contDiffOn_univ.1 hG.contDiffOn).of_le (by simp)
  have hp : Continuous fun T : ℂ →L[ℝ] E => derivPair T :=
    (continuous_id.clm_apply continuous_const).prodMk (continuous_id.clm_apply continuous_const)
  constructor
  · simp only [jetStress]
    exact ((hFc.mul (hwc'.comp continuous_fst)).add
      ((continuous_ofReal.comp ((continuous_roundDensity.comp continuous_fst).mul hdc)).mul
        (hwc.comp continuous_fst))).add
      (((continuous_ofReal.comp hdc).mul (hρw.comp continuous_fst)).mul
        (hX.continuous.comp continuous_fst))
  · simp only [jetVariationAlong]
    exact continuous_variation (K := univ) hε hG1.continuous.continuousOn
      (hG1.continuous_fderiv one_ne_zero).continuousOn
      (continuous_roundDensity.comp continuous_fst) (fun _ => roundDensity_pos _)
      continuous_snd.fst (fun _ => mem_univ _) (hp.comp continuous_snd.snd.fst.fst)
      (continuous_snd.snd.fst.snd.clm_apply (hX.continuous.comp continuous_fst))
      (hp.comp ((continuous_snd.snd.fst.snd.clm_comp
        ((hX.continuous_fderiv (by simp)).comp continuous_fst)).add
        (((ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ E).continuous.comp continuous_snd.snd.snd).clm_apply
          (hX.continuous.comp continuous_fst))))

/-- The stress integrals of the maps tend to that of the limit. -/
theorem IsJetLimit.tendsto_stress (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hXr : tsupport X ⊆ ball 0 r) :
    Tendsto (fun n => (∫ z, jetStress G ε X z (v n z) (fderiv ℝ (v n) z)).re) atTop
      (𝓝 (∫ z, jetStress G ε X z (u z) (P z)).re) := by
  have hSc := (continuous_stress (E := E) hG hε hX).1
  have hlim : ∀ φ : ℂ → ℝ, Continuous φ → (∀ w, |φ w| ≤ ‖w‖) →
      IntegrableOn (fun z => φ (jetStress G ε X z (u z) (P z))) (ball 0 r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r, φ (jetStress G ε X z (v n z) (fderiv ℝ (v n) z)))
        atTop (𝓝 (∫ z in ball (0 : ℂ) r, φ (jetStress G ε X z (u z) (P z)))) := by
    intro φ hφc hφ
    refine h.tendsto_integral (F := fun j => φ (jetStress G ε X j.1 j.2.1 j.2.2.1))
      (hφc.comp hSc) fun K hK => ?_
    obtain ⟨C, -, hC⟩ := exists_stress_bound hG hK r hε hε2 hX
    exact ⟨C, fun z hz x hx p q => (hφ _).trans (hC z hz x hx p 0 q).1⟩
  obtain ⟨hre, hretend⟩ := hlim re continuous_re abs_re_le_norm
  obtain ⟨him, -⟩ := hlim im continuous_im abs_im_le_norm
  have hi : IntegrableOn (fun z => jetStress G ε X z (u z) (P z)) (ball 0 r) :=
    ((hre.ofReal).add (him.ofReal.const_mul I)).congr
      (ae_of_all _ fun z => by simp [mul_comm I])
  have hn : ∀ n, IntegrableOn (fun z => jetStress G ε X z (v n z) (fderiv ℝ (v n) z))
      (ball 0 r) := fun n =>
    (((hSc.comp (continuous_jet (h.contDiff n))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  have hset : ∀ (a : ℂ → E) (b : ℂ → ℂ →L[ℝ] E),
      ∫ z, jetStress G ε X z (a z) (b z) = ∫ z in ball (0 : ℂ) r, jetStress G ε X z (a z) (b z) :=
    fun a b => (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have h0 : X z = 0 ∧ fderiv ℝ X z = 0 :=
        ⟨image_eq_zero_of_notMem_tsupport fun hs => hz (hXr hs),
          fderiv_of_notMem_tsupport ℝ fun hs => hz (hXr hs)⟩
      simp [jetStress, wirtinger, wirtingerBar, h0.1, h0.2]).symm
  simp only [hset]
  rw [← reCLM_apply (∫ z in ball (0 : ℂ) r, jetStress G ε X z (u z) (P z)),
    ← ContinuousLinearMap.integral_comp_comm reCLM hi]
  simp only [← reCLM_apply, ← ContinuousLinearMap.integral_comp_comm reCLM (hn _)]
  simpa using hretend

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A pair of fields in `Lp` is in `Lp`. -/
theorem memLp_pair {α V W : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {μ : Measure α} {q : ENNReal} {f : α → V} {g : α → W}
    (hf : MemLp f q μ) (hg : MemLp g q μ) : MemLp (fun a => (f a, g a)) q μ := by
  refine (hf.norm.add hg.norm).of_le (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    (ae_of_all _ fun a => ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity), Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- An integral of a continuous density in the values of maps near the limit, in two first
derivatives near the limit and in the second derivative tends to that of the limit. -/
theorem IsJetLimit.tendsto_integral_pair (h : IsJetLimit r v u P H)
    {F : ℂ × E × ((ℂ →L[ℝ] E) × (ℂ →L[ℝ] E)) × (ℂ →L[ℝ] ℂ →L[ℝ] E) → ℝ} (hF : Continuous F)
    {w : ℕ → ℂ → E} {T : ℕ → ℂ → ℂ →L[ℝ] E}
    (hw : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), Tendsto (fun n => w n z) atTop (𝓝 (u z)))
    (hwm : ∀ n, AEStronglyMeasurable (w n) (volume.restrict (ball 0 r))) {C : ℝ}
    (hb : ∀ n, ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), ∀ p q,
      |F (z, w n z, p, q)| ≤ C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2))
    (hT : ∀ n, MemLp (T n) 4 (volume.restrict (ball 0 r)))
    (hTl : Tendsto (fun n => eLpNorm (T n - P) 4 (volume.restrict (ball (0 : ℂ) r))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in ball (0 : ℂ) r,
        F (z, w n z, (T n z, fderiv ℝ (v n) z), fderiv ℝ (fderiv ℝ (v n)) z)) atTop
      (𝓝 (∫ z in ball (0 : ℂ) r, F (z, u z, (P z, P z), H z))) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h1 : ∀ n, ContDiff ℝ ∞ (fderiv ℝ (v n)) := fun n => (h.contDiff n).fderiv_right (by simp)
  have hm4 : ∀ n, MemLp (fderiv ℝ (v n)) 4 (volume.restrict (ball (0 : ℂ) r)) := fun n =>
    memLp_ball_of_continuous (h1 n).continuous _ r
  have hm2 : ∀ n, MemLp (fderiv ℝ (fderiv ℝ (v n))) 2 (volume.restrict (ball (0 : ℂ) r)) :=
    fun n => memLp_ball_of_continuous ((h1 n).continuous_fderiv (by simp)) _ r
  have hpl : Tendsto (fun n => eLpNorm ((fun z => (T n z, fderiv ℝ (v n) z)) - fun z => (P z, P z))
      4 (volume.restrict (ball (0 : ℂ) r))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hTl.add h.tendsto_fst) (fun n => zero_le) fun n => ?_
    rw [← eLpNorm_norm (T n - P), ← eLpNorm_norm (fderiv ℝ (v n) - P)]
    refine (eLpNorm_mono_real (g := fun z => ‖(T n - P) z‖ + ‖(fderiv ℝ (v n) - P) z‖)
      fun z => ?_).trans (eLpNorm_add_le ((hT n).sub h.memLp_fst).norm.aestronglyMeasurable
        ((hm4 n).sub h.memLp_fst).norm.aestronglyMeasurable (by norm_num))
    simp only [Pi.sub_apply, Prod.mk_sub_mk, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine (tendsto_integral_of_growth (F := fun z x p q => F (z, x, p, q)) (C := C) hw
    (memLp_pair h.memLp_fst h.memLp_fst) (fun n => memLp_pair (hT n) (hm4 n)) hpl h.memLp_snd hm2
    h.tendsto_snd (fun n => hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk
      ((hwm n).prodMk (((hT n).aestronglyMeasurable.prodMk (hm4 n).aestronglyMeasurable).prodMk
        (hm2 n).aestronglyMeasurable))))
    (ae_of_all _ fun z => (hF.comp (continuous_const.prodMk continuous_id)).continuousAt)
    fun n => ?_).2
  filter_upwards [hb n] with z hz
  exact hz _ _

/-- The variations of the limit and of the maps along the derivative of the maps tend to the same
limit. -/
theorem IsJetLimit.tendsto_variationAlong (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hum : AEStronglyMeasurable u (volume.restrict (ball 0 r))) {X : ℂ → ℂ}
    (hX : ContDiff ℝ ∞ X) :
    ∃ l : ℝ,
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r, jetVariationAlong G ε X z (u z) (P z)
        (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r, jetVariationAlong G ε X z (v n z)
        (fderiv ℝ (v n) z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) atTop (𝓝 l) := by
  obtain ⟨K, hK, hvK, huK⟩ := h.exists_mem
  obtain ⟨C, -, hC⟩ := exists_stress_bound hG hK r hε hε2 hX
  have hVc := (continuous_stress hG hε hX).2
  refine ⟨∫ z in ball (0 : ℂ) r, jetVariationAlong G ε X z (u z) (P z) (P z) (H z), ?_, ?_⟩
  · refine h.tendsto_integral_pair (w := fun _ => u) (T := fun _ => P) (C := C) hVc
      (ae_of_all _ fun z => tendsto_const_nhds) (fun _ => hum) (fun n => ?_)
      (fun _ => h.memLp_fst) (by simp)
    filter_upwards [ae_restrict_mem measurableSet_ball, huK] with z hz hzK p q
    exact (hC z hz _ hzK _ _ _).2
  · refine h.tendsto_integral_pair (w := v) (T := fun n => fderiv ℝ (v n)) (C := C) hVc
      h.ae_tendsto (fun n => (h.contDiff n).continuous.aestronglyMeasurable) (fun n => ?_)
      (fun n => memLp_ball_of_continuous ((h.contDiff n).continuous_fderiv (by simp)) _ r)
      h.tendsto_fst
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz p q
    exact (hC z hz _ (hvK n z hz) _ _ _).2

/-- **The weak stress equation at a limit.**  It holds against tests with support in the disc. -/
theorem IsJetLimit.stress_equation (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hum : AEStronglyMeasurable u (volume.restrict (ball 0 r)))
    (hcrit : ∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (u z) (derivPair (P z)) (ξ z)
        (derivPair (fderiv ℝ ξ z)) = 0)
    {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXr : tsupport X ⊆ ball 0 r) :
    ∫ z, jetStress G ε X z (u z) (P z) = 0 := by
  suffices key : ∀ Y : ℂ → ℂ, ContDiff ℝ ∞ Y → HasCompactSupport Y → tsupport Y ⊆ ball 0 r →
      (∫ z, jetStress G ε Y z (u z) (P z)).re = 0 by
    have h1 := key X hX hXc hXr
    have h2 := key (fun z => I * X z) (contDiff_const.mul hX) hXc.mul_left
      (tsupport_mul_subset_right.trans hXr)
    have hmul : ∀ z, wirtinger (fun w => I * X w) z = I * wirtinger X z ∧
        wirtingerBar (fun w => I * X w) z = I * wirtingerBar X z := fun z => by
      refine eq_wirtinger_of_fderiv_apply fun w => ?_
      rw [show fderiv ℝ (fun w => I * X w) z = I • fderiv ℝ X z from
        fderiv_const_mul (hX.differentiable (by simp) z) I, smul_apply, smul_eq_mul,
        fderiv_apply_eq]
      ring
    have e : (fun z => jetStress G ε (fun w => I * X w) z (u z) (P z)) =
        fun z => I * jetStress G ε X z (u z) (P z) :=
      funext fun z => by simp only [jetStress, (hmul z).1, (hmul z).2]; ring
    rw [e, integral_const_mul] at h2
    exact Complex.ext h1 (by simpa using h2)
  intro Y hY hYc hYr
  obtain ⟨l, hlimA, hlimB⟩ := h.tendsto_variationAlong hG hε hε2 hum hY
  have hlimS := h.tendsto_stress hG hε hε2 hY hYr
  have hG1 : ContDiff ℝ 1 G := (contDiffOn_univ.1 hG.contDiffOn).of_le (by simp)
  have h1 : ∀ n, ContDiff ℝ ∞ (fderiv ℝ (v n)) := fun n => (h.contDiff n).fderiv_right (by simp)
  have hξd : ∀ n z, fderiv ℝ (fun w => fderiv ℝ (v n) w (Y w)) z =
      (fderiv ℝ (v n) z).comp (fderiv ℝ Y z) + (fderiv ℝ (fderiv ℝ (v n)) z).flip (Y z) :=
    fun n z => (((h1 n).differentiable (by simp) z).hasFDerivAt.clm_apply
      (hY.differentiable (by simp) z).hasFDerivAt).fderiv
  have hV0 : ∀ z x p q Q, z ∉ ball (0 : ℂ) r → jetVariationAlong G ε Y z x p q Q = 0 :=
    fun z x p q Q hz => by
      have h0 : Y z = 0 ∧ fderiv ℝ Y z = 0 :=
        ⟨image_eq_zero_of_notMem_tsupport fun hs => hz (hYr hs),
          fderiv_of_notMem_tsupport ℝ fun hs => hz (hYr hs)⟩
      simp [jetVariationAlong, variation, pairForm, derivPair, h0.1, h0.2]
  -- the limit has no variation along the derivatives of the maps
  have hzero : ∀ n, ∫ z in ball (0 : ℂ) r, jetVariationAlong G ε Y z (u z) (P z)
      (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) = 0 := fun n => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hV0 z _ _ _ _ hz]
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans
      (hcrit (fun w => fderiv ℝ (v n) w (Y w)) ((h1 n).clm_apply hY) ?_)
    · simp only [jetVariationAlong, hξd]
    · exact hYc.mono fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact fun h0 => hw (by simp [h0])
  simp only [hzero] at hlimA
  -- the variation of a smooth map along its derivative is the stress integral
  have heq : ∀ n, ∫ z in ball (0 : ℂ) r, jetVariationAlong G ε Y z (v n z) (fderiv ℝ (v n) z)
      (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) =
        2 * (∫ z, jetStress G ε Y z (v n z) (fderiv ℝ (v n) z)).re := fun n => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hV0 z _ _ _ _ hz]
    simp only [jetVariationAlong, ← hξd]
    rw [← perturbedVariation_eq_integral fun z => hG.symm _,
      perturbedVariation_fderiv_apply hG.symm (apply_self_nonneg_of_isMetricOn hG) hG1
        ((h.contDiff n).of_le (WithTop.coe_le_coe.2 le_top)) (by linarith : (1 : ℝ) + ε ≠ 0) (hY.of_le (by simp)) hYc]
    simp only [jetStress, (jetStress_eq ε (v n) _).1, (jetStress_eq ε (v n) _).2]
  simp only [heq] at hlimB
  have h2 := tendsto_nhds_unique (hlimS.const_mul 2) hlimB
  have h3 := tendsto_nhds_unique tendsto_const_nhds hlimA
  linarith

omit [FiniteDimensional ℝ E] in
/-- The truncated Hopf density is at most the energy density. -/
theorem norm_jetTruncHopf_le (hG : IsMetricOn G univ) {L : ℝ} (hL : 0 < L) (z : ℂ) (x : E)
    (p : ℂ →L[ℝ] E) : ‖jetTruncHopf G L z x p‖ ≤ roundDensity z * jetEnergy G z x p := by
  have he := IsMetricOn.jetEnergy_nonneg hG z x p
  rw [jetTruncHopf, norm_smul, Real.norm_of_nonneg (div_nonneg hL.le (by linarith))]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by linarith)).2 (by linarith))).trans
    (norm_jetHopf_le hG.symm (apply_self_nonneg_of_isMetricOn hG x))

omit [FiniteDimensional ℝ E] in
/-- The truncated Hopf density is continuous in the jet. -/
theorem continuous_jetTruncHopf (hG : IsMetricOn G univ) {L : ℝ} (hL : 0 < L) {Y : Type*}
    [TopologicalSpace Y] {z : Y → ℂ} {x : Y → E} {p : Y → ℂ →L[ℝ] E} (hz : Continuous z)
    (hx : Continuous x) (hp : Continuous p) :
    Continuous fun j => jetTruncHopf G L (z j) (x j) (p j) := by
  obtain ⟨hec, hΦc, -⟩ := continuous_jetHopf_terms hG (ε := 0) le_rfl hz hx hp
  exact (continuous_const.div (continuous_const.add hec) fun j =>
    (add_pos_of_pos_of_nonneg hL (IsMetricOn.jetEnergy_nonneg hG _ _ _)).ne').smul hΦc

/-- The truncated Hopf densities of the maps tend in mean to that of the limit. -/
theorem IsJetLimit.tendsto_truncHopf (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ) {L : ℝ}
    (hL : 0 < L) (hum : AEStronglyMeasurable u (volume.restrict (ball (0 : ℂ) r))) :
    IntegrableOn (fun z => jetTruncHopf G L z (u z) (P z)) (ball 0 r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r, ‖jetTruncHopf G L z (u z) (P z) -
        jetTruncHopf G L z (v n z) (fderiv ℝ (v n) z)‖) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨K, hK, hvK, huK⟩ := h.exists_mem
  obtain ⟨C, hC0, hC⟩ := exists_weight_bound hG hK r
  have hTc := continuous_jetTruncHopf hG hL
    (z := fun j : ℂ × E × (ℂ →L[ℝ] E) => j.1) continuous_fst continuous_snd.fst continuous_snd.snd
  have hT_le := norm_jetTruncHopf_le hG hL
  have h1 : ∀ n, ContDiff ℝ ∞ (fderiv ℝ (v n)) := fun n => (h.contDiff n).fderiv_right (by simp)
  have hm4 : ∀ n, MemLp (fderiv ℝ (v n)) 4 (volume.restrict (ball (0 : ℂ) r)) := fun n =>
    memLp_ball_of_continuous (h1 n).continuous _ r
  have hm2 : ∀ n, MemLp (fderiv ℝ (fderiv ℝ (v n))) 2 (volume.restrict (ball (0 : ℂ) r)) :=
    fun n => memLp_ball_of_continuous ((h1 n).continuous_fderiv (by simp)) _ r
  have hjm : AEStronglyMeasurable (fun z => (z, u z, P z)) (volume.restrict (ball (0 : ℂ) r)) :=
    aestronglyMeasurable_id.prodMk (hum.prodMk h.memLp_fst.aestronglyMeasurable)
  have hTm := hTc.comp_aestronglyMeasurable hjm
  have hTn : ∀ n, AEStronglyMeasurable (fun z => (z, v n z, fderiv ℝ (v n) z))
      (volume.restrict (ball (0 : ℂ) r)) := fun n => aestronglyMeasurable_id.prodMk
    ((h.contDiff n).continuous.aestronglyMeasurable.prodMk (hm4 n).aestronglyMeasurable)
  have hTnm := fun n => hTc.comp_aestronglyMeasurable (hTn n)
  simp only [Function.comp_def] at hTm hTnm
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' ((h.tendsto_integral
      (F := fun j => roundDensity j.1 * jetEnergy G j.1 j.2.1 j.2.2.1)
      ((continuous_roundDensity.comp continuous_fst).mul (continuous_jetHopf_terms hG (ε := 0)
        le_rfl continuous_fst continuous_snd.fst continuous_snd.snd.fst).1) fun K' hK' => ?_).1)
      hTm (ae_of_all _ fun z => hT_le z (u z) (P z))
    obtain ⟨C', -, hC'⟩ := exists_term_bound hG hK' r
    exact ⟨C', fun z hz x hx p q => (hC' z hz x hx p q).2.2.1⟩
  let F : ℂ → E × E → (ℂ →L[ℝ] E) × (ℂ →L[ℝ] E) → (ℂ →L[ℝ] ℂ →L[ℝ] E) → ℝ := fun z x p _ =>
    ‖jetTruncHopf G L z x.1 p.1 - jetTruncHopf G L z x.2 p.2‖
  have hFc : ∀ z : ℂ, Continuous fun j : (E × E) × ((ℂ →L[ℝ] E) × (ℂ →L[ℝ] E)) ×
      (ℂ →L[ℝ] ℂ →L[ℝ] E) => F z j.1 j.2.1 j.2.2 := fun z =>
    ((continuous_jetTruncHopf hG hL continuous_const continuous_fst.fst continuous_snd.fst.fst).sub
      (continuous_jetTruncHopf hG hL continuous_const continuous_fst.snd
        continuous_snd.fst.snd)).norm
  have hlim := (tendsto_integral_of_growth (μ := volume.restrict (ball (0 : ℂ) r)) (F := F)
    (C := 2 * C) (x := fun n z => (u z, v n z)) (x₀ := fun z => (u z, u z))
    (p := fun n z => (P z, fderiv ℝ (v n) z)) (p₀ := fun z => (P z, P z))
    (h.ae_tendsto.mono fun z hz => tendsto_const_nhds.prodMk_nhds hz)
    (memLp_pair h.memLp_fst h.memLp_fst) (fun n => memLp_pair h.memLp_fst (hm4 n)) ?_ h.memLp_snd
    hm2 h.tendsto_snd
    (fun n => ((hTm.sub (hTnm n)).norm : _))
    (ae_of_all _ fun z => (hFc z).continuousAt) fun n => ?_).2
  · simpa [F] using hlim
  · refine Tendsto.congr (fun n => ?_) h.tendsto_fst
    exact eLpNorm_congr_norm_ae (ae_of_all _ fun z => by simp [Prod.norm_def])
  · filter_upwards [ae_restrict_mem measurableSet_ball, huK] with z hz hzK
    simp only [F, abs_norm]
    refine (norm_sub_le _ _).trans ((add_le_add ((hT_le z (u z) (P z)).trans (hC z hz _ hzK _).1)
      ((hT_le z (v n z) (fderiv ℝ (v n) z)).trans (hC z hz _ (hvK n z hz) _).1)).trans ?_)
    set m := ‖(P z, fderiv ℝ (v n) z)‖
    have hsq : ∀ w : ℂ →L[ℝ] E, ‖w‖ ≤ m → C * ‖w‖ ^ 2 ≤ C * (1 + m ^ 4) := fun w hw => by
      gcongr
      nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2, sq_nonneg (m ^ 2 - 1)]
    linarith [hsq _ (norm_fst_le (P z, fderiv ℝ (v n) z)),
      hsq _ (norm_snd_le (P z, fderiv ℝ (v n) z)),
      mul_nonneg hC0 (sq_nonneg ‖fderiv ℝ (fderiv ℝ (v n)) z‖)]

/-- The derivative of the truncated Hopf density of a smooth map is at most twice the weighted
tension and defects and `28 L` times the energy. -/
theorem norm_fderiv_truncHopf_le (hG : IsMetricOn G univ) {w : ℂ → E} (hw : ContDiff ℝ ∞ w)
    {k δ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    ContDiff ℝ 1 (fun z => jetTruncHopf G L z (w z) (fderiv ℝ w z)) ∧
      ∀ z, ‖fderiv ℝ (fun z => jetTruncHopf G L z (w z) (fderiv ℝ w z)) z‖ ≤
        2 * ((jetEnergy G z (w z) (fderiv ℝ w z) + δ) ^ (k - 1) *
            ((tensionSq G (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z) +
              defectSq G z (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z)) / roundDensity z)) +
          28 * L * (roundDensity z * jetEnergy G z (w z) (fderiv ℝ w z)) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.2 le_top)
  have hG1 : ContDiff ℝ 1 G := (contDiffOn_univ.1 hG.contDiffOn).of_le (by simp)
  have hd : ∀ a : ℂ, ContDiff ℝ 1 fun z => fderiv ℝ w z a := fun a =>
    (hw2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpair : ∀ a b : ℂ, ContDiff ℝ 1 fun z => G (w z) (fderiv ℝ w z a) (fderiv ℝ w z b) :=
    fun a b => ((hG1.comp (hw.of_le (by simp))).clm_apply (hd a)).clm_apply (hd b)
  have hne : ∀ z, L + roundEnergyDensity G w z ≠ 0 := fun z => by
    have := IsMetricOn.jetEnergy_nonneg hG z (w z) (fderiv ℝ w z)
    rw [jetEnergy_eq] at this
    linarith
  refine ⟨(contDiff_const.div (contDiff_const.add (contDiff_roundEnergyDensity hG1 hw2)) hne).smul
    (equivRealProdCLM.symm.contDiff.comp
      ((((hpair 1 1).sub (hpair I I)).div_const 2).prodMk (hpair 1 I).neg)), fun z => ?_⟩
  obtain ⟨D, hD, hDa⟩ := hasFDerivAt_jetTruncHopf hG (mem_univ _) hw.contDiffAt (L := L)
    (by linarith) (z := z)
  rw [hD.fderiv]
  have hH : ∀ a b, fderiv ℝ (fderiv ℝ w) z a b = fderiv ℝ (fderiv ℝ w) z b a :=
    fun a b => (hw2.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have hb := fun a (ha : a = 1 ∨ a = I) => norm_jetTruncHopfDeriv_le (z := z)
    (P := fderiv ℝ w z) hG.symm (apply_self_nonneg_of_isMetricOn hG (w z)) hH hk₀ hk₁ hδ₀ hδ₁ hL ha
  simp only [← hDa] at hb
  have hop : ‖D‖ ≤ ‖D 1‖ + ‖D I‖ := by
    refine D.opNorm_le_bound (by positivity) fun a => ?_
    conv_lhs => rw [show a = a.re • (1 : ℂ) + a.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul, mul_comm ‖D 1‖, mul_comm ‖D I‖]
    gcongr
    · exact abs_re_le_norm a
    · exact abs_im_le_norm a
  linarith [hb 1 (Or.inl rfl), hb I (Or.inr rfl)]

/-- **The modulus of the truncated Hopf density at a limit.** -/
theorem IsJetLimit.integral_truncHopf_sub_translate_le (h : IsJetLimit 2 v u P H)
    (hG : IsMetricOn G univ) {k δ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {L : ℝ} (hL : 1 ≤ L) (hum : AEStronglyMeasurable u (volume.restrict (ball (0 : ℂ) 2)))
    {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∫ z in closedBall (0 : ℂ) 1,
        ‖jetTruncHopf G L z (u z) (P z) - jetTruncHopf G L (z - y) (u (z - y)) (P (z - y))‖ ≤
      ‖y‖ * (2 * (∫ z in ball (0 : ℂ) 2, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          ((tensionSq G (u z) (P z) (H z) + defectSq G z (u z) (P z) (H z)) / roundDensity z)) +
        28 * L * ∫ z in ball (0 : ℂ) 2, roundDensity z * jetEnergy G z (u z) (P z)) := by
  have hae : closedBall (0 : ℂ) 2 =ᵐ[volume] ball 0 2 :=
    (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]) measurableSet_ball.nullMeasurableSet
      measure_closedBall_lt_top.ne).symm
  obtain ⟨hTi, hL1⟩ := h.tendsto_truncHopf hG (by linarith : 0 < L) hum
  obtain ⟨-, ⟨-, hqlim⟩, -⟩ := h.tendsto_bochner hG hk₁ hδ₀
  have helim : Tendsto (fun n => ∫ z in ball (0 : ℂ) 2,
      roundDensity z * jetEnergy G z (v n z) (fderiv ℝ (v n) z)) atTop
      (𝓝 (∫ z in ball (0 : ℂ) 2, roundDensity z * jetEnergy G z (u z) (P z))) := by
    refine (h.tendsto_integral (F := fun j => roundDensity j.1 * jetEnergy G j.1 j.2.1 j.2.2.1)
      ((continuous_roundDensity.comp continuous_fst).mul (continuous_jetHopf_terms hG (ε := 0)
        le_rfl continuous_fst continuous_snd.fst continuous_snd.snd.fst).1) fun K' hK' => ?_).2
    obtain ⟨C', -, hC'⟩ := exists_term_bound hG hK' 2
    exact ⟨C', fun z hz x hx p q => (hC' z hz x hx p q).2.2.1⟩
  have hi : ∀ {f : ℂ → ℝ}, Continuous f → IntegrableOn f (ball (0 : ℂ) 2) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall
  have hder : ∀ n, ∫ z in closedBall (0 : ℂ) 1,
      ‖jetTruncHopf G L z (v n z) (fderiv ℝ (v n) z) -
        jetTruncHopf G L (z - y) (v n (z - y)) (fderiv ℝ (v n) (z - y))‖ ≤ ‖y‖ *
      (2 * (∫ z in ball (0 : ℂ) 2, (jetEnergy G z (v n z) (fderiv ℝ (v n) z) + δ) ^ (k - 1) *
          ((tensionSq G (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) +
            defectSq G z (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) /
              roundDensity z)) +
        28 * L * ∫ z in ball (0 : ℂ) 2,
          roundDensity z * jetEnergy G z (v n z) (fderiv ℝ (v n) z)) := fun n => by
    obtain ⟨hTs, hbound⟩ := norm_fderiv_truncHopf_le hG (h.contDiff n) hk₀ hk₁ hδ₀ hδ₁ hL
    refine (setIntegral_norm_sub_translate_le hTs hy).trans ?_
    gcongr
    rw [setIntegral_congr_set hae]
    have hjc := continuous_jet (h.contDiff n)
    have hw : Continuous fun z => (jetEnergy G z (v n z) (fderiv ℝ (v n) z) + δ) ^ (k - 1) *
        ((tensionSq G (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) +
          defectSq G z (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) /
            roundDensity z) := continuous_iff_continuousAt.2 fun z =>
      (ContinuousAt.comp (continuousAt_jetWeight hG (mem_univ _) hδ₀ _) hjc.continuousAt).mul
        (((ContinuousAt.comp (continuousAt_tensionSq_defectSq hG (mem_univ _)).1
          hjc.continuousAt).add (ContinuousAt.comp
            (continuousAt_tensionSq_defectSq hG (mem_univ _)).2 hjc.continuousAt)).div
          continuous_roundDensity.continuousAt (roundDensity_pos z).ne')
    have he : Continuous fun z => roundDensity z * jetEnergy G z (v n z) (fderiv ℝ (v n) z) :=
      continuous_roundDensity.mul (continuous_jetHopf_terms hG (ε := 0) le_rfl continuous_id
        (h.contDiff n).continuous ((h.contDiff n).continuous_fderiv (by simp))).1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hw).const_mul 2)
      ((hi he).const_mul (28 * L))]
    exact setIntegral_mono (hi (hTs.continuous_fderiv one_ne_zero).norm)
      (((hi hw).const_mul 2).add ((hi he).const_mul _)) hbound
  refine le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds ?_ (fun n => modulus_of_near
    (F := fun z => jetTruncHopf G L z (u z) (P z)) (hTi.congr_set_ae hae)
    (((norm_fderiv_truncHopf_le hG (h.contDiff n) hk₀ hk₁ hδ₀ hδ₁
      hL).1.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (setIntegral_congr_set hae).le hy (hder n))
  simpa using (hL1.const_mul 2).add
    (((hqlim.const_mul 2).add (helim.const_mul (28 * L))).const_mul ‖y‖)

end Riemannian.Width
