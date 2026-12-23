/-
Growth of the Bochner terms and their limits along approximating maps.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerSphere
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm
import Canon.Lemmas.Riemannian.Surgery.Width.JetLimit

/-!
# The Bochner terms along maps converging with two derivatives

With values in a compact set, the Bochner terms of a two-jet are bounded by `1 + |P|⁴ + |H|²`,
`P` and `H` the first and second derivative.  So their integrals over a disc pass to the limit of
smooth maps whose derivatives converge in `L⁴` and whose second derivatives converge in `L²`.

## Main definitions

* `Riemannian.Width.IsJetLimit`: this kind of convergence on a disc.

## Main results

* `Riemannian.Width.exists_jet_bound`: the bounds.
* `Riemannian.Width.IsJetLimit.tendsto_integral`: the limit of such integrals.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The derivative of the logarithm of the round density is at most twice the length. -/
theorem abs_roundLogDeriv_le (z w : ℂ) : |roundLogDeriv z w| ≤ 2 * ‖w‖ := by
  have hd : 0 < 1 + normSq z := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg z)
  have hip : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    have h := abs_re_le_norm (z * (starRingEnd ℂ) w)
    simpa [Complex.mul_re] using h
  rw [roundLogDeriv, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    show |(-4 : ℝ)| = 4 by norm_num, normSq_eq_norm_sq]
  nlinarith [mul_nonneg (norm_nonneg w) (sq_nonneg (‖z‖ - 1))]

omit [FiniteDimensional ℝ E] in
/-- On a compact set of values the metric, the connection and the derivative of the connection
are bounded. -/
theorem exists_connection_bound [FiniteDimensional ℝ E] (hG : IsMetricOn G univ) {K : Set E}
    (hK : IsCompact K) :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ K, ‖G x‖ ≤ C ∧ ‖christoffelCLM G x‖ ≤ C ∧
      ‖fderiv ℝ (christoffelCLM G) x‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_le hK (f := G)
    (fun x _ => (hG.contDiffAt (mem_univ x)).continuousAt.continuousWithinAt)
  obtain ⟨B, hB0, hB⟩ := exists_forall_norm_le hK (f := christoffelCLM G)
    (hG.contDiffOn_christoffelCLM.continuousOn.mono (subset_univ K))
  obtain ⟨D, hD0, hD⟩ := exists_forall_norm_le hK (f := fderiv ℝ (christoffelCLM G))
    ((hG.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hG.isOpen (by simp)).mono
      (subset_univ K))
  exact ⟨1 + A + B + D, by linarith, fun x hx =>
    ⟨(hA x hx).trans (by linarith), (hB x hx).trans (by linarith), (hD x hx).trans (by linarith)⟩⟩

/-- The tension and the defects are bounded by the derivatives. -/
theorem norm_defects_le {x : E} {C : ℝ} (hC : 0 ≤ C) (hΓ : ‖christoffelCLM G x‖ ≤ C) (z : ℂ)
    (P : ℂ →L[ℝ] E) (H : ℂ →L[ℝ] ℂ →L[ℝ] E) :
    ‖jetTension G x P H‖ ≤ 2 * (‖H‖ + C * ‖P‖ ^ 2) + 4 * ‖P‖ ∧
      ‖defectFst G z x P H‖ ≤ 2 * (‖H‖ + C * ‖P‖ ^ 2) + 4 * ‖P‖ ∧
      ‖defectSnd G z x P H‖ ≤ 2 * (‖H‖ + C * ‖P‖ ^ 2) + 4 * ‖P‖ := by
  have hh : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖jetHessian G x P H a b‖ ≤ ‖H‖ + C * ‖P‖ ^ 2 := by
    intro a b ha hb'
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa [ha, hb'] using H.le_opNorm₂ a b
    · refine ((christoffelCLM G x).le_opNorm₂ (P a) (P b)).trans ?_
      calc ‖christoffelCLM G x‖ * ‖P a‖ * ‖P b‖ ≤ C * ‖P‖ * ‖P‖ := by
            gcongr
            · simpa [ha] using P.le_opNorm a
            · simpa [hb'] using P.le_opNorm b
        _ = _ := by ring
  have hs : ∀ w v : ℂ, ‖w‖ = 1 → ‖v‖ = 1 → ‖roundLogDeriv z w • P v‖ ≤ 2 * ‖P‖ := by
    intro w v hw hv
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    · simpa [hw] using abs_roundLogDeriv_le z w
    · simpa [hv] using P.le_opNorm v
  have h11 := hh 1 1 (by simp) (by simp)
  have hII := hh I I (by simp) (by simp)
  have h1I := hh 1 I (by simp) (by simp)
  have hP := norm_nonneg P
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    linarith
  · refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (jetHessian G x P H 1 1 - jetHessian G x P H I I)
      (roundLogDeriv z 1 • P 1), norm_sub_le (jetHessian G x P H 1 1) (jetHessian G x P H I I),
      hs 1 1 (by simp) (by simp), hs I I (by simp) (by simp)]
  · refine (norm_sub_le _ _).trans ?_
    have h2 : ‖(2 : ℝ) • jetHessian G x P H 1 I‖ ≤ 2 * (‖H‖ + C * ‖P‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
    linarith [norm_sub_le ((2 : ℝ) • jetHessian G x P H 1 I) (roundLogDeriv z 1 • P I),
      hs 1 I (by simp) (by simp), hs I 1 (by simp) (by simp)]

/-- The curvature term is bounded by the fourth power of the derivative. -/
theorem abs_jetCurvature_le (hG : IsMetricOn G univ) {x : E} {C : ℝ} (hC : 1 ≤ C)
    (hg : ‖G x‖ ≤ C) (hΓ : ‖christoffelCLM G x‖ ≤ C)
    (hDΓ : ‖fderiv ℝ (christoffelCLM G) x‖ ≤ C) (P : ℂ →L[ℝ] E) :
    |jetCurvature G x P| ≤ 4 * C ^ 3 * ‖P‖ ^ 4 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hD3 : ∀ a b c : E, ‖fderiv ℝ (christoffelCLM G) x a b c‖ ≤ C * ‖a‖ * ‖b‖ * ‖c‖ :=
    fun a b c => ((fderiv ℝ (christoffelCLM G) x a).le_opNorm₂ b c).trans (by
      gcongr
      exact ((fderiv ℝ (christoffelCLM G) x).le_opNorm a).trans (by gcongr))
  have hΓ2 : ∀ a b : E, ‖christoffelCLM G x a b‖ ≤ C * ‖a‖ * ‖b‖ := fun a b =>
    ((christoffelCLM G x).le_opNorm₂ a b).trans (by gcongr)
  have hΓ3 : ∀ a b c : E,
      ‖christoffelCLM G x a (christoffelCLM G x b c)‖ ≤ C ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c =>
    calc _ ≤ C * ‖a‖ * ‖christoffelCLM G x b c‖ := hΓ2 _ _
      _ ≤ C * ‖a‖ * (C * ‖b‖ * ‖c‖) := by gcongr; exact hΓ2 b c
      _ = _ := by ring
  have hR : ‖curvature G x (P 1) (P I) (P I)‖ ≤ 4 * C ^ 2 * ‖P 1‖ * ‖P I‖ ^ 2 := by
    rw [hG.curvature_eq (mem_univ x)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hD3 _ _ _) (hD3 _ _ _))) (hΓ3 _ _ _))) (hΓ3 _ _ _)).trans ?_
    have : C * (‖P 1‖ * ‖P I‖ ^ 2) ≤ C ^ 2 * (‖P 1‖ * ‖P I‖ ^ 2) := by
      gcongr; exact le_self_pow₀ hC two_ne_zero
    linarith
  refine (abs_apply_le_norm_mul (G x) hg _ _).trans ?_
  rw [← mul_assoc]
  calc C * ‖curvature G x (P 1) (P I) (P I)‖ * ‖P 1‖
      ≤ C * (4 * C ^ 2 * ‖P 1‖ * ‖P I‖ ^ 2) * ‖P 1‖ := by gcongr
    _ = 4 * C ^ 3 * ‖P 1‖ ^ 2 * ‖P I‖ ^ 2 := by ring
    _ ≤ 4 * C ^ 3 * ‖P‖ ^ 2 * ‖P‖ ^ 2 := by
        gcongr
        · simpa using P.le_opNorm 1
        · simpa using P.le_opNorm I
    _ = _ := by ring

/-- **The growth of the Bochner terms.** -/
theorem exists_jet_bound (hG : IsMetricOn G univ) {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ (z : ℂ) (P : ℂ →L[ℝ] E) (H : ℂ →L[ℝ] ℂ →L[ℝ] E),
      roundDensity z * jetEnergy G z x P ≤ C * ‖P‖ ^ 2 ∧ |jetCurvature G x P| ≤ C * ‖P‖ ^ 4 ∧
      tensionSq G x P H ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) ∧
      defectSq G z x P H ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_connection_bound hG hK
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨96 * C ^ 3, by positivity, fun x hx z P H => ?_⟩
  obtain ⟨hg, hΓ, hDΓ⟩ := hb x hx
  have hGv : ∀ v, G x v v ≤ C * ‖v‖ ^ 2 := fun v =>
    (le_abs_self _).trans ((abs_apply_le_norm_mul (G x) hg v v).trans_eq (by ring))
  obtain ⟨hτ, hα, hβ⟩ := norm_defects_le (P := P) (H := H) hC0 hΓ z
  have hdiag : ∀ w : E, ‖w‖ ≤ 2 * (‖H‖ + C * ‖P‖ ^ 2) + 4 * ‖P‖ →
      G x w w ≤ 48 * C ^ 3 * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) := fun w hw => by
    refine (hGv w).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      hC0).trans ?_)
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have e : (2 * (‖H‖ + C * ‖P‖ ^ 2) + 4 * ‖P‖) ^ 2 ≤
        48 * C ^ 2 * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) := by
      nlinarith [sq_nonneg (2 * (‖H‖ + C * ‖P‖ ^ 2) - 4 * ‖P‖), sq_nonneg (‖H‖ - C * ‖P‖ ^ 2),
        sq_nonneg (‖P‖ ^ 2 - 1), mul_le_mul_of_nonneg_right hC2 (sq_nonneg ‖H‖),
        mul_le_mul_of_nonneg_right hC2 (sq_nonneg (‖P‖ ^ 2)), pow_nonneg (norm_nonneg P) 4,
        sq_nonneg ‖H‖]
    calc _ ≤ C * (48 * C ^ 2 * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2)) := mul_le_mul_of_nonneg_left e hC0
      _ = _ := by ring
  have hCC : C ≤ 96 * C ^ 3 := by nlinarith [le_self_pow₀ hC (three_ne_zero)]
  refine ⟨?_, (abs_jetCurvature_le hG hC hg hΓ hDΓ P).trans (by gcongr; norm_num), ?_, ?_⟩
  · have hr := (roundDensity_pos z).ne'
    rw [show roundDensity z * jetEnergy G z x P = (G x (P 1) (P 1) + G x (P I) (P I)) / 2 by
      rw [jetEnergy]; field_simp]
    have h : ∀ a : ℂ, ‖a‖ = 1 → G x (P a) (P a) ≤ 96 * C ^ 3 * ‖P‖ ^ 2 := fun a ha => by
      refine (hGv _).trans ?_
      gcongr
      simpa [ha] using P.le_opNorm a
    linarith [h 1 (by simp), h I (by simp)]
  · refine (hdiag _ hτ).trans ?_
    gcongr
    norm_num
  · exact (add_le_add (hdiag _ hα) (hdiag _ hβ)).trans_eq (by ring)

/-- On the disc of radius `r` the smooth maps `v n` tend to the two-jet `(u, P, H)`: the values
almost everywhere and within a compact set, the derivatives in `L⁴`, the second ones in `L²`. -/
structure IsJetLimit (r : ℝ) (v : ℕ → ℂ → E) (u : ℂ → E) (P : ℂ → ℂ →L[ℝ] E)
    (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E) : Prop where
  /-- The maps are smooth. -/
  contDiff : ∀ n, ContDiff ℝ ∞ (v n)
  /-- The values lie in a compact set. -/
  exists_isCompact : ∃ K : Set E, IsCompact K ∧ ∀ n, ∀ z ∈ ball (0 : ℂ) r, v n z ∈ K
  /-- The maps tend almost everywhere. -/
  ae_tendsto : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), Tendsto (fun n => v n z) atTop (𝓝 (u z))
  /-- The first derivative is in `L⁴`. -/
  memLp_fst : MemLp P 4 (volume.restrict (ball (0 : ℂ) r))
  /-- The second derivative is in `L²`. -/
  memLp_snd : MemLp H 2 (volume.restrict (ball (0 : ℂ) r))
  /-- The derivatives tend in `L⁴`. -/
  tendsto_fst : Tendsto (fun n => eLpNorm (fderiv ℝ (v n) - P) 4 (volume.restrict (ball (0 : ℂ) r)))
    atTop (𝓝 0)
  /-- The second derivatives tend in `L²`. -/
  tendsto_snd : Tendsto (fun n => eLpNorm (fderiv ℝ (fderiv ℝ (v n)) - H) 2
    (volume.restrict (ball (0 : ℂ) r))) atTop (𝓝 0)

variable {r : ℝ} {v : ℕ → ℂ → E} {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
  {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- A continuous field on the plane is in every `Lp` of a disc. -/
theorem memLp_ball_of_continuous {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : Continuous f) (p : ℝ≥0∞) (r : ℝ) [SecondCountableTopologyEither ℂ F] :
    MemLp f p (volume.restrict (ball (0 : ℂ) r)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hB z (ball_subset_closedBall hz)

/-- A continuous quantity of growth `1 + |P|⁴ + |H|²` is integrable at the limit, and its
integrals tend. -/
theorem IsJetLimit.tendsto_integral (h : IsJetLimit r v u P H)
    {F : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) → ℝ} (hF : Continuous F)
    (hb : ∀ K : Set E, IsCompact K → ∃ C, ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ p q,
      |F (z, x, p, q)| ≤ C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2)) :
    IntegrableOn (fun z => F (z, u z, P z, H z)) (ball (0 : ℂ) r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r,
          F (z, v n z, fderiv ℝ (v n) z, fderiv ℝ (fderiv ℝ (v n)) z))
        atTop (𝓝 (∫ z in ball (0 : ℂ) r, F (z, u z, P z, H z))) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨K, hK, hvK⟩ := h.exists_isCompact
  obtain ⟨C, hC⟩ := hb K hK
  have h1 : ∀ n, ContDiff ℝ ∞ (fderiv ℝ (v n)) := fun n => (h.contDiff n).fderiv_right (by simp)
  refine tendsto_integral_of_growth
    (F := fun z x p q => F (z, x, p, q)) (C := C) h.ae_tendsto h.memLp_fst
    (fun n => memLp_ball_of_continuous (h1 n).continuous _ r) h.tendsto_fst h.memLp_snd
    (fun n => memLp_ball_of_continuous ((h1 n).continuous_fderiv (by simp)) _ r) h.tendsto_snd
    (fun n => (hF.comp (continuous_jet (h.contDiff n))).aestronglyMeasurable)
    (ae_of_all _ fun z => (hF.comp (continuous_const.prodMk continuous_id)).continuousAt)
    fun n => ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hC z hz _ (hvK n z hz) _ _

end Riemannian.Width

end
