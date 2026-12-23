/-
Exact fields that change in time, stopped at late times.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyField
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Stopped fields

A moving field tends to fields at both ends, exponentially. If it is replaced by these at late
times, its large multiples are perturbations of the monopole equations that are constant there.

## Main definition

* `SeibergWitten.HeegaardPlug.stoppedField`: the moving field, stopped after a time.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.exists_norm_sub_le`: the moving field near its ends.
* `SeibergWitten.HeegaardPlug.IsMovingField.eventually_mul_norm_sub_le`: near the moving field.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_isPerturbation`: large multiples of it.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The moving field `F`, stopped after the time `R`: there it becomes `G'`, and before `-R` it is
`G`. -/
def stoppedField (F : ℝ → ExactField o) (G G' : ExactField o) (R t : ℝ) (x : M) : Fin 3 → ℝ :=
  (F t).field x + Real.smoothTransition (-t - R) • (G.field x - (F t).field x) +
    Real.smoothTransition (t - R) • (G'.field x - (F t).field x)

variable [T2Space M] [CompactSpace M]

/-- The multiples of an exact field are tame perturbations. -/
theorem isTame_smul [MeasurableSpace M] [BorelSpace M] {E G : ExactField o}
    (h : E.frame = G.frame) (u : (y : M) → TangentSpace (𝓡 3) y) (r : ℝ) :
    IsTame G.isFrame u fun _ => (r • E.field, 0) := by
  have h1 : exactPerturbation G.isFrame (formField G.frame E.form) = fun _ => (E.field, 0) := by
    refine funext fun _ => Prod.ext (funext fun x => funext fun k => ?_) rfl
    exact frameCurl_eq_of_extDeriv_apply E.isSmoothForm (h ▸ E.extDeriv_apply) k x
  have h2 := (isTame_exactPerturbation (he := G.isFrame) (u := u)
    (contMDiff_formField G.isFrame E.isSmoothForm)).smul r
  have h3 : (r • fun _ : MonopoleFloer.Field M => ((E.field, 0) : MonopoleFloer.Field M)) =
      fun _ => (r • E.field, 0) := funext fun _ => Prod.ext rfl (smul_zero r)
  rwa [h1, h3] at h2

variable {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}

/-- **A moving field** tends to its ends exponentially. -/
theorem IsMovingField.exists_norm_sub_le (h : IsMovingField F A G G') : ∃ C δ : ℝ, 0 < δ ∧
    ∀ t, 0 ≤ t → ∀ x, ‖G.field x - (F (-t)).field x‖ ≤ C * Real.exp (-(δ * t)) ∧
      ‖G'.field x - (F t).field x‖ ≤ C * Real.exp (-(δ * t)) := by
  obtain ⟨hs, hl⟩ := h.isSteady
  obtain ⟨δ, hδ, h1⟩ := hs.exists_velocity
  obtain ⟨C, hC⟩ := h1 []
  have hd (x : M) : Differentiable ℝ fun t => (F t).field x := fun t =>
    (differentiableAt_and_mdifferentiableAt (hs.contMDiff.mdifferentiableAt (x := (t, x))
      (by simp))).1
  have hC' (t : ℝ) (x : M) : ‖deriv (fun t => (F t).field x) t‖ ≤ C * Real.exp (-(δ * |t|)) := by
    simpa only [pathDerivs, pathDeriv_unit_zero] using hC (t, x) trivial
  refine ⟨C / δ, δ, hδ, fun t ht x => ⟨?_, ?_⟩⟩
  · refine norm_le_of_norm_deriv_le_exp (f := fun t => G.field x - (F (-t)).field x) hδ
      (((hd x).comp differentiable_neg).const_sub _) (fun t ht => ?_) ?_ ht
    · rw [deriv_const_sub, norm_neg, deriv_comp_neg (f := fun t => (F t).field x), norm_neg]
      simpa only [abs_neg, abs_of_nonneg ht] using hC' (-t) x
    · simpa using ((hl x).1.comp tendsto_neg_atTop_atBot).const_sub (G.field x)
  · refine norm_le_of_norm_deriv_le_exp (f := fun t => G'.field x - (F t).field x) hδ
      ((hd x).const_sub _) (fun t ht => ?_) ?_ ht
    · rw [deriv_const_sub, norm_neg]
      simpa only [abs_of_nonneg ht] using hC' t x
    · simpa using (hl x).2.const_sub (G'.field x)

/-- The square of the logarithm is between the logarithm and all powers. -/
private theorem eventually_sq_log_le {τ δ : ℝ} (C : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∀ᶠ ρ : ℝ in atTop, Real.log (ρ ^ 2) ^ 2 + 1 ≤ ρ ^ τ ∧
      ρ ^ 2 * (C * Real.exp (-(δ * Real.log (ρ ^ 2) ^ 2))) ≤ ρ⁻¹ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hτ).bound (c := 1 / 8) (by norm_num),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop 2, eventually_ge_atTop (max 1 C),
    Real.tendsto_log_atTop.eventually_ge_atTop δ⁻¹] with ρ h1 h2 h3 h4
  have hρ : 0 < ρ := zero_lt_one.trans_le ((le_max_left _ _).trans h3)
  have h5 : Real.log (ρ ^ 2) = 2 * Real.log ρ := by simp
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _)] at h1
  refine ⟨by rw [h5]; linarith, ?_⟩
  have h6 : Real.exp (-(δ * Real.log (ρ ^ 2) ^ 2)) ≤ (ρ ^ 4)⁻¹ := by
    rw [← Real.exp_log (pow_pos hρ 4), ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, h5,
      Real.log_pow]
    have h7 : 1 ≤ δ * Real.log ρ := by
      rwa [inv_eq_one_div, div_le_iff₀' hδ] at h4
    have h8 := mul_le_mul_of_nonneg_right h7 ((inv_nonneg.2 hδ.le).trans h4)
    push_cast
    linarith
  calc _ ≤ ρ ^ 2 * (ρ * (ρ ^ 4)⁻¹) := by
        gcongr
        exact (le_max_right _ _).trans h3
    _ = _ := by field_simp

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A function with bounded derivatives, times a slow function of the time. -/
private theorem exists_norm_pathDeriv_smul_le {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {g : ℝ → M → Fin 3 → ℝ} (hg : HasBoundedDerivs e g) : ∃ K, ∀ c : ℝ → ℝ, Differentiable ℝ c →
      (∀ t, |c t| ≤ 1 ∧ |deriv c t| ≤ 2) → ∀ t x, ‖c t • g t x‖ ≤ K ∧
        ∀ i, ‖pathDeriv e (fun t x => c t • g t x) t x (unit i)‖ ≤ K := by
  obtain ⟨C, hC⟩ := hg.exists_norm_le []
  choose D hD using fun i => hg.exists_norm_le [i]
  refine ⟨2 * |C| + ∑ i, |D i|, fun c hc hc1 t x => ?_⟩
  have h1 : ‖g t x‖ ≤ |C| := (hC t x).trans (le_abs_self C)
  have h2 (i : Fin 4) : ‖pathDeriv e g t x (unit i)‖ ≤ ∑ i, |D i| :=
    ((hD i t x).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |D i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have h3 (i : Fin 4) : |pathDeriv e (fun t (_ : M) => c t) t x (unit i)| ≤ 2 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [pathDeriv_unit_zero] using (hc1 t).2
    · simp [pathDeriv_unit_succ, FrameHodge.frameDeriv_constant]
  refine ⟨?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    nlinarith [(hc1 t).1, norm_nonneg (g t x), (norm_nonneg _).trans (h2 0)]
  · rw [pathDeriv_smul (c := fun t _ => c t) (hc.mdifferentiable.comp mdifferentiable_fst _)
      (hg.contMDiff.mdifferentiableAt (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 := mul_le_mul (h3 i) h1 (norm_nonneg _) zero_le_two
    have h5 := mul_le_mul (hc1 t).1 (h2 i) (norm_nonneg _) zero_le_one
    linarith

/-- The switches are slow. -/
private theorem switch_le (R : ℝ) :
    (Differentiable ℝ (fun t => Real.smoothTransition (-t - R)) ∧
      ∀ t, |Real.smoothTransition (-t - R)| ≤ 1 ∧
        |deriv (fun t => Real.smoothTransition (-t - R)) t| ≤ 2) ∧
    (Differentiable ℝ (fun t => Real.smoothTransition (t - R)) ∧
      ∀ t, |Real.smoothTransition (t - R)| ≤ 1 ∧
        |deriv (fun t => Real.smoothTransition (t - R)) t| ≤ 2) := by
  have h0 : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have h1 (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have h2 (t : ℝ) : |deriv Real.smoothTransition t| ≤ 2 := by
    rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact Real.deriv_smoothTransition_le_two t
  have h3 : Differentiable ℝ fun t => Real.smoothTransition (t - R) :=
    h0.comp (differentiable_id.sub_const R)
  refine ⟨⟨h3.comp differentiable_neg, fun t => ⟨h1 _, ?_⟩⟩, h3, fun t => ⟨h1 _, ?_⟩⟩
  · rw [deriv_comp_neg (f := fun t => Real.smoothTransition (t - R)), abs_neg,
      deriv_comp_sub_const]
    exact h2 _
  · rw [deriv_comp_sub_const]
    exact h2 _

omit [T2Space M] [CompactSpace M] in
/-- A stopped field is near the moving field, if it is stopped late. -/
private theorem norm_stoppedField_sub_le {C δ R : ℝ} (hδ : 0 < δ) (h : ∀ t, 0 ≤ t → ∀ x,
    ‖G.field x - (F (-t)).field x‖ ≤ C * Real.exp (-(δ * t)) ∧
      ‖G'.field x - (F t).field x‖ ≤ C * Real.exp (-(δ * t))) (hR : 0 ≤ R) (t : ℝ) (x : M) :
    ‖stoppedField F G G' R t x - (F t).field x‖ ≤ 2 * C * Real.exp (-(δ * R)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 le_rfl x).1
  have h1 {s : ℝ} {a : Fin 3 → ℝ} (ha : 0 ≤ s → ‖a‖ ≤ C * Real.exp (-(δ * s))) :
      ‖Real.smoothTransition (s - R) • a‖ ≤ C * Real.exp (-(δ * R)) := by
    rcases le_total s R with hs | hs
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs), zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((ha (hR.trans hs)).trans ?_)
      gcongr
  rw [stoppedField, add_assoc, add_sub_cancel_left]
  have h2 := h1 fun ht => (neg_neg t ▸ (h (-t) ht x).1 :)
  linarith [norm_add_le (Real.smoothTransition (-t - R) • (G.field x - (F t).field x))
    (Real.smoothTransition (t - R) • (G'.field x - (F t).field x)), h1 fun ht => (h t ht x).2]

/-- **A stopped field** is near the moving field, also if both are multiplied by `r`. -/
theorem IsMovingField.eventually_mul_norm_sub_le (hF : IsMovingField F A G G') : ∀ᶠ r : ℝ in atTop,
    ∀ t x, r * ‖stoppedField F G G' (Real.log r ^ 2) t x - (F t).field x‖ ≤ 1 := by
  obtain ⟨C, δ, hδ, h1⟩ := hF.exists_norm_sub_le
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_sq_log_le (2 * C) one_pos hδ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1, eventually_ge_atTop 0] with r h2 h3 h4 t x
  rw [Real.sq_sqrt h4] at h2
  exact (mul_le_mul_of_nonneg_left (norm_stoppedField_sub_le hδ h1 (sq_nonneg _) t x) h4).trans
    (h2.2.trans (inv_le_one_of_one_le₀ h3))

omit [T2Space M] [CompactSpace M] in
/-- A stopped field at late times. -/
theorem stoppedField_of_le {R t : ℝ} (hR : 0 ≤ R) (ht : R + 1 ≤ t) :
    stoppedField F G G' R (-t) = G.field ∧ stoppedField F G G' R t = G'.field := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;> rw [stoppedField]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp

/-- Stopped fields are smooth, with bounds that do not depend on the time after which they stop. -/
private theorem exists_norm_stoppedField_le (hF : IsMovingField F A G G') : ∃ K : ℝ, ∀ R,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × M => stoppedField F G G' R p.1 p.2) ∧
    ∀ t x, ‖stoppedField F G G' R t x‖ ≤ K ∧
      ∀ i, ‖pathDeriv G.frame (stoppedField F G G' R) t x (unit i)‖ ≤ K := by
  have he := G.isFrame
  have hs := hF.isSteady.1
  have hG := ((IsSteady.const he G.contMDiff).sub he hs).toHasBoundedDerivs
  have hG' := ((IsSteady.const he G'.contMDiff).sub he hs).toHasBoundedDerivs
  obtain ⟨K₀, hK₀⟩ := exists_norm_pathDeriv_smul_le hs.toHasBoundedDerivs
  obtain ⟨K₁, hK₁⟩ := exists_norm_pathDeriv_smul_le hG
  obtain ⟨K₂, hK₂⟩ := exists_norm_pathDeriv_smul_le hG'
  have h0 := hK₀ (fun _ => 1) (differentiable_const 1) fun t => by simp
  simp only [one_smul] at h0
  refine ⟨K₀ + K₁ + K₂, fun R => ?_⟩
  obtain ⟨⟨hc, hc1⟩, hc', hc1'⟩ := switch_le R
  have h1 := hK₁ _ hc hc1
  have h2 := hK₂ _ hc' hc1'
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M =>
      Real.smoothTransition (-p.1 - R) • (G.field p.2 - (F p.1).field p.2) :=
    ((Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)).contMDiff.comp
      contMDiff_fst).smul hG.contMDiff
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M =>
      Real.smoothTransition (p.1 - R) • (G'.field p.2 - (F p.1).field p.2) :=
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp
      contMDiff_fst).smul hG'.contMDiff
  have h5 := hs.contMDiff.add h3
  refine ⟨h5.add h4, fun t x => ⟨?_, fun i => ?_⟩⟩
  · exact norm_add₃_le.trans (add_le_add (add_le_add (h0 t x).1 (h1 t x).1) (h2 t x).1)
  · have h6 : pathDeriv G.frame (stoppedField F G G' R) t x (unit i) = _ :=
      pathDeriv_add (h5.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp)) _
    rw [h6, pathDeriv_add (hs.contMDiff.mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp))]
    exact norm_add₃_le.trans (add_le_add (add_le_add ((h0 t x).2 i) ((h1 t x).2 i)) ((h2 t x).2 i))

variable [MeasurableSpace M] [BorelSpace M] {u : (y : M) → TangentSpace (𝓡 3) y} {J : Type*}

/-- **A stopped field** gives perturbations that are constant at late times. -/
theorem IsMovingField.exists_isPerturbation (hF : IsMovingField F A G G')
    {N : StillSet G.isFrame u J} {v : ℝ → M → Fin 3 → ℝ} {μ : ℝ → M → ℝ}
    (hv : ∀ t, ∀ x ∉ interior N.carrier, (F t).field x = μ t x • v t x)
    (hN : ∀ t, ∀ x ∈ N.domain, (F t).field x = N.field x) : ∃ K : ℝ, ∀ τ : ℝ, 0 < τ →
    ∀ᶠ ρ : ℝ in atTop, let w (t : ℝ) (x : M) : Fin 3 → ℝ :=
        ρ ^ 2 • stoppedField F G G' (Real.log (ρ ^ 2) ^ 2) t x
      N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) ∧
      (∀ s ∈ ({-1, 1} : Set ℝ), IsTame G.isFrame u (fun _ => (w (s * ρ ^ τ), 0)) ∧
        ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ)) ∧
      ∀ t x, ‖w t x‖ ≤ K * ρ ^ 2 ∧ ∀ i, ‖pathDeriv G.frame w t x (unit i)‖ ≤ K * ρ ^ 2 := by
  obtain ⟨C, δ, hδ, h1⟩ := hF.exists_norm_sub_le
  obtain ⟨K, hK⟩ := exists_norm_stoppedField_le hF
  refine ⟨K, fun τ hτ => ?_⟩
  filter_upwards [eventually_sq_log_le (2 * C) hτ hδ] with ρ h2
  obtain ⟨R, hR⟩ : ∃ R, R = Real.log (ρ ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hR] at h2 ⊢
  have hR0 : 0 ≤ R := hR ▸ sq_nonneg _
  intro w
  have h3 (t : ℝ) (x : M) : ‖w t x - ρ ^ 2 • (F t).field x‖ ≤ ρ⁻¹ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg ρ)]
    exact (mul_le_mul_of_nonneg_left (norm_stoppedField_sub_le hδ h1 hR0 t x)
      (sq_nonneg ρ)).trans h2.2
  obtain ⟨hK1, hK2⟩ := hK R
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => w p.1 p.2 :=
    (ρ ^ 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hK1
  have h4 (t : ℝ) (ht : ρ ^ τ ≤ t) : w (-t) = ρ ^ 2 • G.field ∧ w t = ρ ^ 2 • G'.field :=
    have h := stoppedField_of_le (F := F) (G := G) (G' := G') hR0 (h2.1.trans ht)
    ⟨congrArg (ρ ^ 2 • ·) h.1, congrArg (ρ ^ 2 • ·) h.2⟩
  refine ⟨⟨hw.continuous, fun t x hx => ?_, fun t x hx => ?_⟩, hw, ?_, fun t x => ⟨?_, fun i => ?_⟩⟩
  · simpa [hv t x hx, smul_smul] using h3 t x
  · simpa [hN t x hx] using h3 t x
  · rintro s (rfl | rfl)
    · simp only [neg_one_mul, (h4 _ le_rfl).1]
      exact ⟨isTame_smul rfl u _, fun t ht => (h4 t ht).1⟩
    · simp only [one_mul, (h4 _ le_rfl).2]
      exact ⟨isTame_smul hF.frame_end_eq u _, fun t ht => (h4 t ht).2⟩
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ρ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK2 t x).1 (sq_nonneg ρ)
  · have h5 := pathDeriv_comp (e := G.frame) (hK1.mdifferentiableAt (x := (t, x)) (by simp))
      (ρ ^ 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).differentiableAt (unit i)
    rw [ContinuousLinearMap.fderiv] at h5
    have h6 : pathDeriv G.frame w t x (unit i) = _ := h5
    rw [h6, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg ρ),
      mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK2 t x).2 i) (sq_nonneg ρ)

end SeibergWitten.HeegaardPlug
