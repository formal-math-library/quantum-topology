/-
The numbers of zeros of nearby spinors on a disc.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.Virtual.Winding

/-!
# Zeros of nearby spinors

The part `α` of a path of spinors is a section of a complex line bundle. If the parts `α` of two
paths are near each other along the boundary of a disc, compared with their lengths, then they have
the same number of zeros on the disc. If `α` is near `ζ ^ m` times a section without zeros there,
then this number is `m`.

## Main results

* `SeibergWitten.LargeField.IsWindingForm.integral_discDensity_eq`
* `SeibergWitten.LargeField.IsWindingForm.integral_discDensity_eq_natCast`
* `SeibergWitten.LargeField.IsWindingForm.hasWinding`
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

/-- A logarithm of a function with values near one is periodic if the function is. -/
private theorem eq_of_norm_exp_sub_one_lt {φ : ℝ → ℂ} (hφ : Continuous φ)
    (h : ∀ t, ‖exp (φ t) - 1‖ < 1) {a b : ℝ} (hab : exp (φ a) = exp (φ b)) : φ a = φ b := by
  have h1 (t : ℝ) : exp (φ t) ∈ slitPlane := by
    simpa using mem_slitPlane_of_norm_lt_one (h t)
  have h2 := Virtual.eq_of_exp_eq_one (g := fun t => φ t - log (exp (φ t)))
    (hφ.sub (hφ.cexp.clog h1)) (fun t => by
      rw [exp_sub, exp_log (exp_ne_zero _), div_self (exp_ne_zero _)]) a b
  rwa [hab, sub_left_inj] at h2

/-- A smooth map of the plane to a neighbourhood of the closed disc which is the identity near the
disc. -/
private theorem exists_eventually_eq {V : Set ℂ} (hV : IsOpen V) (hVb : closedBall 0 1 ⊆ V) :
    ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ (∀ ζ, m ζ ∈ V) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ᶠ ζ' in 𝓝 ζ, m ζ' = ζ' := by
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hV hVb
  rw [thickening_closedBall hδ zero_le_one] at hδV
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 2, δ + 1, by positivity, by linarith⟩
  refine ⟨fun ζ => χ ζ • ζ, χ.contDiff.smul contDiff_id, fun ζ => hδV (mem_ball_zero_iff.2 ?_),
    fun ζ hζ => ?_⟩
  · beta_reduce
    by_cases hζ : ζ ∈ ball (0 : ℂ) (δ + 1)
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_ball_zero_iff.1 hζ)
    · have h3 : χ ζ = 0 := by
        rw [← Function.notMem_support, χ.support_eq]
        exact hζ
      rw [h3, zero_smul, norm_zero]
      positivity
  · filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hζ :
      ζ ∈ ball (0 : ℂ) (1 + δ / 2))] with ζ hζ
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hζ), one_smul]

/-- The quotient of two nearby spinors of type `α` is near one. -/
private theorem norm_exp_sub_one_lt {v n : Fin 3 → ℝ} {q α α' : ℍ[ℝ]} {a a' : ℂ} (hn : n ⬝ᵥ n = 1)
    (hq : ‖q‖ = 1 ∧ imQ v * q = q * imQ n) (hα : imQ v * α = α * imQ n)
    (hα' : imQ v * α' = α' * imQ n) (h : ‖α' - α‖ < ‖α‖) (ha : spinorInner n α q = exp a)
    (ha' : spinorInner n α' q = exp a') : ‖exp (a' - a) - 1‖ < 1 := by
  rw [spinorInner_eq_spinorQuotient] at ha ha'
  have h1 := (spinorQuotient_add n q (α' - α) α).symm
  rw [sub_add_cancel, ha, ha', ← eq_sub_iff_add_eq] at h1
  rwa [exp_sub, div_sub_one (exp_ne_zero _), norm_div, div_lt_one (norm_pos_iff.2 (exp_ne_zero _)),
    ← h1, ← ha, norm_spinorQuotient hn hq.2 (by rw [mul_sub, sub_mul, hα, hα']) hq.1,
    norm_spinorQuotient hn hq.2 hα hq.1]

/-- Scalars go out of the product of spinors. -/
private theorem spinorInner_spinorSMul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (c : ℂ) (φ q : ℍ[ℝ]) :
    spinorInner n (spinorSMul n c φ) q = c * spinorInner n φ q := by
  have h1 : spinorSMul n c φ = c.re • φ + (-c.im) • (φ * imQ n) := by
    rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, neg_smul, sub_eq_add_neg]
  simp only [spinorInner_eq_spinorQuotient]
  rw [h1, spinorQuotient_add, spinorQuotient_smul, spinorQuotient_smul, spinorQuotient_mul_imQ hn]
  conv_rhs => rw [← re_add_im c]
  push_cast
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v v' : Y → Fin 3 → ℝ}
  {z z' : ℝ → MonopoleFloer.Field Y}
  {τ τ' : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Nearby spinors** have the same number of zeros on a disc. -/
theorem IsWindingForm.integral_discDensity_eq
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hdir' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u'))
    (hn' : ∀ y, direction he' u' y ⬝ᵥ direction he' u' y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v')
    (hz : MonopoleFloer.IsSmoothFamily z) (hz' : MonopoleFloer.IsSmoothFamily z')
    (hτ : IsWindingForm he u v z τ) (hτ' : IsWindingForm he' u' v' z' τ') {E : ℂ → Y} {V : Set ℂ}
    (hV : IsOpen V) (hVb : closedBall 0 1 ⊆ V) (hE : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ E V)
    (h1 : ∀ ζ ∈ V, v (E ζ) ⬝ᵥ v (E ζ) = 1 ∧ v' (E ζ) = v (E ζ) ∧
      direction he' u' (E ζ) = direction he u (E ζ)) {s s' : ℝ}
    (h2 : ∀ ζ, ‖ζ‖ = 1 → 3 / 4 ≤ ‖alphaPath he u v z s (E ζ)‖ ^ 2 ∧
      3 / 4 ≤ ‖alphaPath he' u' v' z' s' (E ζ)‖ ^ 2 ∧
        ‖alphaPath he' u' v' z' s' (E ζ) - alphaPath he u v z s (E ζ)‖ <
          ‖alphaPath he u v z s (E ζ)‖) :
    ∫ ζ in ball 0 1, discDensity τ' (fun ζ => (s', E ζ)) ζ =
      ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E ζ)) ζ := by
  -- a disc that is defined on the whole plane
  obtain ⟨m, hm, hmV, hm1⟩ := exists_eventually_eq hV hVb
  have hE' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun ζ => E (m ζ) := fun ζ =>
    (hE.contMDiffAt (hV.mem_nhds (hmV ζ))).comp ζ hm.contMDiff.contMDiffAt
  have hD (s : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun ζ => (s, E (m ζ)) :=
    contMDiff_const.prodMk hE'
  have hcongr (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ) :
      ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E ζ)) ζ =
        ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E (m ζ))) ζ :=
    setIntegral_congr_fun measurableSet_ball fun ζ hζ => discDensity_congr
      ((hm1 ζ (ball_subset_closedBall hζ)).mono fun _ hζ =>
        congrArg (fun x => (s, E x)) hζ.symm)
  -- a unit section and the logarithms of the coordinates
  obtain ⟨q, hq, hq1⟩ := exists_section_of_disc (v := fun ζ => v (E (m ζ)))
    (n := fun ζ => direction he u (E (m ζ))) (hv.comp hE').contDiff (hdir.comp hE').contDiff
    (fun ζ => (h1 _ (hmV ζ)).1) (fun ζ => hn _) 2
  have h3 (ζ : ℂ) (hζ : ‖ζ‖ = 1) : m ζ = ζ := (hm1 ζ (mem_closedBall_zero_iff.2 hζ.le)).self_of_nhds
  have hb2 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨ψ, hψ, h4, h5⟩ := hτ.discDensity_eq hdir hn hv hz (hD s) isOpen_ball hq
    (fun ζ _ => (h1 _ (hmV ζ)).1) hq1 (fun ζ hζ => by
      rw [h3 ζ hζ]
      exact not_lt.2 (h2 ζ hζ).1) hb2
  obtain ⟨ψ', hψ', h4', h5'⟩ := hτ'.discDensity_eq hdir' hn' hv' hz' (hD s') isOpen_ball
    hq (fun ζ _ => by rw [(h1 _ (hmV ζ)).2.1, (h1 _ (hmV ζ)).1]) (fun ζ hζ => by
      rw [(h1 _ (hmV ζ)).2.1, (h1 _ (hmV ζ)).2.2]
      exact hq1 ζ hζ) (fun ζ hζ => by
        rw [h3 ζ hζ]
        exact not_lt.2 (h2 ζ hζ).2.1) hb2
  have h6 (θ : ℝ) : ‖exp (ψ' θ - ψ θ) - 1‖ < 1 := by
    have hθ : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
    have h8 := h4 θ
    have h9 := h4' θ
    generalize exp (θ * I) = x at hθ h8 h9
    obtain ⟨hv1, hvv, hnn⟩ := h1 _ (hmV x)
    have hq2 := hq1 _ (hb2 (mem_closedBall_zero_iff.2 hθ.le))
    rw [h3 _ hθ] at h8 h9 hv1 hvv hnn hq2
    rw [hnn] at h9
    refine norm_exp_sub_one_lt (hn _) hq2 (imQ_mul_alphaPart hv1 (hn _)) ?_ (h2 _ hθ).2.2 h8 h9
    rw [alphaPath, hvv, hnn]
    exact imQ_mul_alphaPart hv1 (hn _)
  have h7 := eq_of_norm_exp_sub_one_lt (φ := fun θ => ψ' θ - ψ θ) (hψ'.sub hψ) h6
    (a := 2 * Real.pi) (b := 0) (by
    rw [exp_sub, exp_sub, ← h4, ← h4, ← h4', ← h4']
    simp)
  rw [hcongr, hcongr]
  have h8 : ψ' (2 * Real.pi) - ψ' 0 = ψ (2 * Real.pi) - ψ 0 := by
    linear_combination h7
  rw [h5, h5'] at h8
  exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero h8

/-- **The number of zeros** on a disc, from the phase on the boundary. -/
theorem IsWindingForm.integral_discDensity_eq_natCast
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hz : MonopoleFloer.IsSmoothFamily z) (hτ : IsWindingForm he u v z τ) {E : ℂ → Y} {V : Set ℂ}
    (hV : IsOpen V) (hVb : closedBall 0 1 ⊆ V) (hE : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ E V)
    (hv1 : ∀ ζ ∈ V, v (E ζ) ⬝ᵥ v (E ζ) = 1) {f : ℂ → ℍ[ℝ]} (hf : ContinuousOn f (closedBall 0 1))
    (hf0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0 ∧
      imQ (v (E ζ)) * f ζ = f ζ * imQ (direction he u (E ζ))) {s : ℝ} {m : ℕ}
    (h : ∀ ζ, ‖ζ‖ = 1 → 3 / 4 ≤ ‖alphaPath he u v z s (E ζ)‖ ^ 2 ∧
      ‖alphaPath he u v z s (E ζ) - spinorSMul (direction he u (E ζ)) (ζ ^ m) (f ζ)‖ <
        ‖alphaPath he u v z s (E ζ)‖) :
    ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E ζ)) ζ = m := by
  -- a disc that is defined on the whole plane, and a unit section
  obtain ⟨p, hp, hpV, hp1⟩ := exists_eventually_eq hV hVb
  have hE' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun ζ => E (p ζ) := fun ζ =>
    (hE.contMDiffAt (hV.mem_nhds (hpV ζ))).comp ζ hp.contMDiff.contMDiffAt
  obtain ⟨q, hq, hq1⟩ := exists_section_of_disc (v := fun ζ => v (E (p ζ)))
    (n := fun ζ => direction he u (E (p ζ))) (hv.comp hE').contDiff (hdir.comp hE').contDiff
    (fun ζ => hv1 _ (hpV ζ)) (fun ζ => hn _) 2
  have h3 (ζ : ℂ) (hζ : ζ ∈ closedBall 0 1) : p ζ = ζ := (hp1 ζ hζ).self_of_nhds
  have hb2 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨ψ, hψ, h4, h5⟩ := hτ.discDensity_eq hdir hn hv hz (D := fun ζ => (s, E (p ζ)))
    (contMDiff_const.prodMk hE') isOpen_ball hq (fun ζ _ => hv1 _ (hpV ζ)) hq1 (fun ζ hζ => by
      rw [h3 ζ (mem_closedBall_zero_iff.2 hζ.le)]
      exact not_lt.2 (h ζ hζ).1) hb2
  -- the coordinate of `f` has a logarithm along the boundary
  have hq2 (ζ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
      ‖q ζ‖ = 1 ∧ imQ (v (E ζ)) * q ζ = q ζ * imQ (direction he u (E ζ)) := by
    simpa only [h3 ζ hζ] using hq1 ζ (hb2 hζ)
  let F (ζ : ℂ) : ℂ := spinorQuotient (direction he u (E ζ)) (q ζ) (f ζ)
  have hF : ContinuousOn F (closedBall 0 1) := by
    have h6 := hq.continuousOn.mono hb2
    have h7 : ContinuousOn (fun ζ => imQ (direction he u (E ζ))) (closedBall 0 1) :=
      (imQCLM.continuous.comp hdir.continuous).comp_continuousOn (hE.continuousOn.mono hVb)
    exact equivRealProdCLM.symm.continuous.comp_continuousOn
      ((h6.inner hf).prodMk ((h6.mul h7).inner hf).neg)
  have hF0 (ζ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) : F ζ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_spinorQuotient (hn _) (hq2 ζ hζ).2 (hf0 ζ hζ).2 (hq2 ζ hζ).1]
    exact norm_ne_zero_iff.2 (hf0 ζ hζ).1
  obtain ⟨φ, hφ, h6, h7⟩ : Virtual.WindsAlong F (fun θ : ℝ => exp (θ * I)) 0 := by
    have h8 (x : unitInterval × ℝ) : (x.1 : ℂ) * exp (x.2 * I) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg x.1.2.1]
      exact x.1.2.2
    have h9 := Virtual.WindsAlong.of_homotopy (f := F)
      (m := fun x : unitInterval × ℝ => (x.1 : ℂ) * exp (x.2 * I)) (k := 0)
      (hF.comp_continuous (by fun_prop) h8) (fun x => hF0 _ (h8 x)) (by simp)
      ⟨fun _ => log (F 0), continuous_const, fun _ => by
        simp [exp_log (hF0 0 (mem_closedBall_self zero_le_one))], by simp⟩
    simpa using h9
  have h8 := eq_of_norm_exp_sub_one_lt (φ := fun θ => m * (θ * I) + φ θ - ψ θ) (by fun_prop)
    (fun θ => ?_) (a := 2 * Real.pi) (b := 0) ?_
  · rw [setIntegral_congr_fun measurableSet_ball fun ζ hζ => discDensity_congr
      ((hp1 ζ (ball_subset_closedBall hζ)).mono fun _ hζ => congrArg (fun x => (s, E x)) hζ.symm)]
    have h9 : 2 * Real.pi * I * ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E (p ζ))) ζ =
        2 * Real.pi * I * m := by
      rw [← h5]
      push_cast at h7 h8
      linear_combination h7 - h8
    exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero h9
  · have hθ : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
    have h9 := h4 θ
    have h10 : spinorInner (direction he u (E (exp (θ * I)))) (spinorSMul
        (direction he u (E (exp (θ * I)))) (exp (θ * I) ^ m) (f (exp (θ * I)))) (q (exp (θ * I))) =
          exp (m * (θ * I) + φ θ) := by
      rw [spinorInner_spinorSMul (hn _), spinorInner_eq_spinorQuotient, exp_add, exp_nat_mul]
      exact congrArg _ (h6 θ)
    generalize exp (θ * I) = x at hθ h9 h10
    have hx := mem_closedBall_zero_iff.2 hθ.le
    rw [h3 x hx] at h9
    refine norm_exp_sub_one_lt (hn _) (hq2 x hx) (imQ_mul_alphaPart (hv1 x (hVb hx)) (hn _)) ?_
      (norm_sub_rev (alphaPath he u v z s (E x)) _ ▸ (h x hθ).2) h9 h10
    rw [spinorSMul, ← mul_assoc, (hf0 x hx).2]
    simp only [mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      Quaternion.mul_coe_eq_smul]
  · rw [exp_sub, exp_sub, exp_add, exp_add, ← h4, ← h4, ← h6, ← h6, exp_nat_mul, exp_nat_mul]
    simp

/-- **The winding number** of the part `α` along the boundary of a disc is the integral of the
two-form of its zeros. -/
theorem IsWindingForm.hasWinding (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hz : MonopoleFloer.IsSmoothFamily z) (hτ : IsWindingForm he u v z τ) {E : ℂ → Y} {V : Set ℂ}
    (hV : IsOpen V) (hVb : closedBall 0 1 ⊆ V) (hE : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ E V)
    (hv1 : ∀ ζ ∈ V, v (E ζ) ⬝ᵥ v (E ζ) = 1) {q : ℂ → ℍ[ℝ]} (hq : ContDiffOn ℝ ∞ q V)
    (hq1 : ∀ ζ ∈ V, ‖q ζ‖ = 1 ∧ imQ (v (E ζ)) * q ζ = q ζ * imQ (direction he u (E ζ))) {s : ℝ}
    (h : ∀ ζ, ‖ζ‖ = 1 → 3 / 4 ≤ ‖alphaPath he u v z s (E ζ)‖ ^ 2) {k : ℤ}
    (hk : ∫ ζ in ball 0 1, discDensity τ (fun ζ => (s, E ζ)) ζ = k) :
    Ends.HasWinding (fun x => spinorInner (direction he u (E (exp (2 * Real.pi * x * I))))
      (alphaPath he u v z s (E (exp (2 * Real.pi * x * I)))) (q (exp (2 * Real.pi * x * I))))
        1 k := by
  obtain ⟨p, hp, hpV, hp1⟩ := exists_eventually_eq hV hVb
  have h3 (ζ : ℂ) (hζ : ‖ζ‖ = 1) : p ζ = ζ := (hp1 ζ (mem_closedBall_zero_iff.2 hζ.le)).self_of_nhds
  obtain ⟨ψ, hψ, h4, h5⟩ := hτ.discDensity_eq hdir hn hv hz (D := fun ζ => (s, E (p ζ)))
    (contMDiff_const.prodMk fun ζ => (hE.contMDiffAt (hV.mem_nhds (hpV ζ))).comp ζ
      hp.contMDiff.contMDiffAt) isOpen_univ (q := fun ζ => q (p ζ))
    (hq.comp hp.contDiffOn fun ζ _ => hpV ζ) (fun ζ _ => hv1 _ (hpV ζ)) (fun ζ _ => hq1 _ (hpV ζ))
    (fun ζ hζ => by
      rw [h3 ζ hζ]
      exact not_lt.2 (h ζ hζ)) (subset_univ _)
  rw [← setIntegral_congr_fun measurableSet_ball fun ζ hζ => discDensity_congr
    ((hp1 ζ (ball_subset_closedBall hζ)).mono fun _ hζ => congrArg (fun x => (s, E x)) hζ.symm),
    hk] at h5
  have h6 (x : ℝ) : spinorInner (direction he u (E (exp (2 * Real.pi * x * I))))
      (alphaPath he u v z s (E (exp (2 * Real.pi * x * I)))) (q (exp (2 * Real.pi * x * I))) =
        exp (ψ (2 * Real.pi * x)) := by
    have h7 := h4 (2 * Real.pi * x)
    have h8 := norm_exp_ofReal_mul_I (2 * Real.pi * x)
    push_cast at h7 h8
    rw [← h7]
    simp only [h3 _ h8]
  simp only [h6]
  refine ⟨fun x => exp_ne_zero _, fun x => (ψ (2 * Real.pi * x)).im / (2 * Real.pi), by fun_prop,
    fun x => ?_, ?_⟩
  · beta_reduce
    rw [norm_exp, ofReal_exp, ← exp_add]
    congr 1
    conv_lhs => rw [← re_add_im (ψ (2 * Real.pi * x))]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  · beta_reduce
    rw [mul_one, mul_zero, ← sub_div, ← sub_im, h5]
    simp [Real.pi_ne_zero]

end SeibergWitten.LargeField
