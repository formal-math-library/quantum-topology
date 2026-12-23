/-
Functions on a complex vector space whose levels are strictly pseudoconvex.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi

/-!
# Functions with strictly pseudoconvex levels

The level of a function is strictly pseudoconvex at a point if the Levi form is positive on the
complex lines tangent to it.  Then the exponential of the function with a large factor is strictly
plurisubharmonic, and the condition is stable under small changes of the function.

## Main results

* `RefinedNotions.exists_eventually_levi_exp_pos`: the exponential of a function with a strictly
  pseudoconvex level.
* `RefinedNotions.eventually_levi_add_mul_pos`: stability.
-/

open Filter Set Topology SeidelSmith
open scoped ContDiff

namespace RefinedNotions

section Compact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `A` and `B` be continuous, `B` nonnegative, and `A` positive where `B` vanishes, at the
point `x₀` and on the compact set `K`.  Then `A + k B` is positive on `K` for all large `k`, also at
the points near `x₀`. -/
theorem exists_eventually_forall_add_mul_pos {x₀ : X} {K : Set Y} (hK : IsCompact K)
    {A B : X → Y → ℝ} (hA : ∀ v ∈ K, ContinuousAt (fun p : X × Y => A p.1 p.2) (x₀, v))
    (hB : ∀ v ∈ K, ContinuousAt (fun p : X × Y => B p.1 p.2) (x₀, v)) (hB0 : ∀ x v, 0 ≤ B x v)
    (h : ∀ v ∈ K, B x₀ v = 0 → 0 < A x₀ v) :
    ∃ k₀ : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v ∈ K, ∀ k ≥ k₀, 0 < A x v + k * B x v := by
  refine hK.induction_on (p := fun s => ∃ k₀ : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v ∈ s, ∀ k ≥ k₀,
    0 < A x v + k * B x v) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨k, hk⟩
    exact ⟨k, hk.mono fun x hx v hv => hx v (hst hv)⟩
  · rintro s t ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, ?_⟩
    filter_upwards [hk, hl] with x hx hx' v hv j hj
    exact hv.elim (fun h => hx v h j ((le_max_left _ _).trans hj))
      fun h => hx' v h j ((le_max_right _ _).trans hj)
  · intro v hv
    obtain ⟨k, hk⟩ : ∃ k, 0 < A x₀ v + k * B x₀ v := by
      rcases (hB0 x₀ v).eq_or_lt with h0 | h0
      · exact ⟨0, by simpa using h v hv h0.symm⟩
      · exact ⟨(1 - A x₀ v) / B x₀ v, by rw [div_mul_cancel₀ _ h0.ne']; linarith⟩
    have hc := ((hA v hv).add ((hB v hv).const_mul k)).eventually_const_lt hk
    obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hc
    refine ⟨w, mem_nhdsWithin_of_mem_nhds hw, k, ?_⟩
    filter_upwards [hu] with x hx v' hv' j hj
    have h1 : 0 < A x v' + k * B x v' := huw (mk_mem_prod hx hv')
    have h2 := mul_le_mul_of_nonneg_right hj (hB0 x v')
    linarith

end Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℝ} {a y v : E}

theorem levi_smul (c : ℝ) : levi F y (c • v) = c ^ 2 * levi F y v := by
  simp only [levi, smul_comm Complex.I c, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The Levi form depends continuously on the point and on the vector. -/
theorem continuousAt_levi (hF : ContDiffAt ℝ 2 F a) :
    ContinuousAt (fun p : E × E => levi F p.1 p.2) (a, v) := by
  have h : ContinuousAt (fun p : E × E => fderiv ℝ (fderiv ℝ F) p.1) (a, v) :=
    ((hF.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt.comp
      continuousAt_fst
  exact ((h.clm_apply continuousAt_snd).clm_apply continuousAt_snd).add
    ((h.clm_apply (continuousAt_snd.const_smul _)).clm_apply (continuousAt_snd.const_smul _))

theorem fderiv_add_mul (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (c : ℝ) :
    fderiv ℝ (fun x => F x + c * G x) y = fderiv ℝ F y + c • fderiv ℝ G y :=
  (hF.hasFDerivAt.add (hG.hasFDerivAt.const_mul c)).fderiv

theorem levi_add_mul (hF : ContDiffAt ℝ 2 F y) (hG : ContDiffAt ℝ 2 G y) (c : ℝ) :
    levi (fun x => F x + c * G x) y v = levi F y v + c * levi G y v := by
  have e : fderiv ℝ (fun x => F x + c * G x) =ᶠ[𝓝 y] fun x => fderiv ℝ F x + c • fderiv ℝ G x := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with x hx hx'
    exact fderiv_add_mul (hx.differentiableAt two_ne_zero) (hx'.differentiableAt two_ne_zero) c
  have h1 := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h2 := (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h3 : HasFDerivAt (fun x => fderiv ℝ F x + c • fderiv ℝ G x)
      (fderiv ℝ (fderiv ℝ F) y + c • fderiv ℝ (fderiv ℝ G) y) y :=
    h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul c)
  rw [levi, e.fderiv_eq, h3.fderiv]
  simp only [levi, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Levi form of an exponential. -/
theorem levi_exp_mul (hF : ContDiffAt ℝ 2 F y) (k : ℝ) :
    levi (fun x => Real.exp (k * F x)) y v = k * Real.exp (k * F y) *
      (levi F y v + k * (fderiv ℝ F y v ^ 2 + fderiv ℝ F y (Complex.I • v) ^ 2)) := by
  have e : fderiv ℝ (fun x => Real.exp (k * F x)) =ᶠ[𝓝 y]
      fun x => Real.exp (k * F x) • k • fderiv ℝ F x := by
    filter_upwards [hF.eventually (by simp)] with x hx
    exact ((hx.differentiableAt two_ne_zero).hasFDerivAt.const_mul k).exp.fderiv
  have h1 := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h2 := ((hF.differentiableAt two_ne_zero).hasFDerivAt.const_mul k).exp
  have h3 : HasFDerivAt (fun x => Real.exp (k * F x) • k • fderiv ℝ F x) _ y :=
    h2.smul (h1.hasFDerivAt.const_smul k)
  rw [levi, e.fderiv_eq, h3.fderiv]
  simp only [levi, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

/-- A statement about all vectors other than `0` that does not change under real multiples need only
be checked on the unit sphere. -/
theorem levi_pos_of_sphere (h : ∀ v ∈ Metric.sphere (0 : E) 1, 0 < levi F y v) (hv : v ≠ 0) :
    0 < levi F y v := by
  have h1 := h (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  rw [levi_smul] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

variable [FiniteDimensional ℂ E]

/-- If the level of `F` through `a` is strictly pseudoconvex, then `exp (k F)` is strictly
plurisubharmonic near `a` for all large `k`. -/
theorem exists_eventually_levi_exp_pos (hF : ContDiffAt ℝ 2 F a)
    (h : ∀ v, v ≠ 0 → fderiv ℝ F a v = 0 → fderiv ℝ F a (Complex.I • v) = 0 → 0 < levi F a v) :
    ∃ k₀ : ℝ, ∀ᶠ y in 𝓝 a, ∀ k ≥ k₀, 0 < k → ∀ v, v ≠ 0 →
      0 < levi (fun x => Real.exp (k * F x)) y v := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hB (v : E) : ContinuousAt (fun p : E × E =>
      fderiv ℝ F p.1 p.2 ^ 2 + fderiv ℝ F p.1 (Complex.I • p.2) ^ 2) (a, v) := by
    have h1 : ContinuousAt (fun p : E × E => fderiv ℝ F p.1) (a, v) :=
      (hF.fderiv_right (m := 1) le_rfl).continuousAt.comp continuousAt_fst
    exact ((h1.clm_apply continuousAt_snd).pow 2).add
      ((h1.clm_apply (continuousAt_snd.const_smul _)).pow 2)
  have h0 (v : E) (hv : v ∈ Metric.sphere (0 : E) 1)
      (h0 : fderiv ℝ F a v ^ 2 + fderiv ℝ F a (Complex.I • v) ^ 2 = 0) : 0 < levi F a v := by
    have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    exact h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) (pow_eq_zero_iff two_ne_zero |>.1 h1.1)
      (pow_eq_zero_iff two_ne_zero |>.1 h1.2)
  obtain ⟨k₀, hk₀⟩ := exists_eventually_forall_add_mul_pos (isCompact_sphere (0 : E) 1)
    (A := levi F) (B := fun y v => fderiv ℝ F y v ^ 2 + fderiv ℝ F y (Complex.I • v) ^ 2)
    (fun v _ => continuousAt_levi (v := v) hF) (fun v _ => hB v) (fun y v => by positivity) h0
  refine ⟨k₀, ?_⟩
  filter_upwards [hk₀, hF.eventually (by simp)] with y hy hy' k hk hk0 v hv
  refine levi_pos_of_sphere (fun u hu => ?_) hv
  rw [levi_exp_mul hy']
  have := hy u hu k hk
  positivity

/-- Strict pseudoconvexity of the levels is an open condition. -/
theorem eventually_levi_add_mul_pos (hF : ContDiffAt ℝ 2 F a) (hG : ContDiffAt ℝ 2 G a)
    (h : ∀ v, v ≠ 0 → fderiv ℝ F a v = 0 → fderiv ℝ F a (Complex.I • v) = 0 → 0 < levi F a v) :
    ∀ᶠ p : ℝ × E in 𝓝 (0, a), ∀ v, v ≠ 0 → fderiv ℝ (fun x => F x + p.1 * G x) p.2 v = 0 →
      fderiv ℝ (fun x => F x + p.1 * G x) p.2 (Complex.I • v) = 0 →
        0 < levi (fun x => F x + p.1 * G x) p.2 v := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hc {K : E → ℝ} (hK : ContDiffAt ℝ 2 K a) {u : E → E} (hu : Continuous u) (v : E) :
      ContinuousAt (fun p : (ℝ × E) × E => fderiv ℝ K p.1.2 (u p.2)) ((0, a), v) :=
    ((hK.fderiv_right (m := 1) le_rfl).continuousAt.comp_of_eq
      (continuousAt_snd.comp continuousAt_fst) rfl).clm_apply
        (hu.continuousAt.comp continuousAt_snd)
  have hl {K : E → ℝ} (hK : ContDiffAt ℝ 2 K a) (v : E) :
      ContinuousAt (fun p : (ℝ × E) × E => levi K p.1.2 p.2) ((0, a), v) :=
    (continuousAt_levi (v := v) hK).comp_of_eq
      ((continuousAt_snd.comp continuousAt_fst).prodMk continuousAt_snd) rfl
  have h1 (v : E) : ContinuousAt (fun p : (ℝ × E) × E => p.1.1) ((0, a), v) :=
    continuousAt_fst.comp continuousAt_fst
  have hI : Continuous fun v : E => Complex.I • v := continuous_const_smul _
  have h0 (v : E) (hv : v ∈ Metric.sphere (0 : E) 1)
      (h0 : (fderiv ℝ F a v + 0 * fderiv ℝ G a v) ^ 2 +
        (fderiv ℝ F a (Complex.I • v) + 0 * fderiv ℝ G a (Complex.I • v)) ^ 2 = 0) :
      0 < levi F a v + 0 * levi G a v := by
    simp only [zero_mul, add_zero] at h0 ⊢
    have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    exact h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) (pow_eq_zero_iff two_ne_zero |>.1 h1.1)
      (pow_eq_zero_iff two_ne_zero |>.1 h1.2)
  obtain ⟨k₀, hk₀⟩ := exists_eventually_forall_add_mul_pos (isCompact_sphere (0 : E) 1)
    (A := fun (p : ℝ × E) v => levi F p.2 v + p.1 * levi G p.2 v)
    (B := fun (p : ℝ × E) v => (fderiv ℝ F p.2 v + p.1 * fderiv ℝ G p.2 v) ^ 2 +
      (fderiv ℝ F p.2 (Complex.I • v) + p.1 * fderiv ℝ G p.2 (Complex.I • v)) ^ 2) (x₀ := (0, a))
    (fun v _ => (hl hF v).add ((h1 v).mul (hl hG v)))
    (fun v _ => (((hc hF continuous_id v).add ((h1 v).mul (hc hG continuous_id v))).pow 2).add
      (((hc hF hI v).add ((h1 v).mul (hc hG hI v))).pow 2))
    (fun y v => by positivity) h0
  have h2 : ∀ᶠ p : ℝ × E in 𝓝 (0, a), ContDiffAt ℝ 2 F p.2 ∧ ContDiffAt ℝ 2 G p.2 :=
    (continuousAt_snd (p := ((0 : ℝ), a))).eventually
      ((hF.eventually (by simp)).and (hG.eventually (by simp)))
  filter_upwards [hk₀, h2] with p hp hp' v hv hv1 hv2
  rw [fderiv_add_mul (hp'.1.differentiableAt two_ne_zero)
    (hp'.2.differentiableAt two_ne_zero)] at hv1 hv2
  simp only [add_apply, smul_apply, smul_eq_mul] at hv1 hv2
  have h3 := hp (‖v‖⁻¹ • v) (by simp [norm_smul, hv]) k₀ le_rfl
  have h4 (w : E) : fderiv ℝ F p.2 (‖v‖⁻¹ • w) + p.1 * fderiv ℝ G p.2 (‖v‖⁻¹ • w) =
      ‖v‖⁻¹ * (fderiv ℝ F p.2 w + p.1 * fderiv ℝ G p.2 w) := by
    simp only [map_smul, smul_eq_mul]
    ring
  rw [smul_comm Complex.I, h4, h4, hv1, hv2, ← levi_add_mul hp'.1 hp'.2, levi_smul] at h3
  refine pos_of_mul_pos_right ?_ (sq_nonneg ‖v‖⁻¹)
  simpa using h3

end RefinedNotions
