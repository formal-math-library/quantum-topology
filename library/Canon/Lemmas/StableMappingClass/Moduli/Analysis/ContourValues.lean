/-
Critical values as contour integrals, and their derivatives in parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.LogDerivIntegral

/-!
# Critical values as contour integrals

Power sums of the critical values of a holomorphic function in a disc or in a neck are integrals
over the boundary circles, where only values on the circles enter. In a neck the second circle is
read in the coordinate `v = t / u`, in which the integrals continue to a pair of discs at `t = 0`.
In a family they are differentiable in the parameters; the derivative differs from the integral of
`m F ^ (m - 1) (∂ F / ∂ b) H' / H` by an integral of `F ^ (m - 2) F' (∂ F / ∂ b)`, absent for
`m = 1`.

## Main results

* `StableMappingClass.Moduli.circleIntegral_pow_mul_logDeriv_deriv`
* `StableMappingClass.Moduli.circleIntegral_neck_eq_add`
* `StableMappingClass.Moduli.circleIntegral_discs_eq_add`
* `StableMappingClass.Moduli.hasFDerivAt_contourValue`
-/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace StableMappingClass.Moduli

/-- **The critical value in a disc with one simple critical point.** -/
theorem circleIntegral_pow_mul_logDeriv_deriv {Φ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} (hU : IsOpen U)
    (hK : closedBall 0 R ⊆ U) (hΦ : DifferentiableOn ℂ Φ U) {u₀ : ℂ} (hu : ‖u₀‖ < R)
    (h0 : deriv Φ u₀ = 0) (h1 : deriv (deriv Φ) u₀ ≠ 0)
    (hz : ∀ z ∈ closedBall 0 R, deriv Φ z = 0 → z = u₀) (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(0, R), Φ z ^ m * deriv (deriv Φ) z / deriv Φ z = Φ u₀ ^ m := by
  have hR : 0 ≤ R := (norm_nonneg u₀).trans hu.le
  have h := circleIntegral_logDeriv_sub_eq_sum le_rfl hR hU (sdiff_subset.trans hK)
    (hΦ.pow m) (hΦ.deriv hU) {u₀} (fun _ => 1) (by simpa using hu)
    (fun w hw => by
      rw [Finset.mem_singleton.1 hw, Nat.cast_one]
      exact ((hΦ.deriv hU).analyticAt (hU.mem_nhds
        (hK (mem_closedBall_zero_iff.2 hu.le)))).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1)
    (fun z hzK h => Finset.mem_singleton.2 (hz z hzK.1 h))
  simp only [circleIntegral.integral_radius_zero, sub_zero, Finset.sum_singleton, Nat.cast_one,
    one_mul, Pi.pow_apply] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- **A disc of a pair glued at a node**: the integral is the value at the centre. -/
theorem circleIntegral_pow_mul_logDeriv_mul_deriv {Φ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hK : closedBall 0 R ⊆ U) (hΦ : DifferentiableOn ℂ Φ U)
    (h0 : ∀ z ∈ closedBall 0 R, deriv Φ z ≠ 0) (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R),
      Φ z ^ m * deriv (fun u => u * deriv Φ u) z / (z * deriv Φ z) = Φ 0 ^ m := by
  have hd : DifferentiableOn ℂ (fun u => u * deriv Φ u) U := differentiableOn_id.mul (hΦ.deriv hU)
  have h0U := hK (mem_closedBall_self hR.le)
  have h := circleIntegral_logDeriv_sub_eq_sum le_rfl hR.le hU (sdiff_subset.trans hK)
    (hΦ.pow m) hd {0} (fun _ => 1) (by simpa using hR)
    (fun w hw => by
      rw [Finset.mem_singleton.1 hw, Nat.cast_one]
      refine (hd.analyticAt (hU.mem_nhds h0U)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp) ?_
      rw [deriv_fun_mul (by fun_prop) ((hΦ.deriv hU _ h0U).differentiableAt (hU.mem_nhds h0U))]
      simpa using h0 0 (mem_closedBall_self hR.le))
    (fun z hzK h => Finset.mem_singleton.2 ((mul_eq_zero.1 h).resolve_right (h0 z hzK.1)))
  simp only [circleIntegral.integral_radius_zero, sub_zero, Finset.sum_singleton, Nat.cast_one,
    one_mul, Pi.pow_apply] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- **Two discs glued at a node**: the integrals add up to the two values at the centres. -/
theorem circleIntegral_discs_eq_add {Φ Ψ : ℂ → ℂ} {U V : Set ℂ} {R : ℝ} (hR : 0 < R)
    (hU : IsOpen U) (hKU : closedBall 0 R ⊆ U) (hΦ : DifferentiableOn ℂ Φ U)
    (hΦ0 : ∀ z ∈ closedBall 0 R, deriv Φ z ≠ 0)
    (hV : IsOpen V) (hKV : closedBall 0 R ⊆ V) (hΨ : DifferentiableOn ℂ Ψ V)
    (hΨ0 : ∀ z ∈ closedBall 0 R, deriv Ψ z ≠ 0) (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ z in C(0, R), Φ z ^ m * deriv (fun u => u * deriv Φ u) z / (z * deriv Φ z)) +
        ∮ z in C(0, R), Ψ z ^ m * deriv (fun u => u * deriv Ψ u) z / (z * deriv Ψ z)) =
      Φ 0 ^ m + Ψ 0 ^ m := by
  rw [mul_add, circleIntegral_pow_mul_logDeriv_mul_deriv hR hU hKU hΦ hΦ0,
    circleIntegral_pow_mul_logDeriv_mul_deriv hR hV hKV hΨ hΨ0]

/-- The substitution `u = t / v` carries a circle to a circle with the opposite orientation. -/
theorem circleIntegral_comp_div {R : ℝ} (hR : 0 < R) {t : ℂ} (ht : t ≠ 0) (f : ℂ → ℂ) :
    (∮ v in C(0, R), t / v ^ 2 * f (t / v)) = ∮ u in C(0, ‖t‖ / R), f u := by
  set ρ := ‖t‖ / R
  have hval : ∀ θ : ℝ, t / circleMap 0 R θ = circleMap 0 ρ (Complex.arg t - θ) := fun θ => by
    simp only [circleMap_zero, ρ, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I t]
    field_simp
  have hper : Function.Periodic
      (fun φ => circleMap 0 ρ φ * Complex.I * f (circleMap 0 ρ φ)) (2 * Real.pi) :=
    fun φ => by simp only [periodic_circleMap 0 ρ φ]
  have hint := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
    (fun φ => circleMap 0 ρ φ * Complex.I * f (circleMap 0 ρ φ)) (Complex.arg t)
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [intervalIntegral.integral_congr
    (g := fun θ => (fun φ => circleMap 0 ρ φ * Complex.I * f (circleMap 0 ρ φ))
      (Complex.arg t - θ)) fun θ _ => ?_, hint]
  · have h := hper.intervalIntegral_add_eq (Complex.arg t - 2 * Real.pi) 0
    simpa using h
  · have h0 : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
    simp only [← hval]
    field_simp

/-- **The power sums of the critical values in a neck.** The integrals over the outer circle in
`u` and, for `Ψ v = Φ (t / v)`, over the outer circle in `v` give the sum of `Φ ^ m` over the zeros
of `u Φ'` in the neck, with multiplicity. -/
theorem circleIntegral_neck_eq_sum {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {t : ℂ} (hR : 0 < R)
    (ht : t ≠ 0) (htR : ‖t‖ / R ≤ R) (hU : IsOpen U)
    (hK : closedBall 0 R \ ball 0 (‖t‖ / R) ⊆ U) (hΦ : DifferentiableOn ℂ Φ U)
    (hΨ : ∀ v : ℂ, ‖v‖ = R → Ψ =ᶠ[𝓝 v] fun v => Φ (t / v))
    (s : Finset ℂ) (n : ℂ → ℕ) (hs : ∀ w ∈ s, ‖t‖ / R < ‖w‖ ∧ ‖w‖ < R)
    (hn : ∀ w ∈ s, analyticOrderAt (fun u => u * deriv Φ u) w = n w)
    (hz : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 (‖t‖ / R), deriv Φ z = 0 → z ∈ s) (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ u in C(0, R), Φ u ^ m * deriv (fun u => u * deriv Φ u) u / (u * deriv Φ u)) +
        ∮ v in C(0, R), Ψ v ^ m * deriv (fun v => v * deriv Ψ v) v / (v * deriv Ψ v)) =
      ∑ w ∈ s, n w * Φ w ^ m := by
  set h : ℂ → ℂ := fun u => u * deriv Φ u
  have hρ : 0 < ‖t‖ / R := by positivity
  have hd : DifferentiableOn ℂ h U := differentiableOn_id.mul (hΦ.deriv hU)
  have hsum := circleIntegral_logDeriv_sub_eq_sum hρ.le htR hU hK (hΦ.pow m) hd s n
    (fun w hw => ⟨(hs w hw).2, Or.inr (hs w hw).1⟩) hn fun z hzK h0 =>
      hz z hzK ((mul_eq_zero.1 h0).resolve_left fun h' => hzK.2 (h' ▸ mem_ball_self hρ))
  have hinner : (∮ v in C(0, R), Ψ v ^ m * deriv (fun v => v * deriv Ψ v) v / (v * deriv Ψ v)) =
      -∮ u in C(0, ‖t‖ / R), Φ u ^ m * deriv h u / h u := by
    rw [← circleIntegral_comp_div hR ht, ← neg_one_mul (∮ v in C(0, R), _),
      ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR.le fun v hv => ?_
    rw [mem_sphere_zero_iff_norm] at hv
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv.trans_ne hR.ne')
    have hu : t / v ∈ U := hK (sphere_subset_annulus htR (Or.inl rfl) (by simp [hv]))
    have hq : ∀ w : ℂ, w ≠ 0 → HasDerivAt (fun w => t / w) (-(t / w ^ 2)) w := fun w hw => by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hw).const_mul t
    have hev : (fun w => w * deriv Ψ w) =ᶠ[𝓝 v] fun w => -h (t / w) := by
      filter_upwards [(hΨ v hv).eventually_nhds, isOpen_ne.mem_nhds hv0,
        ((hq v hv0).continuousAt).preimage_mem_nhds (hU.mem_nhds hu)] with w hw hw0 hwU
      have hc : HasDerivAt (fun w => Φ (t / w)) (deriv Φ (t / w) * -(t / w ^ 2)) w :=
        ((hΦ _ hwU).differentiableAt (hU.mem_nhds hwU)).hasDerivAt.comp w (hq w hw0)
      rw [EventuallyEq.deriv_eq hw, hc.deriv]
      simp only [h]
      field_simp
    have hc' : HasDerivAt (fun w => -h (t / w)) (-(deriv h (t / v) * -(t / v ^ 2))) v :=
      (((hd _ hu).differentiableAt (hU.mem_nhds hu)).hasDerivAt.comp v (hq v hv0)).neg
    simp only [hev.deriv_eq, hc'.deriv, hev.self_of_nhds, (hΨ v hv).self_of_nhds]
    ring
  rw [hinner, ← sub_eq_add_neg]
  simp only [Pi.pow_apply] at hsum
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- **The two critical values in a neck**, distinct simple or one double. -/
theorem circleIntegral_neck_eq_add {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {t : ℂ} (hR : 0 < R)
    (ht : t ≠ 0) (hU : IsOpen U)
    (hK : closedBall 0 R \ ball 0 (‖t‖ / R) ⊆ U) (hΦ : DifferentiableOn ℂ Φ U)
    (hΨ : ∀ v : ℂ, ‖v‖ = R → Ψ =ᶠ[𝓝 v] fun v => Φ (t / v))
    {u₁ u₂ : ℂ} (hu : ∀ w ∈ ({u₁, u₂} : Set ℂ), ‖t‖ / R < ‖w‖ ∧ ‖w‖ < R)
    (hn : ∀ w ∈ ({u₁, u₂} : Set ℂ),
      analyticOrderAt (fun u => u * deriv Φ u) w = if u₁ = u₂ then 2 else 1)
    (hz : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 (‖t‖ / R), deriv Φ z = 0 → z = u₁ ∨ z = u₂)
    (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ((∮ u in C(0, R), Φ u ^ m * deriv (fun u => u * deriv Φ u) u / (u * deriv Φ u)) +
        ∮ v in C(0, R), Ψ v ^ m * deriv (fun v => v * deriv Ψ v) v / (v * deriv Ψ v)) =
      Φ u₁ ^ m + Φ u₂ ^ m := by
  have htR : ‖t‖ / R ≤ R := ((hu u₁ (by simp)).1.trans (hu u₁ (by simp)).2).le
  rw [circleIntegral_neck_eq_sum hR ht htR hU hK hΦ hΨ {u₁, u₂}
    (fun _ => if u₁ = u₂ then 2 else 1) (fun w hw => hu w (by simpa using hw))
    (fun w hw => by rw [hn w (by simpa using hw)]; split_ifs <;> rfl)
    (fun z hzK h => by simpa using hz z hzK h)]
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · simp [two_mul]
  · simp [hne]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The derivative of a family in the variable is its derivative in the direction `(0, 1)`. -/
theorem hasDerivAt_family {F : E × ℂ → ℂ} {b : E} {z : ℂ} (hF : DifferentiableAt ℂ F (b, z)) :
    HasDerivAt (fun z => F (b, z)) (fderiv ℂ F (b, z) (0, 1)) z :=
  hF.hasFDerivAt.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_const z b) (hasDerivAt_id z))

/-- Derivatives in two directions commute. -/
theorem fderiv_fderiv_comm {F : E × ℂ → ℂ} {W : Set (E × ℂ)} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) {p : E × ℂ} (hp : p ∈ W) (d e : E × ℂ) :
    fderiv ℂ (fun q => fderiv ℂ F q d) p e = fderiv ℂ (fun q => fderiv ℂ F q e) p d := by
  have hd := (differentiableOn_fderiv hW hF p hp).differentiableAt (hW.mem_nhds hp)
  rw [fderiv_clm_apply hd (differentiableAt_const d),
    fderiv_clm_apply hd (differentiableAt_const e)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((contDiffOn_of_differentiableOn hW hF).contDiffAt
    (hW.mem_nhds hp)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]; norm_cast) e d

/-- **The derivative of a contour value in the parameters.** For a family `F` and
`h b z = c z * ∂F/∂z` without zeros on a circle, the integral of `F ^ m (∂h/∂z) / h` is
differentiable in `b`; its derivative is the integral of `m F ^ (m - 1) (∂F/∂b) (∂h/∂z) / h` plus
`m (m - 1)` times that of `F ^ (m - 2) (∂F/∂z) (∂F/∂b)`. -/
theorem hasFDerivAt_contourValue {F : E × ℂ → ℂ} {W : Set (E × ℂ)} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) {c : ℂ → ℂ} (hc : Differentiable ℂ c) {b₀ : E} {R : ℝ}
    (hR : 0 ≤ R) (hcirc : ∀ z ∈ sphere (0 : ℂ) R, (b₀, z) ∈ W)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, c z * deriv (fun z => F (b₀, z)) z ≠ 0) (m : ℕ) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun b => ∮ z in C(0, R), F (b, z) ^ m *
        deriv (fun z => c z * deriv (fun z => F (b, z)) z) z /
          (c z * deriv (fun z => F (b, z)) z)) L b₀ ∧
      ∀ v, L v = m * (∮ z in C(0, R), F (b₀, z) ^ (m - 1) * fderiv ℂ F (b₀, z) (v, 0) *
          deriv (fun z => c z * deriv (fun z => F (b₀, z)) z) z /
            (c z * deriv (fun z => F (b₀, z)) z)) +
        m * ((m - 1 : ℕ) : ℂ) * ∮ z in C(0, R),
          F (b₀, z) ^ (m - 2) * deriv (fun z => F (b₀, z)) z * fderiv ℂ F (b₀, z) (v, 0) := by
  set e : E × ℂ := (0, 1)
  set G : E × ℂ → ℂ := fun p => fderiv ℂ F p e
  set H : E × ℂ → ℂ := fun p => c p.2 * G p
  set He : E × ℂ → ℂ := fun p => fderiv ℂ H p e
  have hG : DifferentiableOn ℂ G W := differentiableOn_fderiv_apply hW hF e
  have hH : DifferentiableOn ℂ H W :=
    ((hc.comp differentiable_snd).differentiableOn).mul hG
  have hHe : DifferentiableOn ℂ He W := differentiableOn_fderiv_apply hW hH e
  set W₀ := W ∩ {p | H p ≠ 0}
  have hW₀ : IsOpen W₀ := hH.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hFd : ∀ p ∈ W, DifferentiableAt ℂ F p := fun p hp =>
    (hF p hp).differentiableAt (hW.mem_nhds hp)
  have hderiv : ∀ p ∈ W, deriv (fun z => F (p.1, z)) p.2 = G p := fun p hp =>
    (hasDerivAt_family (hFd p hp)).deriv
  have hderivH : ∀ p ∈ W,
      deriv (fun z => c z * deriv (fun z => F (p.1, z)) z) p.2 = He p := by
    intro p hp
    refine (EventuallyEq.deriv_eq (f := fun z => H (p.1, z)) ?_).trans
      (hasDerivAt_family ((hH p hp).differentiableAt (hW.mem_nhds hp))).deriv
    filter_upwards [(hW.preimage (by fun_prop : Continuous fun z => (p.1, z))).mem_nhds hp]
      with z hz using congrArg (c z * ·) (hderiv (p.1, z) hz)
  have hmem : ∀ z ∈ sphere (0 : ℂ) R, (b₀, z) ∈ W₀ := fun z hz =>
    ⟨hcirc z hz, by simpa [H, ← hderiv _ (hcirc z hz)] using hne z hz⟩
  set Φ : E × ℂ → ℂ := fun p => F p ^ m * He p * (H p)⁻¹
  have hΦ : DifferentiableOn ℂ Φ W₀ :=
    (((hF.pow m).mul hHe).mono inter_subset_left).mul
      ((hH.mono inter_subset_left).fun_inv fun p (hp : p ∈ W₀) => hp.2)
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_circleIntegral_param hW₀ hΦ hR hmem
  refine ⟨L, hL.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [eventually_forall_sphere hW₀ hmem] with b hb
    refine circleIntegral.integral_congr hR fun z hz => ?_
    simp only [Φ, hderivH (b, z) (hb z hz).1, H, hderiv (b, z) (hb z hz).1, ← div_eq_mul_inv]
  set d : E × ℂ := (v, 0)
  set Fd : E × ℂ → ℂ := fun p => fderiv ℂ F p d
  set Hd : E × ℂ → ℂ := fun p => fderiv ℂ H p d
  have hFdd : DifferentiableOn ℂ Fd W := differentiableOn_fderiv_apply hW hF d
  have hHd : DifferentiableOn ℂ Hd W := differentiableOn_fderiv_apply hW hH d
  set P : ℂ → ℂ := fun z => F (b₀, z) ^ m * Hd (b₀, z) / H (b₀, z) -
    m * (F (b₀, z) ^ (m - 1) * Fd (b₀, z))
  set A : ℂ → ℂ := fun z => F (b₀, z) ^ (m - 1) * Fd (b₀, z) * He (b₀, z) / H (b₀, z)
  set B : ℂ → ℂ := fun z => F (b₀, z) ^ (m - 2) * G (b₀, z) * Fd (b₀, z)
  have hP : ∀ z ∈ sphere (0 : ℂ) R, HasDerivAt P (fderiv ℂ Φ (b₀, z) d -
      (m * A z + m * ((m - 1 : ℕ) : ℂ) * B z)) z := by
    intro z hz
    obtain ⟨hzW, hH0⟩ := hmem z hz
    have hn := hW.mem_nhds hzW
    have hH0 : H (b₀, z) ≠ 0 := hH0
    have hHz := (hH _ hzW).differentiableAt hn
    have hHez := ((hHe _ hzW).differentiableAt hn)
    have hGd : fderiv ℂ Fd (b₀, z) e = fderiv ℂ G (b₀, z) d := fderiv_fderiv_comm hW hF hzW d e
    have hHde : fderiv ℂ Hd (b₀, z) e = fderiv ℂ He (b₀, z) d :=
      fderiv_fderiv_comm hW hH hzW d e
    have hHdv : Hd (b₀, z) = c z * fderiv ℂ G (b₀, z) d := by
      have h := (((hc z).hasFDerivAt.comp (b₀, z) hasFDerivAt_snd).mul
        ((hG _ hzW).differentiableAt hn).hasFDerivAt).fderiv
      exact (DFunLike.congr_fun h d).trans (by simp [d])
    have h1 := hasDerivAt_family (hFd _ hzW)
    have h2 := hasDerivAt_family ((hFdd _ hzW).differentiableAt hn)
    have h3 := hasDerivAt_family ((hHd _ hzW).differentiableAt hn)
    have h4 := hasDerivAt_family hHz
    have hP' := (((h1.fun_pow m).mul h3).div h4 hH0).sub
      (((h1.fun_pow (m - 1)).mul h2).const_mul (m : ℂ))
    have hΦd := ((((hFd _ hzW).hasFDerivAt.pow m).mul hHez.hasFDerivAt).mul
      ((hasDerivAt_inv hH0).comp_hasFDerivAt (b₀, z) hHz.hasFDerivAt))
    refine hP'.congr_deriv ?_
    have hΦv : fderiv ℂ Φ (b₀, z) d = _ := DFunLike.congr_fun
      hΦd.fderiv d
    rw [hΦv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      nsmul_eq_mul, A, B, G, H, He, Fd, Hd, e, d, Function.comp_apply] at *
    rw [hHde, hGd, hHdv]
    have hc0 : c z ≠ 0 := left_ne_zero_of_mul hH0
    have hG0 := right_ne_zero_of_mul hH0
    rcases m with _ | _ | m <;> simp [hHdv] <;> field_simp <;> ring
  have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR
    fun z hz => (hP z hz).hasDerivWithinAt
  have hcF : ContinuousOn (fun z : ℂ => (b₀, z)) (sphere 0 R) := by fun_prop
  have hA : CircleIntegrable (fun z => (m : ℂ) * A z) 0 R := by
    refine ContinuousOn.circleIntegrable hR (continuousOn_const.mul ?_)
    exact ((((hF.continuousOn.pow _).mul hFdd.continuousOn).mul hHe.continuousOn).comp hcF
      fun z hz => (hmem z hz).1).div (hH.continuousOn.comp hcF fun z hz => (hmem z hz).1)
        fun z hz => (hmem z hz).2
  have hB : CircleIntegrable (fun z => (m : ℂ) * ((m - 1 : ℕ) : ℂ) * B z) 0 R := by
    refine ContinuousOn.circleIntegrable hR (continuousOn_const.mul ?_)
    exact (((hF.continuousOn.pow _).mul hG.continuousOn).mul hFdd.continuousOn).comp hcF
      fun z hz => (hmem z hz).1
  have hD : CircleIntegrable (fun z => fderiv ℂ Φ (b₀, z) d) 0 R :=
    ContinuousOn.circleIntegrable hR
      ((differentiableOn_fderiv_apply hW₀ hΦ d).continuousOn.comp hcF hmem)
  have hAB : CircleIntegrable (fun z => (m : ℂ) * A z + (m : ℂ) * ((m - 1 : ℕ) : ℂ) * B z) 0 R :=
    hA.add hB
  rw [circleIntegral.integral_sub hD hAB, sub_eq_zero] at hzero
  rw [hLv v]
  refine hzero.trans ((circleIntegral.integral_add hA hB).trans ?_)
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  congr 2 <;> refine circleIntegral.integral_congr hR fun z hz => ?_
  · simp only [A, H, hderivH _ (hcirc z hz), hderiv _ (hcirc z hz)]
    rfl
  · simp only [B, hderiv _ (hcirc z hz)]
    rfl

/-- The derivative of the contour value of exponent one. -/
theorem hasFDerivAt_contourValue_one {F : E × ℂ → ℂ} {W : Set (E × ℂ)} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) {c : ℂ → ℂ} (hc : Differentiable ℂ c) {b₀ : E} {R : ℝ}
    (hR : 0 ≤ R) (hcirc : ∀ z ∈ sphere (0 : ℂ) R, (b₀, z) ∈ W)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, c z * deriv (fun z => F (b₀, z)) z ≠ 0) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun b => ∮ z in C(0, R), F (b, z) *
        deriv (fun z => c z * deriv (fun z => F (b, z)) z) z /
          (c z * deriv (fun z => F (b, z)) z)) L b₀ ∧
      ∀ v, L v = ∮ z in C(0, R), fderiv ℂ F (b₀, z) (v, 0) *
          deriv (fun z => c z * deriv (fun z => F (b₀, z)) z) z /
            (c z * deriv (fun z => F (b₀, z)) z) := by
  simpa using hasFDerivAt_contourValue hW hF hc hR hcirc hne 1

end StableMappingClass.Moduli
