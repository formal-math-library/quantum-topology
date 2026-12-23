/-
The section near an end with many sheets changes slowly along the cylinder.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ModeSize
import Canon.Lemmas.SeibergWitten.VortexEnd.Field
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPolynomial

/-!
# The section changes slowly along an end

In lengths `ρ⁻¹` the sheets of an end are nearly constant along the cylinder. Hence so are the
section `P exp g` and the function `g`, if this function is close to the potentials.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_forall_slow`: the derivatives along the cylinder.
-/

open Complex Filter Metric Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ρ τ φ S ε : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ} {b z : ℂ}

/-- The mixed derivatives of a function of a sum. -/
private theorem norm_wirtinger_comp_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → ℝ} {u : ℂ → E} {T : ℂ →L[ℝ] E} {D l : ℝ} (hu : DifferentiableAt ℝ u b)
    (hΨ : ContDiffAt ℝ 2 Ψ (u b + T z)) (h1 : ‖fderiv ℝ Ψ (u b + T z)‖ ≤ D)
    (h2 : ‖fderiv ℝ (fderiv ℝ Ψ) (u b + T z)‖ ≤ D) (hl : ‖fderiv ℝ u b‖ ≤ l) (hT : ‖T‖ ≤ 1) :
    (DifferentiableAt ℝ (fun w => Ψ (u b + T w)) z ∧ ‖fderiv ℝ (fun w => Ψ (u b + T w)) z‖ ≤ D) ∧
    (DifferentiableAt ℝ (fun c => Ψ (u c + T z)) b ∧
      ‖fderiv ℝ (fun c => Ψ (u c + T z)) b‖ ≤ D * l) ∧
    DifferentiableAt ℝ (fun c => wirtingerBar (fun w => (Ψ (u c + T w) : ℂ)) z) b ∧
      ‖wirtinger (fun c => wirtingerBar (fun w => (Ψ (u c + T w) : ℂ)) z) b‖ ≤ D * l := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h1
  have hl0 : 0 ≤ l := (norm_nonneg _).trans hl
  have h3 := (hΨ.differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun w => Ψ (u b + T w)) (fderiv ℝ Ψ (u b + T z) ∘L T) z :=
    h3.comp z (T.hasFDerivAt.const_add (u b))
  have h5 : HasFDerivAt (fun c => Ψ (u c + T z)) (fderiv ℝ Ψ (u b + T z) ∘L fderiv ℝ u b) b :=
    HasFDerivAt.comp b h3 (hu.hasFDerivAt.add_const (T z))
  -- the derivative along the plane, as a function of the other variable
  set k : ℂ → ℂ → ℝ := fun w c => fderiv ℝ Ψ (u c + T z) (T w) with hk
  have h6 : (fun c => wirtingerBar (fun w => (Ψ (u c + T w) : ℂ)) z) =ᶠ[𝓝 b]
      fun c => ((k 1 c : ℂ) + I * k I c) / 2 := by
    have h7 : ∀ᶠ x in 𝓝 (u b + T z), DifferentiableAt ℝ Ψ x :=
      (hΨ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    filter_upwards [(hu.continuousAt.add continuousAt_const).eventually h7] with c hc
    have h8 := (ofRealCLM.hasFDerivAt.comp z
      (hc.hasFDerivAt.comp z (T.hasFDerivAt.const_add (u c)))).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) h8
  have h7 := ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h8 (w : ℂ) : HasFDerivAt (k w) ((ContinuousLinearMap.apply ℝ ℝ (T w)) ∘L
      (fderiv ℝ (fderiv ℝ Ψ) (u b + T z) ∘L fderiv ℝ u b)) b :=
    (ContinuousLinearMap.apply ℝ ℝ (T w)).hasFDerivAt.comp b
      (HasFDerivAt.comp b h7 (hu.hasFDerivAt.add_const (T z)))
  have h9 (w : ℂ) := ofRealCLM.hasFDerivAt.comp b (h8 w)
  have h10 : HasFDerivAt (fun c => ((k 1 c : ℂ) + I * k I c) / 2) _ b :=
    ((h9 1).add ((h9 I).const_mul I)).mul_const (2 : ℂ)⁻¹
  have h11 {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖((fderiv ℝ (fderiv ℝ Ψ) (u b + T z) (fderiv ℝ u b v) (T w) : ℝ) : ℂ)‖ ≤ D * l := by
    rw [norm_real]
    have h12 := (fderiv ℝ u b).le_of_opNorm_le hl v
    have h13 := T.le_of_opNorm_le hT w
    rw [hv, mul_one] at h12
    rw [hw, mul_one] at h13
    refine ((fderiv ℝ (fderiv ℝ Ψ) (u b + T z)).le_opNorm₂ _ _).trans ?_
    calc _ ≤ D * l * 1 := by gcongr
      _ = D * l := mul_one _
  refine ⟨⟨h4.differentiableAt, h4.fderiv ▸ ?_⟩, ⟨h5.differentiableAt, h5.fderiv ▸ ?_⟩,
    h10.differentiableAt.congr_of_eventuallyEq h6, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h1 hT (norm_nonneg _) hD).trans_eq (mul_one D))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1 hl (norm_nonneg _) hD)
  · have h12 (v : ℂ) : fderiv ℝ (fun c => ((k 1 c : ℂ) + I * k I c) / 2) b v =
        ((fderiv ℝ (fderiv ℝ Ψ) (u b + T z) (fderiv ℝ u b v) (T 1) : ℝ) +
          I * (fderiv ℝ (fderiv ℝ Ψ) (u b + T z) (fderiv ℝ u b v) (T I) : ℝ)) / 2 := by
      rw [h10.fderiv]
      simp [div_eq_inv_mul, mul_add]
    have h13 (v : ℂ) (hv : ‖v‖ = 1) :
        ‖fderiv ℝ (fun c => ((k 1 c : ℂ) + I * k I c) / 2) b v‖ ≤ D * l := by
      rw [h12, norm_div, norm_ofNat, div_le_iff₀ two_pos]
      refine (norm_add_le_of_le (h11 hv norm_one) ?_).trans_eq (mul_two _).symm
      rw [norm_mul, norm_I, one_mul]
      exact h11 hv norm_I
    rw [(wirtinger_congr h6).1, wirtinger, norm_div, norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_sub_le_of_le (h13 1 norm_one) ?_).trans_eq (mul_two _).symm
    rw [norm_mul, norm_I, one_mul]
    exact h13 I norm_I

/-- The derivatives of the potentials in the zeros and the point are bounded. -/
private theorem exists_norm_fderiv_familyPotential_le (hκ : 0 < κ) (m : ℕ) : ∃ D : ℝ,
    ∀ p : (Fin m → ℂ) × ℂ, ‖fderiv ℝ (familyPotential κ fun i (a : Fin m → ℂ) => a i) p‖ ≤ D ∧
      ‖fderiv ℝ (fderiv ℝ (familyPotential κ fun i (a : Fin m → ℂ) => a i)) p‖ ≤ D := by
  have h1 (i : Fin m) (j : ℕ) (a : Fin m → ℂ) (hj : 1 ≤ j) :
      ‖iteratedFDeriv ℝ j (fun a : Fin m → ℂ => a i) a‖ ≤ 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h1 : fderiv ℝ (fun a : Fin m → ℂ => a i) =
        fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i :=
      funext fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using norm_le_pi_norm v i
    | succ j => simp [iteratedFDeriv_const_of_ne]
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m one_ne_zero
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m two_ne_zero
  refine ⟨max A B, fun p => ⟨?_, ?_⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    exact (hA (fun i => contDiff_apply ℝ ℂ i) (fun i j hj _ => h1 i j p.1 hj) p.2).trans
      (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hB (fun i => contDiff_apply ℝ ℂ i) (fun i j hj _ => h1 i j p.1 hj) p.2).trans
      (le_max_right _ _)

/-- The sheets and their derivatives. -/
private theorem norm_fderiv_roots_le (ha : IsSheets τ φ S a) (hρ : 0 < ρ) (hb : S < b.re) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i, ‖deriv (a i) b‖ ≤ δ) :
    DifferentiableAt ℝ (fun c => (fun i => ρ * a i c, 0) : ℂ → (Fin m → ℂ) × ℂ) b ∧
      ‖fderiv ℝ (fun c => (fun i => ρ * a i c, 0) : ℂ → (Fin m → ℂ) × ℂ) b‖ ≤ ρ * δ := by
  have h1 (i : Fin m) : HasDerivAt (fun c => ρ * a i c) (ρ * deriv (a i) b) b :=
    ((ha.differentiableOn i).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      hb)).hasDerivAt.const_mul _
  have h2 := (hasFDerivAt_pi.2 fun i => (h1 i).complexToReal_fderiv).prodMk
    (hasFDerivAt_const (0 : ℂ) b)
  refine ⟨h2.differentiableAt, h2.fderiv ▸ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v => max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_⟩
  · change ‖(ρ * deriv (a i) b) * v‖ ≤ ρ * δ * ‖v‖
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    gcongr
    exact h i
  · change ‖(0 : ℂ)‖ ≤ ρ * δ * ‖v‖
    rw [norm_zero]
    positivity

/-- A function near the potentials, with its first two derivatives, in the lengths of the end. -/
theorem norm_fderiv_sub_potential_le (hκ : 0 < κ) (ha : IsSheets τ φ S a) (hρ : 0 < ρ)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hb : S < b.re) (z : ℂ) :
    ContDiffAt ℝ 2 (fun p : ℂ × ℂ => g (p.1 / ρ) p.2 -
      potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2) (ρ * b, z) ∧
    ‖fderiv ℝ (fun p : ℂ × ℂ => g (p.1 / ρ) p.2 -
      potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2) (ρ * b, z)‖ ≤ ε ∧
    ‖fderiv ℝ (fderiv ℝ fun p : ℂ × ℂ => g (p.1 / ρ) p.2 -
      potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2) (ρ * b, z)‖ ≤ ε := by
  have h1 := hg.norm_le 1 b z (by norm_num) hb
  have h2 := hg.norm_le 2 b z le_rfl hb
  rw [norm_iteratedFDeriv_one] at h1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  refine ⟨?_, h1, h2⟩
  have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2 - potential κ (sheetPolynomial ρ a p.1) p.2)
      (b, z) := by
    refine (hg.contDiffOn.contDiffAt ((isOpen_end S).mem_nhds hb)).sub ?_
    refine (contDiff_familyPotential (a := fun i (a : Fin m → ℂ) => a i) hκ
      fun i => contDiff_apply ℝ ℂ i).contDiffAt.comp (f := fun p : ℂ × ℂ =>
        ((fun i => ρ * a i p.1, p.2) : (Fin m → ℂ) × ℂ)) (b, z)
      ((contDiffAt_pi.2 fun i => contDiffAt_const.mul
        (ContDiffAt.comp (b, z) ?_ contDiffAt_fst)).prodMk contDiffAt_snd)
    exact ((ha.differentiableOn i).contDiffOn (isOpen_lt continuous_const continuous_re)).contDiffAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hb) |>.restrict_scalars ℝ
  have h4 : ((ρ * b : ℂ) / ρ, z) = (b, z) := by
    rw [mul_div_cancel_left₀ b (ofReal_ne_zero.2 hρ.ne')]
  rw [← h4] at h3
  exact contDiffAt_infty.1 (h3.comp (f := fun p : ℂ × ℂ => (p.1 / (ρ : ℂ), p.2)) (ρ * b, z)
    ((contDiffAt_fst.div_const _).prodMk contDiffAt_snd)) 2

/-- The derivative of the polynomial of a vortex is bounded in terms of its potential. -/
private theorem exists_norm_deriv_mul_exp_le (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, ∀ {P : ℂ[X]},
    P.Monic → P.natDegree = m → ∀ z,
      ‖deriv (fun w => P.eval w) z‖ * Real.exp (potential κ P z) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_exp_potential_le_mul hκ m
  refine ⟨2 * C, fun {P} hP hm z => ?_⟩
  have h1 (w : ℂ) (hw : w ∈ sphere z (1 / 2)) :
      ‖P.eval w‖ ≤ C / Real.exp (potential κ P z) := by
    have h2 := (potential_spec hκ hP).2.norm_le_one w
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    rw [le_div_iff₀ (Real.exp_pos _)]
    calc _ ≤ ‖P.eval w‖ * (C * Real.exp (potential κ P w)) :=
          mul_le_mul_of_nonneg_left (h hP hm (by
            rw [mem_ball, mem_sphere.1 hw]
            norm_num)) (norm_nonneg _)
      _ = C * (‖P.eval w‖ * Real.exp (potential κ P w)) := by ring
      _ ≤ C := mul_le_of_le_one_right hC.le h2
  have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le one_half_pos
    P.differentiable.diffContOnCl h1
  rw [← le_div_iff₀ (Real.exp_pos _)]
  exact h2.trans_eq (by ring)

/-- The derivative of the section. -/
private theorem norm_fderiv_mul_exp_le {F : ℂ → ℂ} {h : ℂ → ℝ} {k : ℝ} (hF : DifferentiableAt ℂ F z)
    (hh : DifferentiableAt ℝ h z) (hk : |h z - k| ≤ 1 / 8) (h1 : ‖F z‖ * Real.exp k ≤ 1) :
    ‖fderiv ℝ (fun w => F w * (Real.exp (h w) : ℂ)) z‖ ≤
      2 * (‖deriv F z‖ * Real.exp k + ‖fderiv ℝ h z‖) := by
  have h2 := hF.hasDerivAt.complexToReal_fderiv.mul
    (ofRealCLM.hasFDerivAt.comp z hh.hasFDerivAt.exp)
  have h3 : Real.exp (h z) ≤ 2 * Real.exp k := by
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_le (hk.trans (by norm_num)))).2
    have h5 := mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left hk zero_le_two))
      (Real.exp_pos k).le
    rw [sub_mul, ← Real.exp_add, sub_add_cancel] at h5
    linarith [Real.exp_pos k]
  refine (congrArg norm h2.fderiv).trans_le ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, mul_add, add_comm]
  refine add_le_add ?_ ?_
  · change ‖(Real.exp (h z) : ℂ)‖ * _ ≤ _
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, norm_one, mul_one]
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left ((ofRealLI.norm_toContinuousLinearMap_comp).trans_le
      ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg
        (Real.exp_pos _).le).trans_le h3) (norm_nonneg _)))) (norm_nonneg _)).trans ?_
    have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (fderiv ℝ h z))
    linarith

/-- The derivative of the section, if the function is close to the potential. -/
theorem exists_norm_fderiv_mul_exp_le (hκ : 0 < κ) (m : ℕ) : ∃ D : ℝ, ∀ {P : ℂ[X]} {g : ℂ → ℝ}
    {z : ℂ}, P.Monic → P.natDegree = m → DifferentiableAt ℝ g z → |g z - potential κ P z| ≤ 1 / 8 →
      ‖fderiv ℝ (fun w => g w - potential κ P w) z‖ ≤ 1 / 8 →
        ‖fderiv ℝ (fun w => P.eval w * (Real.exp (g w) : ℂ)) z‖ ≤ D := by
  obtain ⟨D, hD⟩ := exists_norm_fderiv_familyPotential_le hκ m
  obtain ⟨C, hC⟩ := exists_norm_deriv_mul_exp_le hκ m
  refine ⟨2 * (C + (D + 1 / 8)), fun {P g z} hP hm hg h h' => ?_⟩
  obtain ⟨hp, hα⟩ := potential_spec hκ hP
  replace hp := hp.differentiable (by simp) z
  replace hα := hα.norm_le_one z
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hα
  refine (norm_fderiv_mul_exp_le P.differentiableAt hg h hα).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hC hP hm z) ?_) zero_le_two)
  have h1 : ‖fderiv ℝ (potential κ P) z‖ ≤ D := by
    obtain ⟨a, -, rfl⟩ := exists_roots_eq hP hm
    have h1 := ((contDiff_familyPotential hκ fun i => contDiff_apply ℝ ℂ i).differentiable
      (by simp) (a, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right a z)
    exact (congrArg norm h1.fderiv).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ ℂ)).trans
        (hD _).1))
  have h2 : g = fun w => potential κ P w + (g w - potential κ P w) := funext fun w => by ring
  rw [h2, fderiv_fun_add hp (hg.fun_sub hp)]
  exact norm_add_le_of_le h1 h'

/-- The part of the sheets further out. -/
theorem IsSheets.mono (ha : IsSheets τ φ S a) {S' : ℝ} (h : S ≤ S') : IsSheets τ φ S' a where
  differentiableOn i := (ha.differentiableOn i).mono fun _ hb => h.trans_lt hb
  exists_apply_add := by
    obtain ⟨σ, hσ⟩ := ha.exists_apply_add
    exact ⟨σ, fun i b hb => hσ i b (h.trans_lt hb)⟩
  tendsto := ha.tendsto
  exists_le := by
    obtain ⟨c, hc, h1⟩ := ha.exists_le
    exact ⟨c, hc, fun i j hij b hb => h1 i j hij b (h.trans_lt hb)⟩

theorem IsNearPotential.mono {P : ℂ → ℂ[X]} (hg : IsNearPotential κ ρ τ φ S ε P g) {ε' : ℝ}
    (h : ε ≤ ε') : IsNearPotential κ ρ τ φ S ε' P g :=
  ⟨hg.contDiffOn, hg.apply_add, fun n b z hn hb => (hg.norm_le n b z hn hb).trans h⟩

/-- The polynomials are monic of degree `m`. -/
theorem monic_sheetPolynomial (ρ : ℝ) (a : Fin m → ℂ → ℂ) (b : ℂ) :
    (sheetPolynomial ρ a b).Monic ∧ (sheetPolynomial ρ a b).natDegree = m :=
  ⟨monic_prod_X_sub_C _ _, (natDegree_finsetProd_X_sub_C_eq_card _ _).trans (by simp)⟩

/-- **The section changes slowly along the cylinder**, in comparison with `ρ`. -/
theorem IsSheets.exists_forall_slow (ha : IsSheets τ φ S a) (hκ : 0 < κ) : ∃ D : ℝ, ∀ δ : ℝ,
    0 < δ → ∃ ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧ ∀ (ρ T : ℝ) (g : ℂ → ℂ → ℝ) (b z : ℂ), 1 ≤ ρ → S' ≤ T →
      IsNearPotential κ ρ τ φ T ε (sheetPolynomial ρ a) g → T < b.re →
        (|g b z - potential κ (sheetPolynomial ρ a b) z| ≤ δ ∧
          ‖fderiv ℝ (fun w => g b w - potential κ (sheetPolynomial ρ a b) w) z‖ ≤ δ) ∧
        ‖fderiv ℝ (endSection (sheetPolynomial ρ a) g b) z‖ ≤ D ∧
        ‖fderiv ℝ (fun c => endSection (sheetPolynomial ρ a) g c z) b‖ ≤ δ * ρ ∧
        ‖fderiv ℝ (fun c => g c z) b‖ ≤ δ * ρ ∧
        ‖wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b‖ ≤ δ * ρ := by
  obtain ⟨D, hD⟩ := exists_norm_fderiv_familyPotential_le hκ m
  obtain ⟨C, hC⟩ := exists_norm_fderiv_mul_exp_le hκ m
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0).1
  refine ⟨C, fun δ hδ => ?_⟩
  obtain ⟨S₁, hS₁, hd⟩ := ha.exists_norm_deriv_sheet_le (δ := δ / (8 * (D + 1))) (by positivity)
  obtain ⟨S₂, hS₂, hd'⟩ := ha.exists_norm_deriv_le hκ (δ := δ / 4) (by positivity)
  refine ⟨min (1 / 8) (δ / 8), max S₁ S₂, by positivity, hS₁.trans (le_max_left _ _),
    fun ρ T g b z hρ hT hg hb => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.1 hT
  have ha' := ha.mono (hS₁.trans hT₁)
  obtain ⟨hN, hN1, hN2⟩ := norm_fderiv_sub_potential_le hκ ha' hρ0 hg hb z
  set ε := min (1 / 8) (δ / 8)
  have hε : ε ≤ 1 / 8 := min_le_left _ _
  have hε' : ε ≤ δ / 8 := min_le_right _ _
  obtain ⟨hu, hu'⟩ := norm_fderiv_roots_le ha' hρ0 hb (by positivity) fun i =>
    hd i b (hT₁.trans_lt hb)
  set F : (Fin m → ℂ) × ℂ → ℝ := familyPotential κ fun i (a : Fin m → ℂ) => a i
  set u : ℂ → (Fin m → ℂ) × ℂ := fun c => (fun i => ρ * a i c, 0) with hu0
  have hF (c w : ℂ) : potential κ (sheetPolynomial ρ a c) w =
      F (u c + ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ w) := by
    simp [F, familyPotential, hu0, sheetPolynomial]
  have k1 := norm_wirtinger_comp_add_le (Ψ := F) (T := .inr ℝ (Fin m → ℂ) ℂ) (z := z) hu
    (contDiff_infty.1 (contDiff_familyPotential hκ fun i => contDiff_apply ℝ ℂ i) 2).contDiffAt
    (hD _).1 (hD _).2 hu' (ContinuousLinearMap.norm_inr_le_one ℝ _ ℂ)
  simp only [← hF] at k1
  -- the difference to the potentials
  set H : ℂ × ℂ → ℝ := fun p => g (p.1 / ρ) p.2 - potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2
    with hH
  set L := (ρ : ℂ) • ContinuousLinearMap.inl ℝ ℂ ℂ with hL
  have hH' (c w : ℂ) : H (L c + ContinuousLinearMap.inr ℝ ℂ ℂ w) =
      g c w - potential κ (sheetPolynomial ρ a c) w := by
    have h4 : (ρ * c : ℂ) / ρ = c := mul_div_cancel_left₀ c (ofReal_ne_zero.2 hρ0.ne')
    simp [hH, hL, h4]
  have hL' : ‖fderiv ℝ L b‖ ≤ ρ := by
    rw [L.fderiv, norm_smul, norm_real, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le (ContinuousLinearMap.norm_inl_le_one ℝ ℂ ℂ)
  have h5 : L b + ContinuousLinearMap.inr ℝ ℂ ℂ z = (ρ * b, z) := by simp [hL]
  have k2 := norm_wirtinger_comp_add_le (Ψ := H) (T := .inr ℝ ℂ ℂ) (z := z) (D := ε)
    L.differentiableAt (h5 ▸ hN) (h5 ▸ hN1) (h5 ▸ hN2) hL'
    (ContinuousLinearMap.norm_inr_le_one ℝ ℂ ℂ)
  simp only [hH'] at k2
  have h6 : |g b z - potential κ (sheetPolynomial ρ a b) z| ≤ ε := by
    have h7 := hg.norm_le 0 b z (by norm_num) hb
    rw [norm_iteratedFDeriv_zero] at h7
    rw [← hH' b z, h5]
    exact h7
  have h8 : D * (ρ * (δ / (8 * (D + 1)))) ≤ δ / 8 * ρ := by
    have h9 : D / (D + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    calc _ = D / (D + 1) * (δ / 8 * ρ) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h9
  have h9 : ε * ρ ≤ δ / 8 * ρ := mul_le_mul_of_nonneg_right hε' hρ0.le
  -- the function is the sum of the potential and the difference
  have hgz := differentiableAt_fiber_base hg.contDiffOn hb z
  have h10 : ‖fderiv ℝ (fun c => g c z) b‖ ≤ δ / 4 * ρ := by
    have h11 : (fun c => g c z) = fun c => potential κ (sheetPolynomial ρ a c) z +
        (g c z - potential κ (sheetPolynomial ρ a c) z) := funext fun c => by ring
    rw [h11, fderiv_fun_add k1.2.1.1 k2.2.1.1]
    exact (norm_add_le_of_le k1.2.1.2 k2.2.1.2).trans (by linarith)
  obtain ⟨hPm, hPd⟩ := monic_sheetPolynomial ρ a b
  have hα := (potential_spec hκ hPm).2.norm_le_one z
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hα
  refine ⟨⟨h6.trans (by linarith), k2.1.2.trans (by linarith)⟩,
    hC hPm hPd hgz.1 (h6.trans hε) (k2.1.2.trans hε), ?_, h10.trans ?_, ?_⟩
  · refine (norm_fderiv_mul_exp_le ((ha'.eval_sheetPolynomial ρ).2 b z hb) hgz.2 (h6.trans hε)
      hα).trans ?_
    linarith [hd' ρ b z hρ0 (hT₂.trans_lt hb)]
  · linarith [mul_pos hδ hρ0]
  · have h12 : (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) =ᶠ[𝓝 b] fun c =>
        wirtingerBar (fun w => (potential κ (sheetPolynomial ρ a c) w : ℂ)) z +
          wirtingerBar (fun w => ((g c w - potential κ (sheetPolynomial ρ a c) w : ℝ) : ℂ)) z := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with c hc
      have h12 : DifferentiableAt ℝ (potential κ (sheetPolynomial ρ a c)) z :=
        (potential_spec hκ (monic_sheetPolynomial ρ a c).1).1.differentiable (by simp) z
      have h13 := (differentiableAt_fiber_base hg.contDiffOn hc z).1.fun_sub h12
      have hc {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) :
          DifferentiableAt ℝ (fun w => (f w : ℂ)) z := ofRealCLM.differentiableAt.comp z hf
      rw [← (wirtinger_add (hc h12) (hc h13)).2]
      simp
    rw [(wirtinger_congr h12).1, (wirtinger_add k1.2.2.1 k2.2.2.1).1]
    refine (norm_add_le_of_le k1.2.2.2 k2.2.2.2).trans ?_
    linarith [mul_pos hδ hρ0]

end SeibergWitten.VortexEnd
