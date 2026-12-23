/-
Tests of cusp forms of real weight.
-/
import Canon.NumberTheory.ModularForms.RealWeightCuspForm
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Tests of cusp forms of real weight

For a trivial multiplier and an integer weight the notion is Mathlib's `CuspForm`.  The
discriminant is one of weight `12`, Dedekind's eta function one of weight `1/2` with a multiplier.
A constant, a function that is only invariant, `Δ(2τ)/Δ(τ)`, which has a pole at the cusp `0`, and
any function on the trivial subgroup are none.
-/

namespace ModularForm.RealWeightCuspFormSanity

open Complex Filter Topology UpperHalfPlane Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups Manifold

/-- Property. A cusp form of Mathlib, of integer weight, is a cusp form of that real weight with
trivial multiplier. -/
theorem of_cuspForm (k : ℤ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    IsCuspFormOfRealWeight k Γ (fun _ => 1) F where
  finiteIndex := inferInstance
  mdifferentiable := F.holo'
  transform γ τ := by
    have h := congrFun (F.slash_action_eq' _ (Subgroup.mem_map_of_mem _ γ.2)) τ
    rw [show (mapGL ℝ (γ : SL(2, ℤ))) = ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) from rfl,
      ← SL_slash, SL_slash_apply, zpow_neg,
      mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ (denom_ne_zero _ τ))] at h
    rw [Circle.coe_one, one_mul, Complex.ofReal_intCast, cpow_intCast,
      mul_comm]
    exact h
  zero_at_cusps γ := by
    have hc : IsCusp (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) (Γ : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
      exact ⟨γ, rfl⟩
    have hc' : IsCusp (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) 𝒮ℒ := by
      exact (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ : Subgroup (GL (Fin 2) ℝ))).1 hc
    have h := (OnePoint.isZeroAt_iff_forall_SL2Z hc').1 (F.zero_at_cusps' hc) γ rfl
    refine Tendsto.congr (fun τ => ?_) h
    rw [SL_slash_apply, Complex.ofReal_intCast, ← Int.cast_neg,
      cpow_intCast, mul_comm]
    rfl

/-- Property. With integer weight and trivial multiplier nothing else is a cusp form: the notion
gives Mathlib's one back. -/
theorem exists_cuspForm (k : ℤ) (Γ : Subgroup SL(2, ℤ)) {f : ℍ → ℂ}
    (hf : IsCuspFormOfRealWeight k Γ (fun _ => 1) f) :
    ∃ F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k, ⇑F = f := by
  have := hf.finiteIndex
  refine ⟨⟨⟨f, ?_⟩, hf.mdifferentiable, ?_⟩, rfl⟩
  · intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    funext τ
    have h := hf.transform ⟨γ, hγ⟩ τ
    rw [Circle.coe_one, one_mul, Complex.ofReal_intCast, cpow_intCast] at h
    rw [show (mapGL ℝ γ) = (γ : GL (Fin 2) ℝ) from rfl, ← SL_slash, SL_slash_apply, h,
      zpow_neg, mul_right_comm, mul_inv_cancel₀ (zpow_ne_zero _ (denom_ne_zero _ τ)), one_mul]
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    refine Tendsto.congr (fun τ => ?_) (hf.zero_at_cusps γ)
    rw [SL_slash_apply]
    simp only [Complex.ofReal_intCast, ← Int.cast_neg, cpow_intCast]
    exact mul_comm _ _

/-- Example. The discriminant is a cusp form of weight `12` on the modular group. -/
theorem isCuspFormOfRealWeight_discriminant :
    IsCuspFormOfRealWeight 12 (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1) discriminant := by
  have h0 := CuspForm.discriminant.slash_action_eq'
  have key : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      discriminant (γ • τ) = denom γ τ ^ (12 : ℕ) * discriminant τ := fun γ τ => by
    have h : (discriminant ∣[(12 : ℤ)] γ) τ = discriminant τ :=
      congrFun (h0 _ ⟨γ, rfl⟩) τ
    rw [SL_slash_apply] at h
    rw [← h, zpow_neg, zpow_ofNat]
    field_simp [denom_ne_zero]
  refine ⟨inferInstance, CuspForm.discriminant.holo', fun γ τ => ?_, fun γ => ?_⟩
  · rw [Circle.coe_one, one_mul, show ((12 : ℝ) : ℂ) = ((12 : ℕ) : ℂ) by norm_num, cpow_natCast]
    exact key γ τ
  · refine Tendsto.congr (fun τ => ?_) discriminant_isZeroAtImInfty
    rw [show (-((12 : ℝ) : ℂ)) = -((12 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast, key,
      inv_mul_cancel_left₀ (pow_ne_zero _ (denom_ne_zero _ τ))]

/-- Example. Dedekind's eta function is a cusp form of weight `1/2` on the modular group, with
values of the multiplier among the twenty-fourth roots of unity. -/
theorem exists_isCuspFormOfRealWeight_eta :
    ∃ v : (⊤ : Subgroup SL(2, ℤ)) → Circle, (∀ γ, v γ ^ 24 = 1) ∧
      IsCuspFormOfRealWeight (1 / 2) ⊤ v (fun τ => eta τ) := by
  have hΔ := isCuspFormOfRealWeight_discriminant
  have hη : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : ℍ => eta τ := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (fun z hz =>
      (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt) fun z hz => ?_
    simp [ofComplex_apply_of_im_pos hz]
  set d : SL(2, ℤ) → ℍ → ℂ := fun γ τ => denom γ τ ^ ((1 / 2 : ℝ) : ℂ)
  have hd : ∀ γ τ, d γ τ ^ 24 = denom γ τ ^ (12 : ℕ) := fun γ τ => by
    rw [← cpow_nat_mul, show ((24 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
      cpow_natCast]
  have hd0 : ∀ γ τ, d γ τ ≠ 0 := fun γ τ h => by
    have := hd γ τ
    rw [h, zero_pow (by norm_num)] at this
    exact pow_ne_zero _ (denom_ne_zero _ τ) this.symm
  set r : SL(2, ℤ) → ℍ → ℂ := fun γ τ => eta (γ • τ : ℍ) / (d γ τ * eta τ)
  have hr24 : ∀ γ τ, r γ τ ^ 24 = 1 := fun γ τ => by
    have h := hΔ.transform ⟨γ, trivial⟩ τ
    rw [Circle.coe_one, one_mul, show ((12 : ℝ) : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
      cpow_natCast] at h
    rw [div_pow, mul_pow, hd, div_eq_one_iff_eq
      (mul_ne_zero (pow_ne_zero _ (denom_ne_zero _ τ)) (pow_ne_zero _ (eta_ne_zero τ.2)))]
    exact h
  have hcont : ∀ γ, Continuous (r γ) := fun γ => by
    refine (hη.continuous.comp (continuous_const_smul ((γ : GL (Fin 2) ℝ)))).div ?_
      fun τ => mul_ne_zero (hd0 γ τ) (eta_ne_zero τ.2)
    refine Continuous.mul ?_ hη.continuous
    rcases eq_or_ne (γ 1 0) 0 with hc | hc
    · have e : d γ = fun _ => ((γ 1 1 : ℤ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
        funext τ
        simp [d, denom, hc]
      rw [e]
      exact continuous_const
    · refine Continuous.cpow ?_ continuous_const fun τ => Or.inr ?_
      · unfold denom
        fun_prop
      · simp [denom, hc, τ.im_ne_zero]
  have : ConnectedSpace ℍ := inferInstance
  set τ₀ : ℍ := UpperHalfPlane.I
  have hfin : Set.Finite {z : ℂ | z ^ 24 = 1} :=
    (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 24) (1 : ℂ))).subset fun z hz => by
        simpa [sub_eq_zero] using hz
  have hconst : ∀ γ τ, r γ τ = r γ τ₀ := fun γ τ =>
    isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete (hcont γ).continuousOn
      (fun x _ => hr24 γ x) (Set.mem_univ τ) (Set.mem_univ τ₀)
  have hnorm : ∀ γ, ‖r γ τ₀‖ = 1 := fun γ =>
    Complex.norm_eq_one_of_pow_eq_one (hr24 γ τ₀) (by norm_num)
  refine ⟨fun γ => ⟨r γ τ₀, mem_sphere_zero_iff_norm.2 (hnorm γ)⟩,
    fun γ => Circle.ext ((Circle.coe_pow _ 24).trans (hr24 γ τ₀)), inferInstance, hη, fun γ τ => ?_, fun γ => ?_⟩
  · show eta _ = r γ τ₀ * d γ τ * eta τ
    rw [← hconst γ τ, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hd0 γ τ) (eta_ne_zero τ.2))]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := ((tendsto_zero_iff_norm_tendsto_zero.1 (hΔ.zero_at_cusps γ)).rpow_const
      (p := (24 : ℝ)⁻¹) (Or.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num)] at h
    refine h.congr fun τ => ?_
    have e : denom γ τ ^ (-((12 : ℝ) : ℂ)) * discriminant (γ • τ) =
        (denom γ τ ^ (-((1 / 2 : ℝ) : ℂ)) * eta (γ • τ : ℍ)) ^ 24 := by
      rw [mul_pow, ← cpow_nat_mul, show ((24 : ℕ) : ℂ) * -((1 / 2 : ℝ) : ℂ) = -((12 : ℝ) : ℂ) by
        norm_num]
      rfl
    rw [e, norm_pow, ← Real.rpow_natCast _ 24, ← Real.rpow_mul (norm_nonneg _)]
    norm_num

/-- Property. A cusp form that is not zero has one multiplier, and the transformation law forces
the consistency of the multiplier. -/
theorem multiplier_unique {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {v v' : Γ → Circle} {f : ℍ → ℂ}
    (hf : IsCuspFormOfRealWeight w Γ v f) (hf' : IsCuspFormOfRealWeight w Γ v' f) {τ : ℍ}
    (hτ : f τ ≠ 0) : v = v' := by
  funext γ
  have h := (hf.transform γ τ).symm.trans (hf'.transform γ τ)
  rw [mul_assoc, mul_assoc] at h
  exact Circle.ext (mul_right_cancel₀ (mul_ne_zero (by simp [denom_ne_zero]) hτ) h)

/-- Property. In weight `1/2` the multiplier of a cusp form that is not zero is `-i` at `-1`: the
principal power of `-1` is `i`.  Dedekind's eta function is one. -/
theorem multiplier_neg_one {v : (⊤ : Subgroup SL(2, ℤ)) → Circle} {f : ℍ → ℂ}
    (hf : IsCuspFormOfRealWeight (1 / 2) ⊤ v f) {τ : ℍ} (hτ : f τ ≠ 0) :
    (v ⟨-1, trivial⟩ : ℂ) = -Complex.I := by
  have h := hf.transform ⟨-1, trivial⟩ τ
  have hs : (-1 : SL(2, ℤ)) • τ = τ := by
    ext
    simp
  have hd : denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by simp [denom]
  have hp : (-1 : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    rw [show (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  simp only [hs, hd, hp] at h
  have h1 : (v ⟨-1, trivial⟩ : ℂ) * Complex.I = 1 :=
    mul_right_cancel₀ hτ (h.symm.trans (one_mul _).symm)
  linear_combination (-Complex.I) * h1 + (v ⟨-1, trivial⟩ : ℂ) * I_sq

/-- Non-example. A nonzero constant is no cusp form of weight `0`. -/
theorem not_isCuspFormOfRealWeight_one (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsCuspFormOfRealWeight 0 Γ v (fun _ => 1) := fun h => by
  have h1 := h.zero_at_cusps 1
  simp at h1

/-- Non-example. On the trivial subgroup, of infinite index, the zero function is no cusp form. -/
theorem not_isCuspFormOfRealWeight_bot (w : ℝ) (v : (⊥ : Subgroup SL(2, ℤ)) → Circle) :
    ¬ IsCuspFormOfRealWeight w (⊥ : Subgroup SL(2, ℤ)) v (fun _ => 0) := fun h => by
  have hinf : Infinite SL(2, ℤ) := Infinite.of_injective (fun n : ℤ => ModularGroup.T ^ n)
    fun m n hmn => by
      have := congrArg (fun g : SL(2, ℤ) => g.1 0 1) hmn
      simpa [ModularGroup.coe_T_zpow] using this
  exact h.finiteIndex.index_ne_zero (by simp [Subgroup.index_bot, Nat.card_eq_zero_of_infinite])

/-- The point `2τ` of the upper half-plane. -/
def double (τ : ℍ) : ℍ :=
  ⟨2 * τ, by
    rw [Complex.mul_im]
    simpa using τ.im_pos⟩

/-- Property. `Δ(2τ)/Δ(τ)` is holomorphic, is invariant under `Γ₀(2)` and tends to `0` at `i∞`. -/
theorem ratio_properties :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => discriminant (double τ) / discriminant τ) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma0 2, ∀ τ : ℍ,
        discriminant (double (γ • τ)) / discriminant (γ • τ) =
          discriminant (double τ) / discriminant τ) ∧
      Tendsto (fun τ => discriminant (double τ) / discriminant τ) atImInfty (𝓝 0) := by
  have hΔ := isCuspFormOfRealWeight_discriminant
  refine ⟨?_, fun γ hγ τ => ?_, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z : ℂ => eta (2 * z) ^ 24 / eta z ^ 24) (fun z hz => ?_)
      fun z hz => ?_
    · have hz2 : 0 < (2 * z).im := by
        simpa [Complex.mul_im] using hz
      exact ((((differentiableAt_eta_of_mem_upperHalfPlaneSet hz2).comp z
        (differentiableAt_id.const_mul 2)).pow 24).div
          ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24)
          (pow_ne_zero 24 (eta_ne_zero hz))).differentiableWithinAt
    · simp [double, discriminant, ofComplex_apply_of_im_pos hz]
  · obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    have hdet := γ.2
    rw [Matrix.det_fin_two, hc] at hdet
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, 2 * γ 0 1; c, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      push_cast at hdet
      linear_combination hdet⟩
    have e : double (γ • τ) = δ • double τ := by
      refine UpperHalfPlane.ext ?_
      show 2 * ((γ • τ : ℍ) : ℂ) = _
      rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
        show ((double τ : ℍ) : ℂ) = 2 * τ from rfl]
      simp [δ, hc]
      ring
    have h1 := hΔ.transform ⟨γ, trivial⟩ τ
    have h2 := hΔ.transform ⟨δ, trivial⟩ (double τ)
    rw [Circle.coe_one, one_mul, show ((12 : ℝ) : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
      cpow_natCast] at h1 h2
    have hd : denom δ (double τ) = denom γ τ := by
      rw [ModularGroup.denom_apply, ModularGroup.denom_apply,
        show ((double τ : ℍ) : ℂ) = 2 * τ from rfl]
      simp [δ, hc]
      ring
    rw [e, h1, h2, hd, mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ τ))]
  · have hP := tendsto_atImInfty_tprod_one_sub_eta_q_pow
    have hdouble : Tendsto double atImInfty atImInfty := by
      refine tendsto_comap_iff.2 (tendsto_atTop_mono' _ ?_
        (tendsto_comap (f := UpperHalfPlane.im) (x := atTop)))
      filter_upwards with τ
      change (τ : ℂ).im ≤ (2 * (τ : ℂ)).im
      simp [Complex.mul_im]
      linarith [τ.im_pos]
    have h := (UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) zero_lt_one).mul
      ((hP.comp hdouble).div hP one_ne_zero)
    rw [zero_mul] at h
    refine h.congr fun τ => ?_
    have hq : Function.Periodic.qParam 1 (double τ : ℂ) = Function.Periodic.qParam 1 τ ^ 2 := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      simp [double]
      ring
    have hq0 := Function.Periodic.qParam_ne_zero (h := (1 : ℝ)) (τ : ℂ)
    rw [discriminant_eq_q_prod, discriminant_eq_q_prod, hq]
    simp only [Function.comp_apply, Pi.div_apply]
    field_simp

/-- Non-example. `Δ(2τ)/Δ(τ)` is invariant under `Γ₀(2)` and tends to `0` at `i∞`, and it is no cusp
form: it does not vanish at the cusp `0`. -/
theorem not_isCuspFormOfRealWeight_ratio :
    ¬ IsCuspFormOfRealWeight 0 (CongruenceSubgroup.Gamma0 2) (fun _ => 1)
      (fun τ => discriminant (double τ) / discriminant τ) := fun h => by
  have hΔ := isCuspFormOfRealWeight_discriminant
  set P : ℍ → ℂ := fun τ => ∏' n, (1 - eta_q n τ) ^ 24
  have hP : Tendsto P atImInfty (𝓝 1) := tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have hdouble : Tendsto double atImInfty atImInfty := by
    refine tendsto_comap_iff.2 (tendsto_atTop_mono' _ ?_
      (tendsto_comap (f := UpperHalfPlane.im) (x := atTop)))
    filter_upwards with τ
    have e : (double τ).im = 2 * τ.im := by
      show (2 * (τ : ℂ)).im = 2 * τ.im
      rw [Complex.mul_im, show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl, zero_mul,
        add_zero]
      rfl
    change τ.im ≤ (double τ).im
    linarith [τ.im_pos]
  have key : ∀ τ : ℍ, discriminant (double (ModularGroup.S • double τ)) /
      discriminant (ModularGroup.S • double τ) * Function.Periodic.qParam 1 τ =
        (2 : ℂ)⁻¹ ^ 12 * (P τ / P (double τ)) := fun τ => by
    have e : double (ModularGroup.S • double τ) = ModularGroup.S • τ := by
      refine UpperHalfPlane.ext ?_
      rw [modular_S_smul, modular_S_smul]
      simp [double]
      field_simp
    have hS : ∀ z : ℍ, discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * discriminant z :=
      fun z => by
        have h1 := hΔ.transform ⟨ModularGroup.S, trivial⟩ z
        rw [Circle.coe_one, one_mul, show ((12 : ℝ) : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
          cpow_natCast] at h1
        simpa using h1
    rw [e, hS, hS, discriminant_eq_q_prod, discriminant_eq_q_prod]
    have hq : Function.Periodic.qParam 1 (double τ : ℂ) = Function.Periodic.qParam 1 τ ^ 2 := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      simp [double]
      ring
    rw [hq]
    have hτ : (τ : ℂ) ≠ 0 := ne_zero τ
    have hq0 := Function.Periodic.qParam_ne_zero (h := (1 : ℝ)) (τ : ℂ)
    show (τ : ℂ) ^ 12 * (_ * P τ) / (((double τ : ℍ) : ℂ) ^ 12 * (_ * P (double τ))) * _ = _
    rw [show ((double τ : ℍ) : ℂ) = 2 * τ from rfl, mul_pow]
    field_simp
  have hneg : Tendsto (fun τ : ℍ => (2 : ℂ)⁻¹ ^ 12 * (P τ / P (double τ))) atImInfty
      (𝓝 ((2 : ℂ)⁻¹ ^ 12)) := by
    have h1 := (hP.div (hP.comp hdouble) one_ne_zero).const_mul ((2 : ℂ)⁻¹ ^ 12)
    rwa [div_one, mul_one] at h1
  have h0 := ((h.zero_at_cusps ModularGroup.S).comp hdouble).mul
    (UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) zero_lt_one)
  rw [mul_zero] at h0
  refine pow_ne_zero 12 (inv_ne_zero two_ne_zero) (tendsto_nhds_unique hneg (h0.congr fun τ => ?_))
  rw [← key τ]
  simp

open Classical in
/-- Non-example. The indicator of the orbit of `i` is invariant and is zero high up, and it is no
cusp form, as it is not holomorphic. -/
theorem not_isCuspFormOfRealWeight_orbit :
    ¬ IsCuspFormOfRealWeight 0 (⊤ : Subgroup SL(2, ℤ)) (fun _ => 1)
      (fun τ => if τ ∈ MulAction.orbit SL(2, ℤ) UpperHalfPlane.I then 1 else 0) := fun h => by
  set f : ℍ → ℂ := fun τ => if τ ∈ MulAction.orbit SL(2, ℤ) UpperHalfPlane.I then 1 else 0
  have hpos : ∀ n : ℕ, 0 < (((1 : ℝ) + 1 / (n + 1) : ℝ) * Complex.I : ℂ).im := fun n => by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_one, zero_mul, add_zero]
    positivity
  set u : ℕ → ℍ := fun n => ⟨((1 : ℝ) + 1 / (n + 1) : ℝ) * Complex.I, hpos n⟩
  have hu : ∀ n, (u n).im = 1 + 1 / (n + 1) := fun n => by
    simp only [u, UpperHalfPlane.im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
  have hlim : Tendsto u atTop (𝓝 UpperHalfPlane.I) := by
    rw [isOpenEmbedding_coe.toIsInducing.tendsto_nhds_iff]
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h1
    simpa [u, Function.comp_def] using ((continuous_ofReal.tendsto _).comp h1).mul_const Complex.I
  have h0 : ∀ n, f (u n) = 0 := fun n => if_neg <| by
    rintro ⟨γ, hγ⟩
    have h2 := congrArg UpperHalfPlane.im hγ
    rw [ModularGroup.im_smul_eq_div_normSq, hu] at h2
    have hle : (1 : ℝ) ≤ normSq (denom γ UpperHalfPlane.I) := by
      have e : normSq (denom γ UpperHalfPlane.I) =
          (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by simp [denom, normSq_apply]; ring
      rw [e]
      have hdet := γ.2
      rw [Matrix.det_fin_two] at hdet
      have : 1 ≤ (γ 1 0) ^ 2 + (γ 1 1) ^ 2 := by
        by_contra h3
        have hc : γ 1 0 = 0 := by nlinarith
        have hd : γ 1 1 = 0 := by nlinarith
        rw [hc, hd] at hdet
        simp at hdet
      exact_mod_cast this
    have h4 : UpperHalfPlane.I.im / normSq (denom γ UpperHalfPlane.I) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le one_pos hle)).2 (by simpa using hle)
    have h5 : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  have h6 := (h.mdifferentiable.continuous.tendsto UpperHalfPlane.I).comp hlim
  have h7 : f UpperHalfPlane.I = 1 := if_pos (MulAction.mem_orbit_self _)
  rw [show f UpperHalfPlane.I = 1 from h7] at h6
  exact one_ne_zero (tendsto_nhds_unique h6 (tendsto_const_nhds.congr fun n => (h0 n).symm))

end ModularForm.RealWeightCuspFormSanity
