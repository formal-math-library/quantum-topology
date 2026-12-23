/-
The recursion of Eynard and Orantin at a ramification point, in a square root coordinate.
-/
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists
import Canon.Lemmas.TopologicalRecursion.Symmetry.LaurentGerm
import Canon.Lemmas.TopologicalRecursion.Symmetry.RootCoordinate

/-!
# The recursion in a square root coordinate

In the residues of the recursion only the even parts of the one-forms matter.

## Main definition

* `TopologicalRecursion.Symmetry.FormParts`: the even part of a one-form at a ramification point.

## Main results

* `TopologicalRecursion.Symmetry.hasCircleResidue_kernel_mul`: the residue of the recursion with a
  product of two one-forms.
* `TopologicalRecursion.Symmetry.hasCircleResidue_kernel_bergman`: the residue with the Bergman
  kernel.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Filter HahnSeries EynardOrantin
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  (S : EynardOrantin.SpectralCurve x ℓ A B d)

/-- The one-form `φ` has the even part `P` at the ramification point `a`, and its odd part is
regular. -/
def FormParts (a : S.ramification) (φ : X → ℂ) (P : LaurentSeries ℂ) : Prop :=
  ∃ Q, HasParts (rootCoeff S a φ) P Q

/-- The series of the denominator of the recursion kernel. -/
def kernelSeries (a : S.ramification) : PowerSeries ℂ :=
  PowerSeries.mk fun m => residue (fun ζ => ζ ^ 2 / (chartIntegral S.dv a (rootParam S a (-ζ))
    (rootParam S a ζ) * rootCoeff S a S.du ζ) / ζ ^ (2 * m + 1)) 0

/-- The series of the integral of the Bergman kernel between conjugate points. -/
def integralSeries (a : S.ramification) (p : X) : PowerSeries ℂ :=
  PowerSeries.mk fun m => evenForm S (a, m) p / (2 * (m : ℂ) + 1)

variable {S} {a : S.ramification} {p : X} {φ φ' : X → ℂ} {P P' : LaurentSeries ℂ}

namespace FormParts

theorem add (h : FormParts S a φ P) (h' : FormParts S a φ' P') :
    FormParts S a (fun q => φ q + φ' q) (P + P') := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q', hQ'⟩ := h'
  refine ⟨Q + Q', (hQ.add hQ').congr (.of_forall fun ζ => ?_)⟩
  simp only [rootCoeff, chartCoeff]
  ring

theorem const_mul (r : ℂ) (h : FormParts S a φ P) :
    FormParts S a (fun q => r * φ q) (C r * P) := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨PowerSeries.C r * Q, (hQ.const_mul r).congr (.of_forall fun ζ => ?_)⟩
  simp only [rootCoeff, chartCoeff]
  ring

theorem zero : FormParts S a (fun _ => 0) 0 := by
  have h := (HasParts.const 0).congr (f' := rootCoeff S a fun _ => 0) (.of_forall fun ζ => by
    simp [rootCoeff, chartCoeff])
  exact ⟨0, by rwa [map_zero] at h⟩

theorem sum {κ : Type*} (s : Finset κ) {φ : κ → X → ℂ} {P : κ → LaurentSeries ℂ}
    (h : ∀ i ∈ s, FormParts S a (φ i) (P i)) :
    FormParts S a (fun q => ∑ i ∈ s, φ i q) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Only the values off the ramification points matter. -/
theorem congr (h : FormParts S a φ P) (h' : ∀ q ∉ S.ramification, φ' q = φ q) :
    FormParts S a φ' P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, hQ.congr ?_⟩
  filter_upwards [eventually_rootParam_notMem S a] with ζ hζ
  rw [rootCoeff, rootCoeff, chartCoeff, chartCoeff, h' _ hζ]

end FormParts

/-- **The even part of the one-forms** at the ramification points. -/
theorem formParts_evenForm (j : S.ramification × ℕ) (a : S.ramification) :
    FormParts S a (evenForm S j) (field (regularCoeff S) j a) := by
  classical
  obtain ⟨b, m⟩ := j
  obtain ⟨ρ, E, hE⟩ := exists_isRegularPart S b a
  have h1 := HasParts.of_analyticAt (hE.analyticAt (2 * m))
  have h2 : (PowerSeries.mk fun n => PowerSeries.coeff (2 * n)
      (taylorSeries fun ζ => taylorCoeff 0 (2 * m) (E ζ))) =
        PowerSeries.mk fun n => regularCoeff S (b, m) (a, n) :=
    PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hE.regularCoeff_eq]
      exact PowerSeries.coeff_mk _ _
  have h3 := hE.eventually_evenForm m
  rw [h2] at h1
  rw [field]
  split_ifs at h3 ⊢ with hba
  · have h4 := (((HasParts.inv_pow (m + 1)).const_mul (2 * (m : ℂ) + 1)).add h1).congr h3
    rw [C_apply, single_mul_single, zero_add, mul_one, Nat.cast_succ, neg_add'] at h4
    exact ⟨_, h4⟩
  · exact ⟨_, by simpa using h1.congr (by simpa using h3)⟩

/-- **The even part of the Bergman kernel.** -/
theorem formParts_bergman (a : S.ramification) (hp : p ∉ S.ramification) :
    FormParts S a (S.bergman p)
      (ofPowerSeries ℤ ℂ (PowerSeries.mk fun m => evenForm S (a, m) p)) :=
  ⟨_, HasParts.of_analyticAt (analyticAt_rootCoeff_bergman hp)⟩

/-- A primitive of a one-form in the square root coordinate. -/
theorem exists_primitive (h : AnalyticAt ℂ (chartCoeff φ a) (extChartAt 𝓘(ℂ) a.1 a.1)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ deriv H =ᶠ[𝓝 0] rootCoeff S a φ ∧ ∀ᶠ ζ in 𝓝 0,
      chartIntegral φ a (rootParam S a (-ζ)) (rootParam S a ζ) = H ζ - H (-ζ) := by
  obtain ⟨G, hG, h1, h2⟩ := exists_valueDiff_eq_sub h
  have hψ := analyticAt_rootParam S a
  have hlim := tendsto_rootParam S a
  have hlim' : Tendsto (fun ζ => rootParam S a (-ζ)) (𝓝 0) (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) :=
    hlim.comp (Continuous.tendsto' continuous_neg _ _ neg_zero)
  refine ⟨fun ζ => G (rootParam S a ζ), AnalyticAt.fun_comp (rootParam_zero S a ▸ hG) hψ, ?_,
    (hlim.prodMk_nhds hlim').eventually h2⟩
  filter_upwards [hlim.eventually h1, hlim.eventually hG.eventually_analyticAt,
    hψ.eventually_analyticAt] with ζ e1 e2 e3
  exact (e2.differentiableAt.hasDerivAt.comp ζ e3.differentiableAt.hasDerivAt).deriv.trans
    (congrArg (· * _) e1)

/-- The series of the integral of the Bergman kernel between conjugate points. -/
theorem hasLaurent_integral (hp : p ∉ S.ramification) :
    HasLaurent (fun ζ => chartIntegral (S.bergman p) a (rootParam S a (-ζ)) (rootParam S a ζ) / 2)
      (single 1 1 * sq (ofPowerSeries ℤ ℂ (integralSeries S a p))) := by
  obtain ⟨H, hH, h1, h2⟩ := exists_primitive (S := S) (a := a)
    (S.isNormalised.analyticAt a p fun h => hp (h ▸ a.2))
  have h3 : (PowerSeries.mk fun m => PowerSeries.coeff (2 * m + 1) (taylorSeries H)) =
      integralSeries S a p := PowerSeries.ext fun m => by
    have h4 := congrArg (PowerSeries.coeff (2 * m)) (taylorSeries_deriv H)
    rw [PowerSeries.coeff_derivative, taylorSeries_congr h1, Nat.cast_mul, Nat.cast_ofNat] at h4
    have h5 : 2 * (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
    rw [PowerSeries.coeff_mk, integralSeries, PowerSeries.coeff_mk, evenForm, h4,
      mul_div_cancel_right₀ _ h5]
  have h4 := (HasParts.of_analyticAt hH).const_mul_add (1 / 2) (-1 / 2)
  norm_num at h4
  rw [h3] at h4
  refine h4.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with ζ h5
  rw [h5]
  ring

/-- The series of the denominator of the recursion kernel. -/
theorem hasLaurent_denominator (a : S.ramification) :
    HasLaurent (fun ζ => ζ ^ 2 / (chartIntegral S.dv a (rootParam S a (-ζ)) (rootParam S a ζ) *
      rootCoeff S a S.du ζ)) (sq (ofPowerSeries ℤ ℂ (kernelSeries S a))) := by
  obtain ⟨H, hH, h1, h2⟩ := exists_primitive (S := S) (SpectralCurve.analyticAt_dv a.2)
  obtain ⟨κ, hκ, h3⟩ := exists_rootCoeff_du S a
  have h4 : deriv H 0 ≠ 0 := by
    rw [h1.self_of_nhds, rootCoeff, deriv_rootParam_zero, mul_one, rootParam_zero, chartCoeff_self]
    exact S.dv_ne_zero a.2
  set D : ℂ → ℂ := fun ζ => H ζ - H (-ζ) with hD
  have h0 : AnalyticAt ℂ (fun ζ => H (-ζ)) 0 :=
    AnalyticAt.fun_comp (by simpa using hH) analyticAt_id.neg
  have h5 : AnalyticAt ℂ D 0 := hH.fun_sub h0
  have h6 : deriv D 0 = 2 * deriv H 0 := by
    rw [hD, deriv_fun_sub hH.differentiableAt h0.differentiableAt, deriv_comp_neg, neg_zero]
    ring
  have h7 : ∀ ζ, ζ * dslope D 0 ζ = D ζ := fun ζ => by
    simpa [hD] using sub_smul_dslope D 0 ζ
  have h8 : ∀ ζ, dslope D 0 (-ζ) = dslope D 0 ζ := fun ζ => by
    rcases eq_or_ne ζ 0 with rfl | hζ
    · rw [neg_zero]
    · refine mul_left_cancel₀ hζ ?_
      rw [h7, ← neg_inj, ← neg_mul, h7, hD]
      simp
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun ζ => (κ * dslope D 0 ζ)⁻¹ := ⟨_, rfl⟩
  have h9 : AnalyticAt ℂ f 0 := hf ▸ (analyticAt_const.fun_mul (analyticAt_dslope_self h5)).fun_inv
    (mul_ne_zero hκ (by rw [dslope_same, h6]; exact mul_ne_zero two_ne_zero h4))
  have h10 : ∀ᶠ ζ in 𝓝[≠] 0, ζ ^ 2 / (chartIntegral S.dv a (rootParam S a (-ζ)) (rootParam S a ζ) *
      rootCoeff S a S.du ζ) = f ζ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds h3,
      self_mem_nhdsWithin] with ζ e2 e3 (hζ : ζ ≠ 0)
    have e4 : D ζ * (κ * ζ) = ζ ^ 2 * (κ * dslope D 0 ζ) := by
      rw [← h7]
      ring
    rw [e2, e3, hf, e4, div_mul_eq_div_div, div_self (pow_ne_zero 2 hζ), one_div]
  have h11 : (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries f)) =
      kernelSeries S a := PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_mk, kernelSeries, PowerSeries.coeff_mk, coeff_taylorSeries h9]
    refine residue_congr ?_
    filter_upwards [h10] with ζ e
    rw [e]
  have h12 := (HasParts.of_analyticAt h9).const_mul_add (1 / 2) (1 / 2)
  norm_num at h12
  rw [h11] at h12
  refine h12.congr ?_
  filter_upwards [h10] with ζ e
  have e1 : f (-ζ) = f ζ := by simp only [hf, h8]
  rw [e, e1]
  ring

variable (S a p) in
/-- The recursion kernel in the square root coordinate, times the derivative of the conjugation. -/
def rootFactor (ζ : ℂ) : ℂ :=
  chartIntegral (S.bergman p) a (rootParam S a (-ζ)) (rootParam S a ζ) / 2 /
    (chartIntegral S.dv a (rootParam S a (-ζ)) (rootParam S a ζ) * rootCoeff S a S.du ζ)

theorem hasLaurent_rootFactor (hp : p ∉ S.ramification) : HasLaurent (rootFactor S a p)
    (single (-1) 1 * sq (ofPowerSeries ℤ ℂ (kernelSeries S a * integralSeries S a p))) := by
  have h1 := ((hasLaurent_integral (a := a) hp).mul (hasLaurent_denominator (S := S) a)).mul
    (.inv_pow 2)
  have h2 : (single 1 1 * single (-(2 : ℕ) : ℤ) 1 : LaurentSeries ℂ) = single (-1) 1 := by
    rw [single_mul_single]
    norm_num
  convert h1.congr (f' := rootFactor S a p) ?_ using 1
  · rw [map_mul, map_mul, ← h2]
    ring
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
    rw [rootFactor]
    field_simp

/-- A residue in another coordinate. -/
theorem hasCircleResidue_comp_mul_deriv {ψ F : ℂ → ℂ} {b c : ℂ} (hψ : AnalyticAt ℂ ψ b)
    (h0 : ψ b = c) (h1 : deriv ψ b ≠ 0) (hF : MeromorphicAt (fun ζ => F (ψ ζ) * deriv ψ ζ) b) :
    HasCircleResidue F c (residue (fun ζ => F (ψ ζ) * deriv ψ ζ) b) := by
  obtain ⟨τ, h2, h3, h4, -, h5⟩ := exists_localInverse hψ h1
  rw [h0] at h2 h3 h4 h5
  have h6 : AnalyticAt ℂ (fun z => deriv ψ (τ z)) c := AnalyticAt.fun_comp (h3.symm ▸ hψ.deriv) h2
  have h7 : MeromorphicAt F c := by
    refine ((MeromorphicAt.comp_analyticAt (h3.symm ▸ hF) h2).fun_div h6.meromorphicAt).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds
      (h6.continuousAt.eventually_ne (h3.symm ▸ h1))] with z e1 e2
    rw [Function.comp_apply, e1, mul_div_cancel_right₀ _ e2]
  rw [residue_comp_mul_deriv hψ h0 h1 h7]
  exact hasCircleResidue_residue h7

/-- The residue of the recursion in the square root coordinate. -/
theorem hasCircleResidue_kernel {Φ : ℂ → ℂ → ℂ} {f : ℂ → ℂ} (hp : p ∉ S.ramification)
    (hf : MeromorphicAt f 0) (h : ∀ᶠ ζ in 𝓝[≠] 0, Φ (rootParam S a ζ) (rootParam S a (-ζ)) *
      (deriv (rootParam S a) ζ * deriv (rootParam S a) (-ζ)) = f ζ) :
    HasCircleResidue (fun z => S.kernel a p z * deriv (S.conj a) z * Φ z (S.conj a z))
      (extChartAt 𝓘(ℂ) a.1 a.1) (residue (fun ζ => rootFactor S a p ζ * f ζ) 0) := by
  have hψ := analyticAt_rootParam S a
  have hlim := tendsto_rootParam S a
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' continuous_neg _ _ neg_zero
  have h1 := eventually_conj_rootParam S a
  have h2 : ∀ᶠ ζ in 𝓝 0, deriv (S.conj a) (rootParam S a ζ) * deriv (rootParam S a) ζ =
      -deriv (rootParam S a) (-ζ) := by
    filter_upwards [h1.eventually_nhds, hψ.eventually_analyticAt,
      hneg.eventually hψ.eventually_analyticAt,
      hlim.eventually (S.isDeckInvolution_conj a a.2).2.1.eventually_analyticAt] with ζ e1 e2 e3 e4
    have e5 := (e4.differentiableAt.hasDerivAt.comp ζ e2.differentiableAt.hasDerivAt).deriv
    rw [← e5, ← deriv_comp_neg]
    exact EventuallyEq.deriv_eq e1
  have h3 : ∀ᶠ ζ in 𝓝[≠] 0, S.kernel a p (rootParam S a ζ) * deriv (S.conj a) (rootParam S a ζ) *
      Φ (rootParam S a ζ) (S.conj a (rootParam S a ζ)) * deriv (rootParam S a) ζ =
        rootFactor S a p ζ * f ζ := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds (hψ.deriv.continuousAt.eventually_ne
        (deriv_rootParam_zero S a ▸ one_ne_zero))] with ζ e e1 e2 e3
    rw [← e, rootFactor, SpectralCurve.kernel, e1, rootCoeff, ← neg_eq_iff_eq_neg.2 e2]
    field_simp
  have h4 := hasCircleResidue_comp_mul_deriv (F := fun z => S.kernel a p z * deriv (S.conj a) z *
    Φ z (S.conj a z)) hψ (rootParam_zero S a) (deriv_rootParam_zero S a ▸ one_ne_zero)
      (((hasLaurent_rootFactor hp).meromorphicAt.fun_mul hf).congr (h3.mono fun ζ e => e.symm))
  rwa [residue_congr h3] at h4

/-- **The residue of the recursion** with a product of two one-forms. -/
theorem hasCircleResidue_kernel_mul (hp : p ∉ S.ramification) (h : FormParts S a φ P)
    (h' : FormParts S a φ' P') :
    HasCircleResidue (fun z => S.kernel a p z * deriv (S.conj a) z *
      (chartCoeff φ a z * chartCoeff φ' a (S.conj a z))) (extChartAt 𝓘(ℂ) a.1 a.1)
        ((ofPowerSeries ℤ ℂ (kernelSeries S a * integralSeries S a p) * (P * P')).coeff 0) := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q', hQ'⟩ := h'
  rw [← HasParts.residue_mul (hasLaurent_rootFactor hp) hQ hQ']
  refine hasCircleResidue_kernel (Φ := fun z w => chartCoeff φ a z * chartCoeff φ' a w) hp
    (hQ.1.mul hQ'.2).meromorphicAt (.of_forall fun ζ => ?_)
  rw [rootCoeff, rootCoeff]
  ring

/-- **The residue of the recursion** with the Bergman kernel at conjugate points. -/
theorem hasCircleResidue_kernel_bergman (hp : p ∉ S.ramification) :
    HasCircleResidue (fun z => S.kernel a p z * deriv (S.conj a) z *
      chartCoeff₂ S.bergman a z (S.conj a z)) (extChartAt 𝓘(ℂ) a.1 a.1)
        ((ofPowerSeries ℤ ℂ (kernelSeries S a * integralSeries S a p) *
          (single (-1) (1 / 4) + single 0 (regularCoeff S (a, 0) (a, 0)))).coeff 0) := by
  obtain ⟨ρ, E, hE⟩ := exists_isRegularPart S a a
  have h1 := ((HasParts.inv_pow 1).const_mul (1 / 4)).add (HasParts.of_analyticAt hE.analyticAt_neg)
  have h2 := HasParts.residue_mul (hasLaurent_rootFactor (a := a) hp) h1 (HasParts.const 1)
  have h3 := hasCircleResidue_kernel (a := a) (Φ := chartCoeff₂ S.bergman a) hp h1.1.meromorphicAt
    hE.eventually_chartCoeff₂
  simp only [mul_one] at h2
  rw [h2] at h3
  convert h3 using 1
  have h4 : regularCoeff S (a, 0) (a, 0) = PowerSeries.constantCoeff
      (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries fun ζ => E ζ (-ζ))) := by
    rw [hE.regularCoeff_eq, mul_zero, taylorCoeff_zero, taylorCoeff_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, neg_zero]
  rw [C.map_one, mul_one, C_apply, single_mul_single, zero_add, mul_one, Nat.cast_one, mul_add,
    mul_add, coeff_add, coeff_add, coeff_mul_single_zero, ← map_mul (ofPowerSeries ℤ ℂ),
    ← Nat.cast_zero, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff, h4,
    PowerSeries.coeff_zero_eq_constantCoeff, ← map_mul PowerSeries.constantCoeff]

end TopologicalRecursion.Symmetry
