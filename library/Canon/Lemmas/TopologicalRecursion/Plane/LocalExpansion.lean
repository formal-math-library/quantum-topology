/-
The residues of the recursion of Eynard and Orantin in genus zero.
-/
import Canon.Lemmas.TopologicalRecursion.Plane.RootCoordinates

/-!
# The residues of the recursion in genus zero

In the residues of the recursion only the even parts of the one-forms in a square root coordinate
matter.

## Main definition

* `TopologicalRecursion.Plane.RootCoordinates.FormParts`: the even part of a one-form at a
  ramification point.

## Main results

* `TopologicalRecursion.Plane.RootCoordinates.hasCircleResidue_kernel_mul`: the residue of the
  recursion with a product of two one-forms.
* `TopologicalRecursion.Plane.RootCoordinates.hasCircleResidue_kernel_bergman`: the residue with the
  Bergman kernel.
-/

noncomputable section

namespace TopologicalRecursion.Plane.RootCoordinates

open Filter HahnSeries Symmetry
open scoped Topology

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} (C : RootCoordinates dx R σ)

/-- The one-form `φ` has the even part `P` at the ramification point `a`, and its odd part is
regular. -/
def FormParts (a : R) (φ : ℂ → ℂ) (P : LaurentSeries ℂ) : Prop :=
  ∃ Q, HasParts (C.formCoeff a φ) P Q

variable (dy) in
/-- The denominator of the recursion kernel in the square root coordinate. -/
def denominator (a : R) (ζ : ℂ) : ℂ :=
  valueDiff dy (C.param a ζ) (C.param a (-ζ)) * C.formCoeff a dx ζ

variable (dy) in
/-- The series of the denominator of the recursion kernel. -/
def kernelSeries (a : R) : PowerSeries ℂ :=
  PowerSeries.mk fun m => residue (fun ζ => ζ ^ 2 / C.denominator dy a ζ / ζ ^ (2 * m + 1)) 0

/-- The series of the integral of the Bergman kernel between conjugate points. -/
def integralSeries (a : R) (p : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => C.evenForm (a, m) p / (2 * (m : ℂ) + 1)

variable {C} {a : R} {p : ℂ} {φ φ' : ℂ → ℂ} {P P' : LaurentSeries ℂ}

namespace FormParts

theorem add (h : C.FormParts a φ P) (h' : C.FormParts a φ' P') :
    C.FormParts a (fun q => φ q + φ' q) (P + P') := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q', hQ'⟩ := h'
  exact ⟨Q + Q', (hQ.add hQ').congr (.of_forall fun ζ => add_mul _ _ _)⟩

theorem const_mul (r : ℂ) (h : C.FormParts a φ P) :
    C.FormParts a (fun q => r * φ q) (HahnSeries.C r * P) := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨PowerSeries.C r * Q, (hQ.const_mul r).congr (.of_forall fun ζ => mul_assoc _ _ _)⟩

theorem zero : C.FormParts a (fun _ => 0) 0 := by
  have h := (HasParts.const 0).congr (f' := C.formCoeff a fun _ => 0)
    (.of_forall fun ζ => zero_mul _)
  exact ⟨0, by rwa [map_zero] at h⟩

theorem sum {κ : Type*} (s : Finset κ) {φ : κ → ℂ → ℂ} {P : κ → LaurentSeries ℂ}
    (h : ∀ i ∈ s, C.FormParts a (φ i) (P i)) :
    C.FormParts a (fun q => ∑ i ∈ s, φ i q) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Only the values near the ramification point, but not there, matter. -/
theorem congr (h : C.FormParts a φ P) (h' : ∀ᶠ q in 𝓝[≠] a.1, φ' q = φ q) : C.FormParts a φ' P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, hQ.congr ?_⟩
  filter_upwards [(C.tendsto_param_nhdsNE a).eventually h'] with ζ hζ
  rw [formCoeff, formCoeff, hζ]

end FormParts

/-- **The even part of the one-forms** at the ramification points. -/
theorem formParts_evenForm (j : R × ℕ) (a : R) :
    C.FormParts a (C.evenForm j) (field C.regularCoeff j a) := by
  classical
  obtain ⟨b, m⟩ := j
  obtain ⟨ρ, E, hE⟩ := C.exists_isRegularPart b a
  have h1 := HasParts.of_analyticAt (hE.analyticAt (2 * m))
  have h2 : (PowerSeries.mk fun n => PowerSeries.coeff (2 * n)
      (taylorSeries fun ζ => taylorCoeff 0 (2 * m) (E ζ))) =
        PowerSeries.mk fun n => C.regularCoeff (b, m) (a, n) :=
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
theorem formParts_bergman (a : R) (hp : p ∉ R) : C.FormParts a (deriv (pointTest p))
    (ofPowerSeries ℤ ℂ (PowerSeries.mk fun m => C.evenForm (a, m) p)) :=
  ⟨_, HasParts.of_analyticAt (C.analyticAt_formCoeff_bergman hp)⟩

/-- A primitive of a one-form in the square root coordinate. -/
theorem eventually_deriv_comp {G : ℂ → ℂ} (hG : AnalyticAt ℂ G a) (h : deriv G =ᶠ[𝓝 a.1] φ) :
    deriv (fun ζ => G (C.param a ζ)) =ᶠ[𝓝 0] C.formCoeff a φ := by
  have hlim := C.tendsto_param a
  filter_upwards [hlim.eventually h, hlim.eventually hG.eventually_analyticAt,
    (C.analyticAt_param a).eventually_analyticAt] with ζ e1 e2 e3
  exact (e2.differentiableAt.hasDerivAt.comp ζ e3.differentiableAt.hasDerivAt).deriv.trans
    (congrArg (· * _) e1)

/-- The series of the integral of the Bergman kernel between conjugate points. -/
theorem hasLaurent_integral (hp : p ∉ R) :
    HasLaurent (fun ζ => (pointTest p (C.param a ζ) - pointTest p (C.param a (-ζ))) / 2)
      (single 1 1 * Symmetry.sq (ofPowerSeries ℤ ℂ (C.integralSeries a p))) := by
  have h0 : AnalyticAt ℂ (pointTest p) a := analyticAt_pointTest (ne_of_mem_of_not_mem a.2 hp).symm
  have hH : AnalyticAt ℂ (fun ζ => pointTest p (C.param a ζ)) 0 :=
    AnalyticAt.fun_comp (by rwa [C.param_zero]) (C.analyticAt_param a)
  have h1 := C.eventually_deriv_comp h0 (φ := deriv (pointTest p)) .rfl
  have h3 : (PowerSeries.mk fun m => PowerSeries.coeff (2 * m + 1)
      (taylorSeries fun ζ => pointTest p (C.param a ζ))) = C.integralSeries a p :=
    PowerSeries.ext fun m => by
      have h4 := congrArg (PowerSeries.coeff (2 * m))
        (taylorSeries_deriv fun ζ => pointTest p (C.param a ζ))
      rw [PowerSeries.coeff_derivative, taylorSeries_congr h1, Nat.cast_mul, Nat.cast_ofNat] at h4
      have h5 : 2 * (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
      rw [PowerSeries.coeff_mk, integralSeries, PowerSeries.coeff_mk, evenForm, h4,
        mul_div_cancel_right₀ _ h5]
  have h4 := (HasParts.of_analyticAt hH).const_mul_add (1 / 2) (-1 / 2)
  norm_num at h4
  rw [h3] at h4
  exact h4.congr (.of_forall fun ζ => by ring)

/-- The series of the denominator of the recursion kernel. -/
theorem hasLaurent_denominator (hdy : AnalyticAt ℂ dy a) (h0 : dy a ≠ 0) :
    HasLaurent (fun ζ => ζ ^ 2 / C.denominator dy a ζ)
      (Symmetry.sq (ofPowerSeries ℤ ℂ (C.kernelSeries dy a))) := by
  obtain ⟨G, hG, h1, h2⟩ := exists_valueDiff_eq_sub hdy
  obtain ⟨κ, hκ, h3⟩ := C.exists_eq_mul a
  have hlim := C.tendsto_param a
  have hlim' : Tendsto (fun ζ => C.param a (-ζ)) (𝓝 0) (𝓝 a.1) :=
    hlim.comp (Continuous.tendsto' continuous_neg _ _ neg_zero)
  have hH : AnalyticAt ℂ (fun ζ => G (C.param a ζ)) 0 :=
    AnalyticAt.fun_comp (by rwa [C.param_zero]) (C.analyticAt_param a)
  have h4 : deriv (fun ζ => G (C.param a ζ)) 0 ≠ 0 := by
    rw [(C.eventually_deriv_comp hG h1).self_of_nhds, formCoeff, C.deriv_param_zero, mul_one,
      C.param_zero]
    exact h0
  set D : ℂ → ℂ := fun ζ => G (C.param a ζ) - G (C.param a (-ζ)) with hD
  have h0 : AnalyticAt ℂ (fun ζ => G (C.param a (-ζ))) 0 :=
    AnalyticAt.fun_comp (g := fun ζ => G (C.param a ζ)) (by simpa using hH) analyticAt_id.neg
  have h5 : AnalyticAt ℂ D 0 := hH.fun_sub h0
  have h6 : deriv D 0 = 2 * deriv (fun ζ => G (C.param a ζ)) 0 := by
    rw [hD, deriv_fun_sub hH.differentiableAt h0.differentiableAt,
      deriv_comp_neg fun ζ => G (C.param a ζ), neg_zero]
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
  have h10 : ∀ᶠ ζ in 𝓝[≠] 0, ζ ^ 2 / C.denominator dy a ζ = f ζ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hlim.prodMk_nhds hlim').eventually h2),
      mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with ζ e2 e3 (hζ : ζ ≠ 0)
    have e4 : D ζ * (κ * ζ) = ζ ^ 2 * (κ * dslope D 0 ζ) := by
      rw [← h7]
      ring
    rw [denominator, formCoeff, e2, e3, hf, e4, div_mul_eq_div_div, div_self (pow_ne_zero 2 hζ),
      one_div]
  have h11 : (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries f)) =
      C.kernelSeries dy a := PowerSeries.ext fun m => by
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

variable (C dy a p) in
/-- The recursion kernel in the square root coordinate, times the derivative of the conjugation. -/
def rootFactor (ζ : ℂ) : ℂ :=
  (pointTest p (C.param a ζ) - pointTest p (C.param a (-ζ))) / 2 / C.denominator dy a ζ

theorem hasLaurent_rootFactor (hdy : AnalyticAt ℂ dy a) (h0 : dy a ≠ 0) (hp : p ∉ R) :
    HasLaurent (C.rootFactor dy a p)
      (single (-1) 1 * Symmetry.sq (ofPowerSeries ℤ ℂ
        (C.kernelSeries dy a * C.integralSeries a p))) := by
  have h1 := ((C.hasLaurent_integral (a := a) hp).mul (C.hasLaurent_denominator hdy h0)).mul
    (.inv_pow 2)
  have h2 : (single 1 1 * single (-(2 : ℕ) : ℤ) 1 : LaurentSeries ℂ) = single (-1) 1 := by
    rw [single_mul_single]
    norm_num
  convert h1.congr (f' := C.rootFactor dy a p) ?_ using 1
  · rw [map_mul, map_mul, ← h2]
    ring
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
    rw [rootFactor]
    field_simp

/-- The residue of the recursion in the square root coordinate. -/
theorem hasCircleResidue_kernel (hσ : AnalyticAt ℂ (σ a) a) (hdy : AnalyticAt ℂ dy a)
    (h0 : dy a ≠ 0) {Φ : ℂ → ℂ → ℂ} {f : ℂ → ℂ} (hp : p ∉ R) (hf : MeromorphicAt f 0)
    (h : ∀ᶠ ζ in 𝓝[≠] 0, Φ (C.param a ζ) (C.param a (-ζ)) *
      (deriv (C.param a) ζ * deriv (C.param a) (-ζ)) = f ζ) :
    HasCircleResidue (fun z => kernel dx dy p z (σ a z) * deriv (σ a) z * Φ z (σ a z)) a
      (residue (fun ζ => C.rootFactor dy a p ζ * f ζ) 0) := by
  have hψ := C.analyticAt_param a
  have hlim := C.tendsto_param a
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' continuous_neg _ _ neg_zero
  have h1 := C.eventually_conj a
  have h2 : ∀ᶠ ζ in 𝓝 0, deriv (σ a) (C.param a ζ) * deriv (C.param a) ζ =
      -deriv (C.param a) (-ζ) := by
    filter_upwards [h1.eventually_nhds, hψ.eventually_analyticAt,
      hneg.eventually hψ.eventually_analyticAt,
      hlim.eventually hσ.eventually_analyticAt] with ζ e1 e2 e3 e4
    have e5 := (e4.differentiableAt.hasDerivAt.comp ζ e2.differentiableAt.hasDerivAt).deriv
    rw [← e5, ← deriv_comp_neg]
    exact EventuallyEq.deriv_eq e1
  have h3 : ∀ᶠ ζ in 𝓝[≠] 0, kernel dx dy p (C.param a ζ) (σ a (C.param a ζ)) *
      deriv (σ a) (C.param a ζ) * Φ (C.param a ζ) (σ a (C.param a ζ)) * deriv (C.param a) ζ =
        C.rootFactor dy a p ζ * f ζ := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds (hψ.deriv.continuousAt.eventually_ne
        (C.deriv_param_zero a ▸ one_ne_zero))] with ζ e e1 e2 e3
    rw [← e, rootFactor, denominator, formCoeff, kernel, e1, ← neg_eq_iff_eq_neg.2 e2, pointTest,
      pointTest]
    field_simp
    ring
  have h4 := hasCircleResidue_comp_mul_deriv (F := fun z => kernel dx dy p z (σ a z) *
    deriv (σ a) z * Φ z (σ a z)) hψ (C.param_zero a) (C.deriv_param_zero a ▸ one_ne_zero)
      (((C.hasLaurent_rootFactor hdy h0 hp).meromorphicAt.fun_mul hf).congr
        (h3.mono fun ζ e => e.symm))
  rwa [residue_congr h3] at h4

/-- **The residue of the recursion** with a product of two one-forms. -/
theorem hasCircleResidue_kernel_mul (hσ : AnalyticAt ℂ (σ a) a) (hdy : AnalyticAt ℂ dy a)
    (h0 : dy a ≠ 0) (hp : p ∉ R) (h : C.FormParts a φ P) (h' : C.FormParts a φ' P') :
    HasCircleResidue (fun z => kernel dx dy p z (σ a z) * deriv (σ a) z * (φ z * φ' (σ a z))) a
      ((ofPowerSeries ℤ ℂ (C.kernelSeries dy a * C.integralSeries a p) * (P * P')).coeff 0) := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q', hQ'⟩ := h'
  rw [← HasParts.residue_mul (C.hasLaurent_rootFactor hdy h0 hp) hQ hQ']
  refine C.hasCircleResidue_kernel (Φ := fun z w => φ z * φ' w) hσ hdy h0 hp
    (hQ.1.mul hQ'.2).meromorphicAt (.of_forall fun ζ => ?_)
  rw [formCoeff, formCoeff]
  ring

/-- **The residue of the recursion** with the Bergman kernel at conjugate points. -/
theorem hasCircleResidue_kernel_bergman (hσ : AnalyticAt ℂ (σ a) a) (hdy : AnalyticAt ℂ dy a)
    (h0 : dy a ≠ 0) (hp : p ∉ R) :
    HasCircleResidue (fun z => kernel dx dy p z (σ a z) * deriv (σ a) z * (1 / (z - σ a z) ^ 2)) a
      ((ofPowerSeries ℤ ℂ (C.kernelSeries dy a * C.integralSeries a p) *
        (single (-1) (1 / 4) + single 0 (C.regularCoeff (a, 0) (a, 0)))).coeff 0) := by
  obtain ⟨ρ, E, hE⟩ := C.exists_isRegularPart a a
  have h1 := ((HasParts.inv_pow 1).const_mul (1 / 4)).add (HasParts.of_analyticAt hE.analyticAt_neg)
  have h2 := HasParts.residue_mul (C.hasLaurent_rootFactor (a := a) hdy h0 hp) h1 (HasParts.const 1)
  have h3 := C.hasCircleResidue_kernel (a := a) (Φ := fun z w => 1 / (z - w) ^ 2) hσ hdy h0 hp
    h1.1.meromorphicAt hE.eventually_bergman
  simp only [mul_one] at h2
  rw [h2] at h3
  convert h3 using 1
  have h4 : C.regularCoeff (a, 0) (a, 0) = PowerSeries.constantCoeff
      (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries fun ζ => E ζ (-ζ))) := by
    rw [hE.regularCoeff_eq, mul_zero, taylorCoeff_zero, taylorCoeff_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries, neg_zero]
  rw [HahnSeries.C.map_one, mul_one, C_apply, single_mul_single, zero_add, mul_one, Nat.cast_one,
    mul_add, mul_add, coeff_add, coeff_add, coeff_mul_single_zero, ← map_mul (ofPowerSeries ℤ ℂ),
    ← Nat.cast_zero, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff, h4,
    PowerSeries.coeff_zero_eq_constantCoeff, ← map_mul PowerSeries.constantCoeff]

end TopologicalRecursion.Plane.RootCoordinates
