import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries

/-!
# Fourier coefficients of smooth periodic families on the plane

The functions are periodic for the translations by `1` and `i`.  The coefficients of a derivative
are multiples of those of the function, so four derivatives bound them by the product of two
summable sequences, and they depend continuously on the parameter in the sum of their lengths.

## Main definitions

* `StableMappingClass.Recon.latticePhase`: the monomials.
* `StableMappingClass.Recon.IsPeriodicFamily`: the families.

## Main results

* `StableMappingClass.Recon.IsPeriodicFamily.summable_latticeCoeff`: the series of a member.
* `StableMappingClass.Recon.IsPeriodicFamily.tendsto_tsum_norm_sub`: their continuity.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology UnitAddTorus
open scoped ContDiff

namespace StableMappingClass.Recon

/-- The normalised measure of the circle. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- It is a Haar measure. -/
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- It is a probability measure. -/
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The pairing of a pair of integers with a point of the plane. -/
def latticeForm (k : Fin 2 → ℤ) : ℂ →L[ℝ] ℝ :=
  (k 0 : ℝ) • reCLM + (k 1 : ℝ) • imCLM

/-- The monomial of a pair of integers. -/
def latticePhase (k : Fin 2 → ℤ) (z : ℂ) : ℂ :=
  exp ((2 * Real.pi * latticeForm k z : ℝ) * I)

/-- The point of the torus. -/
def toTorus (z : ℂ) : UnitAddTorus (Fin 2) :=
  ![(z.re : UnitAddCircle), (z.im : UnitAddCircle)]

/-- The projection is continuous. -/
theorem continuous_toTorus : Continuous toTorus :=
  continuous_pi fun i => by
    fin_cases i
    · exact continuous_quotient_mk'.comp continuous_re
    · exact continuous_quotient_mk'.comp continuous_im

/-- The projection is additive. -/
theorem toTorus_add (z w : ℂ) : toTorus (z + w) = toTorus z + toTorus w :=
  funext fun i => by fin_cases i <;> simp [toTorus]

/-- Every point of the torus comes from the plane. -/
theorem surjective_toTorus : Function.Surjective toTorus := fun t => by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (t 0)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (t 1)
  refine ⟨⟨a, b⟩, funext fun i => ?_⟩
  fin_cases i
  exacts [ha, hb]

/-- The monomials on the torus. -/
theorem mFourier_toTorus (k : Fin 2 → ℤ) (z : ℂ) : mFourier k (toTorus z) = latticePhase k z := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, toTorus, Matrix.cons_val_zero,
    Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add, latticePhase]
  congr 1
  simp only [latticeForm, add_apply, smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- The monomials have length one. -/
theorem norm_latticePhase (k : Fin 2 → ℤ) (z : ℂ) : ‖latticePhase k z‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- The derivative of a monomial. -/
theorem hasFDerivAt_latticePhase (k : Fin 2 → ℤ) (z : ℂ) :
    HasFDerivAt (latticePhase k)
      (((2 * Real.pi) * I * latticePhase k z) • (ofRealCLM.comp (latticeForm k))) z := by
  have h : HasFDerivAt (fun w : ℂ => ((2 * Real.pi * latticeForm k w : ℝ) : ℂ) * I)
      (((2 * Real.pi) * I) • (ofRealCLM.comp (latticeForm k))) z := by
    have h1 := (ofRealCLM.comp (latticeForm k)).hasFDerivAt (x := z)
    refine (h1.const_mul ((2 * Real.pi : ℂ) * I)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply]
    push_cast
    ring
  refine h.cexp.congr_fderiv ?_
  rw [smul_smul, mul_comm]
  rfl

/-- A function on the plane periodic for the translations by `1` and `i`. -/
def IsLatticePeriodic (f : ℂ → ℂ) : Prop :=
  ∀ z, f (z + 1) = f z ∧ f (z + I) = f z

/-- A continuous periodic function lives on the torus. -/
theorem IsLatticePeriodic.exists_lift {f : ℂ → ℂ} (hp : IsLatticePeriodic f) (hf : Continuous f) :
    ∃ F : C(UnitAddTorus (Fin 2), ℂ), ∀ z, F (toTorus z) = f z := by
  let e : ℂ ≃ₜ (Fin 2 → ℝ) := equivRealProdCLM.toHomeomorph.trans (Homeomorph.finTwoArrow).symm
  have hq : IsOpenQuotientMap toTorus := by
    have h : toTorus = (Pi.map fun _ : Fin 2 => ((↑) : ℝ → UnitAddCircle)) ∘ e := by
      funext z i
      fin_cases i <;> rfl
    rw [h]
    exact (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).comp
      e.isOpenQuotientMap
  let qm : C(ℂ, UnitAddTorus (Fin 2)) := ⟨toTorus, continuous_toTorus⟩
  have hqm : Topology.IsQuotientMap qm := hq.isQuotientMap
  suffices hfac : Function.FactorsThrough f qm from
    ⟨hqm.lift ⟨f, hf⟩ hfac, DFunLike.congr_fun (hqm.lift_comp ⟨f, hf⟩ hfac)⟩
  intro z w h
  have h0 : toTorus z 0 = toTorus w 0 := congrFun h 0
  have h1 : toTorus z 1 = toTorus w 1 := congrFun h 1
  simp only [toTorus, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h0)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
  simp only [zsmul_eq_mul, mul_one] at hm hn
  have hw : w = z + (m : ℂ) * 1 + (n : ℂ) * I := Complex.ext (by simp; linarith) (by simp; linarith)
  change f z = f w
  rw [hw, (Function.Periodic.int_mul (fun x => (hp x).2) n) _,
    (Function.Periodic.int_mul (fun x => (hp x).1) m) z]

/-- The translations keep the measure. -/
theorem integral_add_toTorus (H : C(UnitAddTorus (Fin 2), ℂ)) (c : ℂ) :
    ∫ t, H (t + toTorus c) = ∫ t, H t :=
  integral_add_right_eq_self (fun t => H t) (toTorus c)

/-- The integral of a derivative of a periodic function vanishes. -/
theorem integral_eq_zero_of_hasDerivAt {h h' : ℂ → ℂ} {H H' : C(UnitAddTorus (Fin 2), ℂ)} {v : ℂ}
    (hH : ∀ z, H (toTorus z) = h z) (hH' : ∀ z, H' (toTorus z) = h' z)
    (hd : ∀ z, HasDerivAt (fun s : ℝ => h (z + s • v)) (h' z) 0) : ∫ t, H' t = 0 := by
  have hd' : ∀ t (s : ℝ), HasDerivAt (fun r : ℝ => H (t + toTorus (r • v)))
      (H' (t + toTorus (s • v))) s := fun t s => by
    obtain ⟨z, rfl⟩ := surjective_toTorus t
    simp only [← toTorus_add, hH, hH']
    have h1 := (hd (z + s • v)).scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simp only [one_smul] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [Function.comp_apply, id_eq, sub_smul]
    congr 1
    abel
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (UnitAddTorus (Fin 2)))) (F := fun r t => H (t + toTorus (r • v)))
    (F' := fun r t => H' (t + toTorus (r • v))) (x₀ := (0 : ℝ)) (bound := fun _ => ‖H'‖)
    univ_mem
    (Eventually.of_forall fun r => (H.continuous.comp
      (continuous_id.add continuous_const)).aestronglyMeasurable)
    ((H.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (H'.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun t r _ => H'.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun t r _ => hd' t r)).2
  simp only [integral_add_toTorus] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The coefficient of a function on the plane through one lift. -/
def latticeCoeff (f : ℂ → ℂ) (k : Fin 2 → ℤ) : ℂ :=
  mFourierCoeff (fun t => f (Function.surjInv surjective_toTorus t)) k

/-- The coefficient is that of any lift. -/
theorem latticeCoeff_eq {f : ℂ → ℂ} {F : C(UnitAddTorus (Fin 2), ℂ)}
    (hF : ∀ z, F (toTorus z) = f z) (k : Fin 2 → ℤ) : latticeCoeff f k = mFourierCoeff F k :=
  congrArg (fun G => mFourierCoeff G k) (funext fun t => by
    rw [← hF, Function.surjInv_eq surjective_toTorus t])

/-- The coefficient is bounded by the function. -/
theorem norm_latticeCoeff_le {f : ℂ → ℂ} {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (k : Fin 2 → ℤ) :
    ‖latticeCoeff f k‖ ≤ C := by
  refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun t => ?_)).trans_eq
    (by simp)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (((mFourier (-k)).norm_coe_le_norm t).trans_eq mFourier_norm)).trans (hC _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {m : P × ℂ → ℂ}

/-- A smooth family over an open set of parameters of periodic functions. -/
def IsPeriodicFamily (U : Set P) (m : P × ℂ → ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ m (U ×ˢ univ) ∧ ∀ p ∈ U, IsLatticePeriodic fun z => m (p, z)

/-- The derivative in the direction `v` of the plane. -/
def dirDeriv (v : ℂ) (m : P × ℂ → ℂ) (q : P × ℂ) : ℂ :=
  fderiv ℝ m q (0, v)

namespace IsPeriodicFamily

/-- The derivative along the plane. -/
theorem hasDerivAt_dirDeriv (hm : IsPeriodicFamily U m) (v : ℂ) {p : P} (hp : p ∈ U) (z : ℂ) :
    HasDerivAt (fun s : ℝ => m (p, z + s • v)) (dirDeriv v m (p, z)) 0 := by
  have h : HasDerivAt (fun s : ℝ => ((p, z + s • v) : P × ℂ)) (0, v) 0 := by
    have hz : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    exact (hasDerivAt_const (0 : ℝ) p).prodMk hz
  have hd : DifferentiableAt ℝ m (p, z) :=
    (hm.2.1.differentiableOn (by simp)).differentiableAt
      ((hm.1.prod isOpen_univ).mem_nhds ⟨hp, mem_univ z⟩)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)

/-- The derivative of a family is a family. -/
theorem dirDeriv_family (hm : IsPeriodicFamily U m) (v : ℂ) :
    IsPeriodicFamily U (dirDeriv v m) := by
  refine ⟨hm.1, (hm.2.1.fderiv_of_isOpen (hm.1.prod isOpen_univ) (by simp)).clm_apply
    contDiffOn_const, fun p hp z => ⟨?_, ?_⟩⟩
  · exact ((hm.hasDerivAt_dirDeriv v hp (z + 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        change m (p, z + s • v) = m (p, z + 1 + s • v)
        rw [add_right_comm]; exact ((hm.2.2 p hp (z + s • v)).1).symm)).unique
      (hm.hasDerivAt_dirDeriv v hp z)
  · exact ((hm.hasDerivAt_dirDeriv v hp (z + I)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        change m (p, z + s • v) = m (p, z + I + s • v)
        rw [add_right_comm]; exact ((hm.2.2 p hp (z + s • v)).2).symm)).unique
      (hm.hasDerivAt_dirDeriv v hp z)

/-- A member is continuous. -/
theorem continuous_member (hm : IsPeriodicFamily U m) {p : P} (hp : p ∈ U) :
    Continuous fun z => m (p, z) :=
  hm.2.1.continuousOn.comp_continuous (by fun_prop) fun z => ⟨hp, mem_univ z⟩

/-- The lift of a member. -/
theorem exists_lift (hm : IsPeriodicFamily U m) {p : P} (hp : p ∈ U) :
    ∃ F : C(UnitAddTorus (Fin 2), ℂ), ∀ z, F (toTorus z) = m (p, z) :=
  IsLatticePeriodic.exists_lift (hm.2.2 p hp) (hm.continuous_member hp)

/-- The coefficients of a derivative. -/
theorem latticeCoeff_dirDeriv (hm : IsPeriodicFamily U m) (v : ℂ) {p : P} (hp : p ∈ U)
    (k : Fin 2 → ℤ) : latticeCoeff (fun z => dirDeriv v m (p, z)) k =
      2 * Real.pi * I * latticeForm k v * latticeCoeff (fun z => m (p, z)) k := by
  obtain ⟨F, hF⟩ := hm.exists_lift hp
  obtain ⟨G, hG⟩ := (hm.dirDeriv_family v).exists_lift hp
  rw [latticeCoeff_eq hF, latticeCoeff_eq hG]
  set a : ℂ := 2 * Real.pi * I * latticeForm k v
  have h0 := integral_eq_zero_of_hasDerivAt (v := v) (H := mFourier (-k) * F)
    (H' := mFourier (-k) * (G - a • F)) (h := fun z => latticePhase (-k) z * m (p, z))
    (h' := fun z => latticePhase (-k) z * (dirDeriv v m (p, z) - a * m (p, z)))
    (fun z => by simp [mFourier_toTorus, hF]) (fun z => by simp [mFourier_toTorus, hF, hG])
    fun z => by
      have hph : HasDerivAt (fun s : ℝ => latticePhase (-k) (z + s • v))
          (-a * latticePhase (-k) z) 0 := by
        have h := (hasFDerivAt_latticePhase (-k) z).comp_hasDerivAt_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z) (by simp)
        refine h.congr_deriv ?_
        simp [a, latticeForm]
        ring
      refine (hph.mul (hm.hasDerivAt_dirDeriv v hp z)).congr_deriv ?_
      simp only [zero_smul, add_zero]
      ring
  have hi : ∀ K : C(UnitAddTorus (Fin 2), ℂ), Integrable (fun t => mFourier (-k) t * K t) :=
    fun K => ((map_continuous (mFourier (-k))).mul K.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mul_sub, mul_left_comm _ a] at h0
  rw [integral_sub (hi G) ((hi F).const_mul a), integral_const_mul, sub_eq_zero] at h0
  simpa only [mFourierCoeff, smul_eq_mul] using h0

/-- The operator `1 - ∂ᵥ²`. -/
theorem sub_dirDeriv_family (hm : IsPeriodicFamily U m) (v : ℂ) :
    IsPeriodicFamily U fun q => m q - dirDeriv v (dirDeriv v m) q := by
  have h := (hm.dirDeriv_family v).dirDeriv_family v
  exact ⟨hm.1, hm.2.1.sub h.2.1, fun p hp z => ⟨congrArg₂ (· - ·) (hm.2.2 p hp z).1
    (h.2.2 p hp z).1, congrArg₂ (· - ·) (hm.2.2 p hp z).2 (h.2.2 p hp z).2⟩⟩

/-- Its coefficients. -/
theorem latticeCoeff_sub_dirDeriv (hm : IsPeriodicFamily U m) (v : ℂ) {p : P} (hp : p ∈ U)
    (k : Fin 2 → ℤ) :
    latticeCoeff (fun z => m (p, z) - dirDeriv v (dirDeriv v m) (p, z)) k =
      (1 + (2 * Real.pi * latticeForm k v) ^ 2 : ℝ) * latticeCoeff (fun z => m (p, z)) k := by
  have h2 := ((hm.dirDeriv_family v).latticeCoeff_dirDeriv v hp k).trans
    (congrArg (2 * Real.pi * I * latticeForm k v * ·) (hm.latticeCoeff_dirDeriv v hp k))
  obtain ⟨F, hF⟩ := hm.exists_lift hp
  obtain ⟨G, hG⟩ := ((hm.dirDeriv_family v).dirDeriv_family v).exists_lift hp
  rw [latticeCoeff_eq hF, latticeCoeff_eq hG] at h2
  rw [latticeCoeff_eq (F := F - G) (fun z => by simp [hF, hG]), latticeCoeff_eq hF]
  have hi : ∀ K : C(UnitAddTorus (Fin 2), ℂ), Integrable (fun t => mFourier (-k) t • K t) :=
    fun K => ((map_continuous (mFourier (-k))).smul K.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [mFourierCoeff, ContinuousMap.sub_apply, smul_sub] at h2 ⊢
  rw [integral_sub (hi F) (hi G), h2]
  push_cast
  linear_combination (-(4 * (Real.pi : ℂ) ^ 2 * (latticeForm k v : ℂ) ^ 2) *
    ∫ t, mFourier (-k) t • F t) * I_sq

/-- Four derivatives bound the coefficients. -/
theorem norm_coeff_le (hm : IsPeriodicFamily U m) {p : P} (hp : p ∈ U) {C : ℝ}
    (hC : ∀ z, ‖(fun q => m q - dirDeriv 1 (dirDeriv 1 m) q) (p, z) -
      dirDeriv I (dirDeriv I fun q => m q - dirDeriv 1 (dirDeriv 1 m) q) (p, z)‖ ≤ C)
    (k : Fin 2 → ℤ) : ‖latticeCoeff (fun z => m (p, z)) k‖ ≤
      (1 + (2 * Real.pi * k 0) ^ 2)⁻¹ * (1 + (2 * Real.pi * k 1) ^ 2)⁻¹ * C := by
  have h := norm_latticeCoeff_le hC k
  rw [(hm.sub_dirDeriv_family 1).latticeCoeff_sub_dirDeriv I hp k,
    hm.latticeCoeff_sub_dirDeriv 1 hp k, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    at h
  simp only [latticeForm, add_apply, smul_apply, reCLM_apply, imCLM_apply, one_re, one_im,
    I_re, I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h
  rw [← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- The bounds are summable. -/
theorem summable_bound : Summable fun k : Fin 2 → ℤ =>
    (1 + (2 * Real.pi * k 0) ^ 2)⁻¹ * (1 + (2 * Real.pi * k 1) ^ 2)⁻¹ := by
  have h1 : Summable fun n : ℤ => (1 + (2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ := by
    have hmaj : Summable fun n : ℤ => (if n = 0 then (1 : ℝ) else 0) + 1 / (n : ℝ) ^ 2 :=
      (hasSum_ite_eq 0 (1 : ℝ)).summable.add (Real.summable_one_div_int_pow.2 one_lt_two)
    refine hmaj.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, zero_add, one_div]
      have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      exact inv_anti₀ (by positivity) (by
        rw [mul_pow]; nlinarith [sq_nonneg (n : ℝ), one_le_pow₀ hπ (n := 2)])
  exact ((h1.mul_of_nonneg h1 (fun n => by positivity) fun n => by positivity).comp_injective
    (piFinTwoEquiv fun _ => ℤ).injective).congr fun k => rfl

/-- A continuous periodic function is bounded. -/
theorem exists_bound (hm : IsPeriodicFamily U m) {p : P} (hp : p ∈ U) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖m (p, z)‖ ≤ C := by
  obtain ⟨F, hF⟩ := hm.exists_lift hp
  exact ⟨‖F‖, norm_nonneg F, fun z => hF z ▸ F.norm_coe_le_norm _⟩

/-- **The series of a member.** -/
theorem summable_latticeCoeff (hm : IsPeriodicFamily U m) {p : P} (hp : p ∈ U) :
    Summable (fun k => ‖latticeCoeff (fun z => m (p, z)) k‖) ∧
      ∀ z, HasSum (fun k => latticeCoeff (fun z => m (p, z)) k * latticePhase k z) (m (p, z)) := by
  obtain ⟨C, -, hC⟩ := ((hm.sub_dirDeriv_family 1).sub_dirDeriv_family I).exists_bound hp
  have hs : Summable fun k => ‖latticeCoeff (fun z => m (p, z)) k‖ :=
    (summable_bound.mul_right C).of_nonneg_of_le (fun k => norm_nonneg _) (hm.norm_coeff_le hp hC)
  refine ⟨hs, fun z => ?_⟩
  obtain ⟨F, hF⟩ := hm.exists_lift hp
  have e : mFourierCoeff F = latticeCoeff fun z => m (p, z) :=
    funext fun k => (latticeCoeff_eq hF k).symm
  have h := hasSum_mFourier_series_apply_of_summable (f := F) (e ▸ hs.of_norm) (toTorus z)
  simpa only [e, smul_eq_mul, mFourier_toTorus, hF] using h

/-- The coefficients of a difference. -/
theorem latticeCoeff_sub (hm : IsPeriodicFamily U m) {p q : P} (hp : p ∈ U) (hq : q ∈ U)
    (k : Fin 2 → ℤ) : latticeCoeff (fun z => m (p, z) - m (q, z)) k =
      latticeCoeff (fun z => m (p, z)) k - latticeCoeff (fun z => m (q, z)) k := by
  obtain ⟨F, hF⟩ := hm.exists_lift hp
  obtain ⟨G, hG⟩ := hm.exists_lift hq
  rw [latticeCoeff_eq hF, latticeCoeff_eq hG,
    latticeCoeff_eq (F := F - G) fun z => by simp [hF, hG]]
  have hi : ∀ K : C(UnitAddTorus (Fin 2), ℂ), Integrable (fun t => mFourier (-k) t • K t) :=
    fun K => ((map_continuous (mFourier (-k))).smul K.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [mFourierCoeff, ContinuousMap.sub_apply, smul_sub]
  exact integral_sub (hi F) (hi G)

/-- **The coefficients depend continuously on the parameter**, in the sum of their lengths. -/
theorem tendsto_tsum_norm_sub (hm : IsPeriodicFamily U m) {q : P} (hq : q ∈ U) :
    Tendsto (fun p => ∑' k, ‖latticeCoeff (fun z => m (p, z)) k -
      latticeCoeff (fun z => m (q, z)) k‖) (𝓝 q) (𝓝 0) := by
  let d : P × ℂ → ℂ := fun x => m x - m (q, x.2)
  have hd : IsPeriodicFamily U d := by
    refine ⟨hm.1, hm.2.1.sub (hm.2.1.comp ((contDiff_const.prodMk contDiff_snd).contDiffOn)
      fun x _ => ⟨hq, mem_univ _⟩), fun p hp z => ⟨congrArg₂ (· - ·) (hm.2.2 p hp z).1
        (hm.2.2 q hq z).1, congrArg₂ (· - ·) (hm.2.2 p hp z).2 (hm.2.2 q hq z).2⟩⟩
  let L : ℂ → (P × ℂ → ℂ) → P × ℂ → ℂ := fun v n x => n x - dirDeriv v (dirDeriv v n) x
  have hL : IsPeriodicFamily U (L I (L 1 d)) :=
    (hd.sub_dirDeriv_family 1).sub_dirDeriv_family I
  have hzero : ∀ v {n : P × ℂ → ℂ}, IsPeriodicFamily U n → (∀ z, n (q, z) = 0) →
      ∀ z, L v n (q, z) = 0 := fun v n hn h0 => by
    have h1 : ∀ {n : P × ℂ → ℂ}, IsPeriodicFamily U n → (∀ z, n (q, z) = 0) →
        ∀ z, dirDeriv v n (q, z) = 0 := fun hn h0 z =>
      (hn.hasDerivAt_dirDeriv v hq z).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => h0 _))
    intro z
    change n (q, z) - dirDeriv v (dirDeriv v n) (q, z) = 0
    rw [h0, h1 (hn.dirDeriv_family v) (h1 hn h0), sub_zero]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hT : 0 ≤ ∑' k : Fin 2 → ℤ,
      (1 + (2 * Real.pi * k 0) ^ 2)⁻¹ * (1 + (2 * Real.pi * k 1) ^ 2)⁻¹ :=
    tsum_nonneg fun k => by positivity
  set T := ∑' k : Fin 2 → ℤ, (1 + (2 * Real.pi * k 0) ^ 2)⁻¹ * (1 + (2 * Real.pi * k 1) ^ 2)⁻¹
  have hC : 0 < η / (T + 1) := div_pos hη (by linarith)
  have hev : ∀ᶠ p in 𝓝 q, ∀ z ∈ equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ‖L I (L 1 d) (p, z)‖ < η / (T + 1) := by
    refine ((isCompact_Icc.prod isCompact_Icc).image
      equivRealProdCLM.symm.continuous).eventually_forall_of_forall_eventually fun z _ => ?_
    refine ((hL.2.1.continuousOn.norm).continuousAt
      ((hm.1.prod isOpen_univ).mem_nhds (show (q, z) ∈ U ×ˢ univ from ⟨hq, mem_univ z⟩))
      ).eventually_lt_const ?_
    have h0 : L I (L 1 d) (q, z) = 0 :=
      hzero I (hd.sub_dirDeriv_family 1) (hzero 1 hd fun z => sub_self _) z
    change ‖L I (L 1 d) (q, z)‖ < η / (T + 1)
    rw [h0, norm_zero]
    exact hC
  filter_upwards [hev, hm.1.mem_nhds hq] with p hp hpU
  have hsup : ∀ z, ‖L I (L 1 d) (p, z)‖ ≤ η / (T + 1) := fun z => by
    obtain ⟨F, hF⟩ := hL.exists_lift hpU
    have hfr : ∀ x : ℝ, ((Int.fract x : ℝ) : UnitAddCircle) = x := fun x => by
      rw [Int.fract, AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊x⌋, by simp⟩
    have e : toTorus z = toTorus (equivRealProdCLM.symm (Int.fract z.re, Int.fract z.im)) :=
      funext fun i => by
        fin_cases i
        · change (z.re : UnitAddCircle) = _
          simp [toTorus, hfr]
        · change (z.im : UnitAddCircle) = _
          simp [toTorus, hfr]
    rw [← hF, e, hF]
    exact (hp _ ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩).le
  have hle : ∀ k, ‖latticeCoeff (fun z => m (p, z)) k - latticeCoeff (fun z => m (q, z)) k‖ ≤
      (1 + (2 * Real.pi * k 0) ^ 2)⁻¹ * (1 + (2 * Real.pi * k 1) ^ 2)⁻¹ * (η / (T + 1)) :=
    fun k => hm.latticeCoeff_sub hpU hq k ▸ hd.norm_coeff_le hpU hsup k
  have hs := summable_bound.mul_right (η / (T + 1))
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun k => norm_nonneg _)]
  refine (((hs.of_nonneg_of_le (fun k => norm_nonneg _) hle).tsum_le_tsum hle hs).trans_lt ?_)
  rw [tsum_mul_right, mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

end IsPeriodicFamily

end StableMappingClass.Recon
