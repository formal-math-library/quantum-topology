/-
Bounded functionals on integrable functions are integrals against bounded functions.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The dual of `L¹`

For a σ-finite measure a continuous functional on `L¹` is the integral against a bounded
measurable function.  Choose a positive weight `w` with `w²` integrable: multiplication by `w`
carries `L²` into a dense subspace of `L¹`, the functional becomes the inner product with some
`k` there, and `‖k‖ ≤ ‖Λ‖ w`.  By Hahn–Banach the same representation holds for a functional on
any space of integrable functions bounded by a multiple of the integral norm.

## Main results

* `MeasureTheory.exists_bounded_density`: the representation.
* `MeasureTheory.exists_bounded_density_of_norm_le`: that of a partially defined functional.
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace

noncomputable section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- A positive weight with integrable square. -/
theorem exists_pos_memLp_two (μ : Measure α) [SigmaFinite μ] :
    ∃ w : α → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧ MemLp w 2 μ := by
  obtain ⟨g, hg, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  refine ⟨fun x => Real.sqrt (g x), hgm.coe_nnreal_real.sqrt, fun x => Real.sqrt_pos.2 (hg x), ?_⟩
  rw [memLp_two_iff_integrable_sq hgm.coe_nnreal_real.sqrt.aestronglyMeasurable]
  simp only [Real.sq_sqrt NNReal.zero_le_coe]
  refine ⟨hgm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  simpa [hasFiniteIntegral_iff_enorm, ← ofReal_norm, Real.norm_eq_abs] using
    hgi.trans ENNReal.one_lt_top

/-- **The dual of `L¹`**: a continuous functional is the integral against a measurable function
bounded by its norm. -/
theorem exists_bounded_density (Λ : StrongDual ℂ (Lp ℂ 1 μ)) :
    ∃ ν : α → ℂ, Measurable ν ∧ (∀ x, ‖ν x‖ ≤ ‖Λ‖) ∧
      ∀ f (hf : Integrable f μ), Λ hf.toL1 = ∫ x, ν x * f x ∂μ := by
  obtain ⟨w, hwm, hw0, hw2⟩ := exists_pos_memLp_two μ
  set L := ‖Λ‖
  have hW : MemLp (fun x => (w x : ℂ)) 2 μ := hw2.ofReal
  set W := hW.toLp
  set B := ContinuousLinearMap.mul ℂ ℂ
  set ψ : StrongDual ℂ (Lp ℂ 2 μ) := Λ.comp (B.holderL μ 2 2 1 W)
  set h := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm ψ
  have hh := (Lp.aestronglyMeasurable h).ae_eq_mk
  set k : α → ℂ := fun x => conj ((Lp.aestronglyMeasurable h).mk h x)
  have hkm : Measurable k := Complex.continuous_conj.measurable.comp
    (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hk2 : MemLp k 2 μ := by
    refine ((Lp.memLp h).ae_eq hh).congr_norm hkm.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [k]
  have hprod : ∀ (g : α → ℂ) (hg : MemLp g 2 μ),
      (B.holder 1 W hg.toLp : Lp ℂ 1 μ) =ᵐ[μ] fun x => (w x : ℂ) * g x := fun g hg => by
    filter_upwards [B.coeFn_holder (r := 1) W hg.toLp, hW.coeFn_toLp, hg.coeFn_toLp]
      with x h1 h2 h3
    simp [h1, B, W, h2, h3]
  have hψ : ∀ (g : α → ℂ) (hg : MemLp g 2 μ),
      Λ (B.holder 1 W hg.toLp) = ∫ x, k x * g x ∂μ := fun g hg => by
    have : ⟪h, hg.toLp⟫_ℂ = Λ (B.holder 1 W hg.toLp) := InnerProductSpace.toDual_symm_apply
    rw [← this, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh, hg.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply', h2, h1]
  have hbound : ∀ A : Set α, MeasurableSet A → μ A < ∞ →
      ∫ x in A, ‖k x‖ ∂μ ≤ L * ∫ x in A, w x ∂μ := fun A hA hAμ => by
    set g := A.indicator fun x => conj (k x) / (‖k x‖ : ℂ)
    have hg1 : ∀ x, ‖conj (k x) / (‖k x‖ : ℂ)‖ ≤ 1 := fun x => by
      simp [div_self_le_one]
    have hg : MemLp g 2 μ := (memLp_indicator_iff_restrict hA).2 <| by
      have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hAμ.ne
      exact MemLp.of_bound ((Complex.continuous_conj.measurable.comp hkm).div
        (Complex.measurable_ofReal.comp hkm.norm)).aestronglyMeasurable 1 (ae_of_all _ hg1)
    have hkg : ∀ x, k x * g x = ((A.indicator (fun x => ‖k x‖) x : ℝ) : ℂ) := fun x => by
      by_cases hx : x ∈ A
      · rcases eq_or_ne (k x) 0 with h0 | h0
        · simp [h0, indicator_of_mem hx]
        · rw [indicator_of_mem hx, show g x = conj (k x) / (‖k x‖ : ℂ) from indicator_of_mem hx _,
            mul_div_assoc', Complex.mul_conj', sq, mul_div_assoc, div_self (by simpa), mul_one]
      · simp [g, hx]
    have h1 := Λ.le_opNorm (B.holder 1 W hg.toLp)
    simp only [hψ g hg, hkg, integral_complex_ofReal, Complex.norm_real] at h1
    rw [← integral_indicator hA, ← integral_const_mul, ← integral_indicator hA]
    refine ((le_abs_self _).trans h1).trans ?_
    rw [L1.norm_eq_integral_norm, ← integral_const_mul]
    refine integral_mono_ae ((L1.integrable_coeFn _).norm.const_mul _) ?_ ?_
    · refine (integrable_indicator_iff hA).2 (Integrable.const_mul ?_ _)
      have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hAμ.ne
      exact (hw2.restrict A).integrable one_le_two
    · filter_upwards [hprod g hg] with x hx
      rw [hx]
      by_cases hxA : x ∈ A
      · simp only [indicator_of_mem hxA, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hw0 x).le, g]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hw0 x).le (hg1 x)) (norm_nonneg _)
      · simp [g, hxA]
  have hkw : ∀ᵐ x ∂μ, ‖k x‖ ≤ L * w x := by
    have hint : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn (fun x => L * w x - ‖k x‖) s μ :=
      fun s _ hs => by
      have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
      exact (((hw2.restrict s).integrable one_le_two).const_mul L).sub
        ((hk2.restrict s).integrable one_le_two).norm
    refine (ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite hint fun s hsm hs => ?_).mono
      fun x hx => sub_nonneg.1 hx
    have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
    rw [integral_sub (((hw2.restrict s).integrable one_le_two).const_mul L)
      ((hk2.restrict s).integrable one_le_two).norm, integral_const_mul, sub_nonneg]
    exact hbound s hsm hs
  classical
  set ν : α → ℂ := fun x => if ‖k x‖ ≤ L * w x then k x / (w x : ℂ) else 0
  have hνm : Measurable ν := Measurable.ite (measurableSet_le hkm.norm (hwm.const_mul L))
    (hkm.div (Complex.measurable_ofReal.comp hwm)) measurable_const
  have hνb : ∀ x, ‖ν x‖ ≤ L := fun x => by
    simp only [ν]
    split_ifs with hx
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le, div_le_iff₀ (hw0 x)]
      exact hx
    · rw [norm_zero]
      exact norm_nonneg Λ
  refine ⟨ν, hνm, hνb, fun f₀ hf₀ => ?_⟩
  set f := hf₀.aestronglyMeasurable.mk f₀
  have hff : f₀ =ᵐ[μ] f := hf₀.aestronglyMeasurable.ae_eq_mk
  have hf : Integrable f μ := hf₀.congr hff
  have hfm : Measurable f := hf₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  rw [show hf₀.toL1 = hf.toL1 from (Integrable.toL1_eq_toL1_iff _ _ _ _).2 hff,
    integral_congr_ae (hff.mono fun x hx => by simp only [hx] :
      (fun x => ν x * f₀ x) =ᵐ[μ] fun x => ν x * f x)]
  set S : ℕ → Set α := fun n => {x | ‖f x‖ ≤ n * w x ^ 2}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le hfm.norm ((hwm.pow_const 2).const_mul _)
  set F := fun n => (S n).indicator f
  have hFm : ∀ n, Measurable (F n) := fun n => hfm.indicator (hS n)
  have hg : ∀ n, MemLp (fun x => F n x / (w x : ℂ)) 2 μ := fun n =>
    (hw2.const_mul (n : ℝ)).mono ((hFm n).div (Complex.measurable_ofReal.comp hwm)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le, div_le_iff₀ (hw0 x),
          Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (hw0 x).le), mul_assoc, ← sq]
        by_cases hx : x ∈ S n
        · simp only [F, indicator_of_mem hx]
          exact hx
        · simp only [F, indicator_of_notMem hx, norm_zero]
          positivity)
  have hF : ∀ n, Integrable (F n) μ := fun n => hf.indicator (hS n)
  have hval : ∀ n, Λ (hF n).toL1 = ∫ x, ν x * F n x ∂μ := fun n => by
    rw [show (hF n).toL1 = B.holder 1 W (hg n).toLp from ?_, hψ _ (hg n)]
    · refine integral_congr_ae ?_
      filter_upwards [hkw] with x hx
      simp only [ν, hx, if_true]
      ring
    · refine Lp.ext ((hF n).coeFn_toL1.trans ?_)
      filter_upwards [hprod _ (hg n)] with x hx
      rw [hx, mul_div_cancel₀]
      exact_mod_cast (hw0 x).ne'
  have hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := fun x => by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈‖f x‖ / w x ^ 2⌉₊).mono fun n hn => ?_)
    refine (indicator_of_mem ?_ f).symm
    exact (div_le_iff₀ (pow_pos (hw0 x) 2)).1 (Nat.ceil_le.1 hn)
  have hle : ∀ n x, ‖F n x‖ ≤ ‖f x‖ := fun n x => norm_indicator_le_norm_self f x
  have h1 : Tendsto (fun n => ∫ x, ν x * F n x ∂μ) atTop (𝓝 (∫ x, ν x * f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => L * ‖f x‖)
      (fun n => (hνm.mul (hFm n)).aestronglyMeasurable) (hf.norm.const_mul _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul (hνb x) (hle n x) (norm_nonneg _) (norm_nonneg Λ))
      (ae_of_all _ fun x => (hlim x).const_mul _)
  refine tendsto_nhds_unique ((Λ.continuous.tendsto _).comp ?_) (by simpa only [← hval, Function.comp_def] using h1)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => 2 * ‖f x‖)
      (fun n => ((hFm n).sub hfm).norm.aestronglyMeasurable) (hf.norm.const_mul _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_norm]
        linarith [norm_sub_le (F n x) (f x), hle n x])
      (ae_of_all _ fun x => by simpa using ((hlim x).sub_const (f x)).norm)
  rw [integral_zero] at h2
  refine h2.congr fun n => ?_
  rw [← Integrable.toL1_sub _ _ (hF n) hf, L1.norm_of_fun_eq_integral_norm]
  rfl

/-- A functional on a space of integrable functions bounded by `c` times the integral norm is the
integral against a measurable function bounded by `c`. -/
theorem exists_bounded_density_of_norm_le (V : Submodule ℂ (α → ℂ))
    (hint : ∀ f ∈ V, Integrable f μ) (ℓ : V →ₗ[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hℓ : ∀ f : V, ‖ℓ f‖ ≤ c * ∫ x, ‖(f : α → ℂ) x‖ ∂μ) :
    ∃ ν : α → ℂ, Measurable ν ∧ (∀ x, ‖ν x‖ ≤ c) ∧
      ∀ f : V, ∫ x, ν x * (f : α → ℂ) x ∂μ = ℓ f := by
  let J : V →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun f => (hint f f.2).toL1
      map_add' := fun f g => Integrable.toL1_add _ _ (hint f f.2) (hint g g.2)
      map_smul' := fun a f => Integrable.toL1_smul _ (hint f f.2) a }
  have hJ : ∀ f : V, ‖J f‖ = ∫ x, ‖(f : α → ℂ) x‖ ∂μ := fun f =>
    L1.norm_of_fun_eq_integral_norm (hint f f.2)
  have hker : LinearMap.ker J ≤ LinearMap.ker ℓ := fun f hf => by
    have := hℓ f
    rw [← hJ, LinearMap.mem_ker.1 hf, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let l := (LinearMap.ker J).liftQ ℓ hker ∘ₗ J.quotKerEquivRange.symm.toLinearMap
  have hl : ∀ f : V, l ⟨J f, LinearMap.mem_range_self J f⟩ = ℓ f := fun f => by
    simp [l, LinearMap.quotKerEquivRange_symm_apply_image]
  have hlb : ∀ y, ‖l y‖ ≤ c * ‖y‖ := by
    rintro ⟨y, f, rfl⟩
    rw [hl, Submodule.coe_norm, hJ]
    exact hℓ f
  obtain ⟨Λ, hΛ, hΛn⟩ := exists_extension_norm_eq _ (l.mkContinuous c hlb)
  obtain ⟨ν, hν, hνb, hνΛ⟩ := exists_bounded_density Λ
  refine ⟨ν, hν, fun x => (hνb x).trans (hΛn.le.trans (l.mkContinuous_norm_le hc hlb)), fun f => ?_⟩
  rw [← hνΛ _ (hint f f.2)]
  exact (hΛ ⟨J f, LinearMap.mem_range_self J f⟩).trans (hl f)

end MeasureTheory
