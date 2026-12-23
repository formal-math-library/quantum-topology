/-
The law of a product of commutators of uniform elements of a compact group.
-/
import Canon.Lemmas.WittenVolume.CharacterDense
import Canon.Lemmas.WittenVolume.CommutatorProduct
import Canon.Lemmas.WittenVolume.IrrepFamily
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The law of a product of commutators

Let `π` be a complete system of irreducible representations of a compact group, of degrees `d j`
with `∑ (d j)⁻² < ∞`.  For `g ≥ 1` the product of `g` commutators of uniform elements has a
square integrable density, the series `∑ d j ^ (1 - 2 g) χ j`; for `g ≥ 2` the series converges
uniformly and the averages against approximate units tend to `∑ d j ^ (2 - 2 g)`.

* `WittenVolume.exists_norm_integral_commutatorMap_le`: the bound by the `L²` norm.
* `WittenVolume.exists_lawDensity`: the square integrable density.
* `WittenVolume.tendsto_integral_approxUnit_commutatorMap`: the limit at the identity.
-/

open Matrix MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {m : Type*} [Fintype m] [DecidableEq m] (ι : G →* Matrix m m ℂ) (hι : Continuous ι)
  (hinj : Function.Injective ι)
  {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
  (hπ : IsIrrepSystem π) (hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹)

/-- The coefficient `d ^ (1 - 2 g)` of a character in the law of `g` commutators. -/
def lawCoeff (d : J → ℕ) (g : ℕ) (j : J) : ℝ :=
  (d j : ℝ) / (d j : ℝ) ^ (2 * g)

/-- A character as a square integrable function. -/
def charLp (hπ : IsIrrepSystem π) (j : J) : Lp ℂ 2 μ :=
  ContinuousMap.toLp (E := ℂ) 2 μ ℂ (charMap (hπ.irrep j).continuous)

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] in
/-- The inner product of a character with a continuous function. -/
theorem inner_charLp (j : J) (t : C(G, ℂ)) :
    ⟪charLp μ hπ j, ContinuousMap.toLp (E := ℂ) 2 μ ℂ t⟫_ℂ =
      ∫ z, conj (π j z).trace * t z ∂μ := by
  rw [charLp, ContinuousMap.inner_toLp]
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

omit [T2Space G] [SecondCountableTopology G] in
/-- The characters of a system of irreducible representations are orthonormal. -/
theorem orthonormal_charLp : Orthonormal ℂ (charLp μ hπ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [show charLp μ hπ j = ContinuousMap.toLp (E := ℂ) 2 μ ℂ (charMap (hπ.irrep j).continuous)
    from rfl, inner_charLp μ hπ i]
  have key : ∫ z, conj (π i z).trace * charMap (hπ.irrep j).continuous z ∂μ =
      ∫ z, (π j z).trace * (π i z⁻¹).trace ∂μ := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    show conj (π i z).trace * (π j z).trace = (π j z).trace * (π i z⁻¹).trace
    rw [trace_inv_eq_star μ (hπ.irrep i).continuous z, mul_comm]
    rfl
  rw [key]
  split_ifs with h
  · subst h
    exact (hπ.irrep i).integral_trace_mul_trace_inv μ
  · exact (hπ.irrep j).integral_trace_mul_trace_inv_eq_zero μ (hπ.irrep i) fun M hM hb =>
      h (hπ.eq_of_areEquivalent _ _ ⟨M, hM, hb⟩).symm

include hπ hsum in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The squares of the coefficients are summable for a positive number of commutators. -/
theorem summable_lawCoeff_sq {g : ℕ} (hg : 1 ≤ g) :
    Summable fun j => ‖((lawCoeff d g j : ℝ) : ℂ)‖ ^ 2 := by
  refine hsum.of_nonneg_of_le (fun j => sq_nonneg _) fun j => ?_
  have hd : (1 : ℝ) ≤ d j := Nat.one_le_cast.2 (hπ.irrep j).pos
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, lawCoeff, div_pow, ← pow_mul,
    div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hd (by omega)

/-- The series `∑ d ^ (1 - 2 g) χ` as a square integrable function. -/
def lawLp (hπ : IsIrrepSystem π) (g : ℕ) : Lp ℂ 2 μ :=
  ∑' j, ((lawCoeff d g j : ℝ) : ℂ) • charLp μ hπ j

omit [T2Space G] [SecondCountableTopology G] in
include hsum in
/-- The series of the law converges in `L²`. -/
theorem hasSum_lawLp {g : ℕ} (hg : 1 ≤ g) :
    HasSum (fun j => ((lawCoeff d g j : ℝ) : ℂ) • charLp μ hπ j) (lawLp μ hπ g) := by
  refine Summable.hasSum ?_
  have h := ((orthonormal_charLp μ hπ).orthogonalFamily.summable_iff_norm_sq_summable
    fun j => ((lawCoeff d g j : ℝ) : ℂ)).2 (summable_lawCoeff_sq hπ hsum hg)
  simpa using h

omit [T2Space G] [SecondCountableTopology G] in
include hsum in
/-- The inner product of the law with a continuous function, term by term. -/
theorem hasSum_inner_lawLp {g : ℕ} (hg : 1 ≤ g) (t : C(G, ℂ)) :
    HasSum (fun j => (lawCoeff d g j : ℂ) * ∫ z, conj (π j z).trace * t z ∂μ)
      ⟪lawLp μ hπ g, ContinuousMap.toLp (E := ℂ) 2 μ ℂ t⟫_ℂ := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasSum
    ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 μ ℂ t)).hasSum (hasSum_lawLp μ hπ hsum hg))
  simp only [innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_charLp μ hπ] at h
  exact h

include ι hι hinj hsum in
/-- The average of a continuous function of the product of `g` commutators is its inner product
with the series of the law. -/
theorem integral_commutatorMap_eq_inner {g : ℕ} (hg : 1 ≤ g) (t : C(G, ℂ)) :
    ∫ x, t (commutatorMap g x) ∂pairMeasure μ g =
      ⟪lawLp μ hπ g, ContinuousMap.toLp (E := ℂ) 2 μ ℂ t⟫_ℂ := by
  classical
  have hi : ∀ t : C(G, ℂ), Integrable (fun x => t (commutatorMap g x)) (pairMeasure μ g) :=
    fun t => integrable_pairMeasure μ (t.continuous.comp (continuous_commutatorMap g))
  let A : C(G, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun t => ∫ x, t (commutatorMap g x) ∂pairMeasure μ g
      map_add' := fun s t => by
        simp only [ContinuousMap.add_apply]
        exact integral_add (hi s) (hi t)
      map_smul' := fun c t => by simp [integral_const_mul] }
  let A' : C(G, ℂ) →L[ℂ] ℂ := A.mkContinuous 1 fun t => by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun x => t.norm_coe_le_norm _)).trans ?_
    simp
  let L : C(G, ℂ) →L[ℂ] ℂ :=
    A' - (innerSL ℂ (lawLp μ hπ g)).comp (ContinuousMap.toLp (E := ℂ) 2 μ ℂ)
  suffices L = 0 by simpa [L, A', A, sub_eq_zero] using congrFun (congrArg DFunLike.coe this) t
  refine functional_eq_zero_of_charMap L (fun a f => ?_) (fun k σ hσ => ?_) μ ι hι hinj
  · show A _ - ⟪lawLp μ hπ g, _⟫_ℂ = A f - ⟪lawLp μ hπ g, _⟫_ℂ
    congr 1
    · show ∫ x, f (a * commutatorMap g x * a⁻¹) ∂pairMeasure μ g = _
      simp only [← commutatorMap_conj]
      have hmp : MeasurePreserving (fun z => a * z * a⁻¹) μ μ :=
        (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
      have hpi : MeasurePreserving
          (fun (x : Fin g → G × G) (j : Fin g) => (a * (x j).1 * a⁻¹, a * (x j).2 * a⁻¹))
          (pairMeasure μ g) (pairMeasure μ g) :=
        measurePreserving_pi _ _ fun _ => hmp.prod hmp
      have e : (fun (x : Fin g → G × G) (j : Fin g) => (a * (x j).1 * a⁻¹, a * (x j).2 * a⁻¹)) =
          ⇑(MeasurableEquiv.piCongrRight fun _ : Fin g =>
            ((MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight a⁻¹)).prodCongr
              ((MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight a⁻¹))) := rfl
      rw [e] at hpi
      exact hpi.integral_comp' fun x => f (commutatorMap g x)
    · refine (hasSum_inner_lawLp μ hπ hsum hg _).unique ?_
      refine (hasSum_inner_lawLp μ hπ hsum hg f).congr_fun fun j => ?_
      congr 1
      have hmp : MeasurePreserving (fun z => a * z * a⁻¹) μ μ :=
        (measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)
      have e : (fun z => a * z * a⁻¹) =
          ⇑((MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight a⁻¹)) := rfl
      rw [e] at hmp
      rw [← hmp.integral_comp' fun z => conj (π j z).trace * f z]
      refine integral_congr_ae (.of_forall fun z => ?_)
      show conj (π j z).trace * f (a * z * a⁻¹) = conj (π j (a * z * a⁻¹)).trace * f (a * z * a⁻¹)
      rw [map_mul (π j) (a * z), trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  · obtain ⟨j, hj⟩ := hπ.exists_areEquivalent k σ hσ
    show A _ - ⟪lawLp μ hπ g, _⟫_ℂ = 0
    rw [sub_eq_zero, show charMap hσ.continuous = charMap (hπ.irrep j).continuous from
      ContinuousMap.ext fun z => (hj.trace_eq z).symm]
    show ∫ x, (π j (commutatorMap g x)).trace ∂pairMeasure μ g = _
    rw [(hπ.irrep j).integral_trace_commutatorMap μ g]
    refine HasSum.unique ?_ (hasSum_inner_lawLp μ hπ hsum hg _)
    have hd : ((d j : ℂ) / (d j : ℂ) ^ (2 * g)) = ((lawCoeff d g j : ℝ) : ℂ) := by
      rw [lawCoeff]
      push_cast
      rfl
    rw [hd]
    convert hasSum_ite_eq j ((lawCoeff d g j : ℝ) : ℂ) using 2 with i
    have := orthonormal_iff_ite.1 (orthonormal_charLp μ hπ) i j
    rw [show charLp μ hπ j = ContinuousMap.toLp (E := ℂ) 2 μ ℂ
      (charMap (hπ.irrep j).continuous) from rfl, inner_charLp μ hπ i] at this
    rw [this]
    split_ifs with h <;> simp [h]

include ι hι hinj hπ hsum in
/-- The average of a continuous function of the product of `g ≥ 1` commutators is bounded by a
multiple of its `L²` norm. -/
theorem exists_norm_integral_commutatorMap_le {g : ℕ} (hg : 1 ≤ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : C(G, ℝ), |∫ x, t (commutatorMap g x) ∂pairMeasure μ g| ≤
      C * Real.sqrt (∫ z, t z ^ 2 ∂μ) := by
  refine ⟨‖lawLp μ hπ g‖, norm_nonneg _, fun t => ?_⟩
  let tc : C(G, ℂ) := ⟨fun z => (t z : ℂ), Complex.continuous_ofReal.comp t.continuous⟩
  have h : ((∫ x, t (commutatorMap g x) ∂pairMeasure μ g : ℝ) : ℂ) =
      ⟪lawLp μ hπ g, ContinuousMap.toLp (E := ℂ) 2 μ ℂ tc⟫_ℂ := by
    rw [← integral_complex_ofReal, ← integral_commutatorMap_eq_inner μ ι hι hinj hπ hsum hg]
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp (E := ℂ) 2 μ ℂ tc))]
  congr 1
  have : ((‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ tc‖ ^ 2 : ℝ) : ℂ) =
      ((∫ z, t z ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ContinuousMap.toLp (E := ℂ) 2 μ ℂ tc)).symm.trans ?_
    rw [ContinuousMap.inner_toLp]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [tc, sq]
  exact Complex.ofReal_injective this

include ι hι hinj hπ hsum in
/-- The law of the product of `g ≥ 1` commutators is dominated by a nonnegative square
integrable density. -/
theorem exists_lawDensity {g : ℕ} (hg : 1 ≤ g) :
    ∃ h : G → ℝ, Measurable h ∧ MemLp h 2 μ ∧ (∀ z, 0 ≤ h z) ∧
      (pairMeasure μ g).map (commutatorMap g) ≤
        μ.withDensity fun z => ENNReal.ofReal (h z) := by
  let F : G → ℝ := fun z => (lawLp μ hπ g z).re
  have hFm : Measurable F :=
    Complex.measurable_re.comp (Lp.stronglyMeasurable _).measurable
  have hF2 : MemLp F 2 μ := (Lp.memLp (lawLp μ hπ g)).re
  have hF1 : Integrable F μ := hF2.integrable one_le_two
  refine ⟨fun z => max (F z) 0, hFm.max measurable_const, hF2.pos_part, fun z => le_max_right _ _,
    ?_⟩
  set law := (pairMeasure μ g).map (commutatorMap g)
  set P := μ.withDensity fun z => ENNReal.ofReal (max (F z) 0) with hP
  set N := μ.withDensity fun z => ENNReal.ofReal (max (-F z) 0) with hN
  have hPm : Measurable fun z => ENNReal.ofReal (max (F z) 0) :=
    (hFm.max measurable_const).ennreal_ofReal
  have hNm : Measurable fun z => ENNReal.ofReal (max (-F z) 0) :=
    (hFm.neg.max measurable_const).ennreal_ofReal
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hF1.pos_part.2
  have : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hF1.neg_part.2
  suffices h : law + N = P from h ▸ Measure.le_add_right le_rfl
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun t => ?_
  have ht : ∀ ν : Measure G, IsFiniteMeasure ν → Integrable (fun z => t z) ν := fun ν _ =>
    t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (ht _ inferInstance) (ht _ inferInstance),
    integral_map (continuous_commutatorMap g).aemeasurable t.continuous.aestronglyMeasurable,
    hP, hN, integral_withDensity_eq_integral_toReal_smul hNm (.of_forall fun _ => by simp),
    integral_withDensity_eq_integral_toReal_smul hPm (.of_forall fun _ => by simp)]
  simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  let tc : C(G, ℂ) := ⟨fun z => (t z : ℂ), Complex.continuous_ofReal.comp t.continuous⟩
  have hbd : ∀ f : G → ℝ, Integrable f μ → Integrable (fun z => f z * t z) μ := fun f hf =>
    hf.mul_bdd (c := ‖t‖) t.continuous.aestronglyMeasurable
      (.of_forall fun z => t.norm_coe_le_norm z)
  have hval : ∫ x, t (commutatorMap g x) ∂pairMeasure μ g = ∫ z, F z * t z ∂μ := by
    have h := congrArg Complex.re
      (integral_commutatorMap_eq_inner μ ι hι hinj hπ hsum hg tc)
    rw [L2.inner_def] at h
    rw [show (fun x => tc (commutatorMap g x)) =
      fun x => ((t (commutatorMap g x) : ℝ) : ℂ) from rfl, integral_complex_ofReal,
      Complex.ofReal_re] at h
    rw [h, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ tc] with z hz
    rw [hz]
    simp [F, tc, mul_comm]
  rw [hval, ← integral_add (hbd F hF1) (hbd _ hF1.neg_part)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show F z * t z + max (-F z) 0 * t z = max (F z) 0 * t z
  rw [← add_mul]
  congr 1
  rcases le_total 0 (F z) with h | h <;> simp [h]

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] in
/-- Averages of a continuous function against an approximate unit tend to its value at `1`. -/
theorem IsApproxUnit.tendsto_integral {α : Type*} {l : Filter α} {χ : α → G → ℝ}
    (hχ : IsApproxUnit l μ χ) {φ : G → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i => ∫ z, χ i z * φ z ∂μ) l (𝓝 (φ 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : {z | dist (φ z) (φ 1) < ε / 2} ∈ 𝓝 (1 : G) :=
    hφ.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hχ.eventually_eq_zero _ hU] with i hi
  have hint : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ z, χ i z * φ z ∂μ - φ 1 = ∫ z, χ i z * (φ z - φ 1) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (hint _ ((hχ.continuous i).fun_mul hφ))
      (hint _ ((hχ.continuous i).fun_mul continuous_const)), integral_mul_const,
      hχ.integral_eq_one i, one_mul]
  rw [dist_eq_norm, heq]
  refine (norm_integral_le_of_norm_le (g := fun z => χ i z * (ε / 2))
    (hint _ ((hχ.continuous i).fun_mul continuous_const)) (.of_forall fun z => ?_)).trans_lt ?_
  · by_cases hz : z ∈ {z | dist (φ z) (φ 1) < ε / 2}
    · rw [norm_mul, Real.norm_of_nonneg (hχ.nonneg i z)]
      refine mul_le_mul_of_nonneg_left ?_ (hχ.nonneg i z)
      rw [← dist_eq_norm]
      exact le_of_lt hz
    · simp [hi z hz]
  · rw [integral_mul_const, hχ.integral_eq_one i, one_mul]
    linarith

include ι hι hinj hπ hsum in
/-- For `g ≥ 2` commutators the averages against an approximate unit tend to
`∑ d ^ (2 - 2 g)`. -/
theorem tendsto_integral_approxUnit_commutatorMap {g : ℕ} (hg : 2 ≤ g) {α : Type*}
    {l : Filter α} {χ : α → G → ℝ} (hχ : IsApproxUnit l μ χ) :
    Tendsto (fun i => ∫ x, χ i (commutatorMap g x) ∂pairMeasure μ g) l
      (𝓝 (∑' j, (d j : ℝ) ^ 2 / (d j : ℝ) ^ (2 * g))) := by
  have hbound : ∀ j z, ‖(lawCoeff d g j : ℂ) * conj (π j z).trace‖ ≤ ((d j : ℝ) ^ 2)⁻¹ := by
    intro j z
    have hd : (1 : ℝ) ≤ d j := Nat.one_le_cast.2 (hπ.irrep j).pos
    rw [norm_mul, Complex.norm_real, RCLike.norm_conj, lawCoeff, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_trace_le (hπ.irrep j).continuous z)
      (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, ← sq, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hd (by omega)
  let hc : G → ℂ := fun z => ∑' j, (lawCoeff d g j : ℂ) * conj (π j z).trace
  have hterm : ∀ j, Continuous fun z => (lawCoeff d g j : ℂ) * conj (π j z).trace := fun j =>
    continuous_const.mul (Complex.continuous_conj.comp (hπ.irrep j).continuous.matrix_trace)
  have hcc : Continuous hc := continuous_tsum hterm hsum hbound
  have h1 : (hc 1).re = ∑' j, (d j : ℝ) ^ 2 / (d j : ℝ) ^ (2 * g) := by
    simp only [hc, map_one, Matrix.trace_one, Fintype.card_fin, Complex.conj_natCast]
    rw [show (fun j => (lawCoeff d g j : ℂ) * (d j : ℂ)) =
      fun j => (((d j : ℝ) ^ 2 / (d j : ℝ) ^ (2 * g) : ℝ) : ℂ) from funext fun j => by
        rw [lawCoeff]; push_cast; ring, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [← h1]
  refine (hχ.tendsto_integral μ (Complex.continuous_re.comp hcc)).congr fun i => ?_
  let tc : C(G, ℂ) := ⟨fun z => (χ i z : ℂ), Complex.continuous_ofReal.comp (hχ.continuous i)⟩
  obtain ⟨B, hB⟩ := (isCompact_range tc.continuous).isBounded.exists_norm_le
  have hint : Integrable (fun z => hc z * tc z) μ :=
    (hcc.mul tc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hkey : ∫ z, hc z * tc z ∂μ = ∫ x, tc (commutatorMap g x) ∂pairMeasure μ g := by
    rw [integral_commutatorMap_eq_inner μ ι hι hinj hπ hsum (by omega) tc]
    refine HasSum.unique ?_ (hasSum_inner_lawLp μ hπ hsum (by omega) tc)
    have hd : HasSum (fun j => ∫ z, (lawCoeff d g j : ℂ) * conj (π j z).trace * tc z ∂μ)
        (∫ z, hc z * tc z ∂μ) := by
      have hsupp : Function.support (fun j => ((d j : ℝ) ^ 2)⁻¹) = Set.univ :=
        Set.eq_univ_of_forall fun j =>
          inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (hπ.irrep j).pos.ne'))
      have : Countable J := Set.countable_univ_iff.1 (hsupp ▸ hsum.countable_support)
      refine hasSum_integral_of_dominated_convergence (fun j _ => ((d j : ℝ) ^ 2)⁻¹ * B)
        (fun j => ((hterm j).mul tc.continuous).aestronglyMeasurable)
        (fun j => .of_forall fun z => ?_) (.of_forall fun _ => hsum.mul_right B)
        (integrable_const _) (.of_forall fun z => ?_)
      · rw [norm_mul]
        exact mul_le_mul (hbound j z) (hB _ ⟨z, rfl⟩) (norm_nonneg _) (by positivity)
      · exact ((Summable.of_norm_bounded hsum fun j => hbound j z).hasSum).mul_right _
    simp only [mul_assoc, integral_const_mul] at hd
    exact hd
  have hre := congrArg Complex.re hkey
  rw [show (fun x => tc (commutatorMap g x)) =
    fun x => ((χ i (commutatorMap g x) : ℝ) : ℂ) from rfl, integral_complex_ofReal,
    Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hint] at hre
  rw [← hre]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [tc, mul_comm]

end WittenVolume
