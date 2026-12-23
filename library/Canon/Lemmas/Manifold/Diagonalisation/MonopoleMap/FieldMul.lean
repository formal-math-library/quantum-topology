/-
Continuous fields of bilinear maps acting on L⁴ functions, and the truncated quadratic map.
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous fields of bilinear maps on Lebesgue spaces

On a compact space with a finite Borel measure, a continuous field `B` of bilinear maps gives a
continuous bilinear map `L⁴ × L⁴ → L²`, and with a quadratic field `Q` the truncated map
`v ↦ Q(v, v) / (1 + |v|²)` is Lipschitz from `L²` to `L²`, with bounded values.  These are the
nonlinear terms of the Seiberg–Witten map of a four-manifold.

## Main results

* `SeibergWitten.fieldMul`: the bilinear map of a field, with `fieldMul_toLp`.
* `SeibergWitten.truncation`, `lipschitzWith_truncation`: the truncated quadratic map.
* `SeibergWitten.truncation_inner_lower`: `⟨truncation φ, Q(φ, φ)⟩ ≥ c (‖φ‖² - vol)` for
  continuous `φ` with `|Q(φ, φ)|² ≥ c |φ|⁴`.
-/

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The exponents `4, 4, 2` form a Hölder triple. -/
theorem holderTriple_four : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The exponent `4` is at least one. -/
theorem fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] holderTriple_four fact_one_le_four

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The bilinear map of a continuous field with values in a space `T` acting by `app`. -/
def fieldMulAux (app : T →L[ℝ] E →L[ℝ] (V →L[ℝ] W)) (B : C(X, T)) :
    Lp E 4 μ →L[ℝ] Lp V 4 μ →L[ℝ] Lp W 2 μ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL μ 4 4 2).comp
    (app.holderL μ ∞ 4 4 (ContinuousMap.toLp ∞ μ ℝ B))

/-- `fieldMulAux` is pointwise application. -/
theorem coeFn_fieldMulAux (app : T →L[ℝ] E →L[ℝ] (V →L[ℝ] W)) (B : C(X, T)) (f : Lp E 4 μ)
    (g : Lp V 4 μ) : fieldMulAux μ app B f g =ᵐ[μ] fun x => app (B x) (f x) (g x) := by
  have h₁ := app.coeFn_holder (r := 4) (ContinuousMap.toLp ∞ μ ℝ B) f
  have h₂ := (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2)
    (app.holder 4 (ContinuousMap.toLp ∞ μ ℝ B) f) g
  filter_upwards [h₁, h₂, ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℝ) B] with x hx₁ hx₂ hB
  simp only [ContinuousLinearMap.coe_id', id_eq, hB] at hx₁ hx₂
  rw [hx₁] at hx₂
  exact hx₂

/-- The bilinear map `L⁴(E) × L⁴(V) → L²(W)` of a continuous field `B` of bilinear maps. -/
def fieldMul (B : C(X, E →L[ℝ] V →L[ℝ] W)) :
    Lp E 4 μ →L[ℝ] Lp V 4 μ →L[ℝ] Lp W 2 μ :=
  fieldMulAux (T := E →L[ℝ] V →L[ℝ] W) μ (ContinuousLinearMap.id ℝ _) B

/-- `fieldMul` is pointwise application of the field. -/
theorem coeFn_fieldMul (B : C(X, E →L[ℝ] V →L[ℝ] W)) (f : Lp E 4 μ) (g : Lp V 4 μ) :
    fieldMul μ B f g =ᵐ[μ] fun x => B x (f x) (g x) := by
  have h := coeFn_fieldMulAux (T := E →L[ℝ] V →L[ℝ] W) μ
    (ContinuousLinearMap.id ℝ (E →L[ℝ] V →L[ℝ] W)) B f g
  simp only [ContinuousLinearMap.coe_id', id_eq] at h
  rw [fieldMul]
  exact h

/-- On continuous functions `fieldMul` gives the class of the pointwise product. -/
theorem fieldMul_toLp (B : C(X, E →L[ℝ] V →L[ℝ] W)) (a : C(X, E)) (v : C(X, V)) :
    fieldMul μ B (ContinuousMap.toLp 4 μ ℝ a) (ContinuousMap.toLp 4 μ ℝ v) =
      ContinuousMap.toLp 2 μ ℝ
        ⟨fun x => B x (a x) (v x),
          (B.continuous.clm_apply a.continuous).clm_apply v.continuous⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMul μ B (ContinuousMap.toLp 4 μ ℝ a) (ContinuousMap.toLp 4 μ ℝ v),
    ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) a,
    ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
      (⟨fun x => B x (a x) (v x),
        (B.continuous.clm_apply a.continuous).clm_apply v.continuous⟩ : C(X, W))] with x h ha hv hp
  rw [h, ha, hv, hp]
  rfl

/-- The inclusion of `L⁴` in `L²` on a space of finite measure. -/
def lpIncl : Lp V 4 μ →L[ℝ] Lp V 2 μ :=
  fieldMul μ (ContinuousMap.const X (ContinuousLinearMap.lsmul ℝ ℝ))
    (ContinuousMap.toLp 4 μ ℝ (ContinuousMap.const X (1 : ℝ)))

/-- The inclusion does not change functions. -/
theorem coeFn_lpIncl (g : Lp V 4 μ) : lpIncl μ g =ᵐ[μ] g := by
  filter_upwards [coeFn_fieldMul μ (ContinuousMap.const X (ContinuousLinearMap.lsmul ℝ ℝ))
      (ContinuousMap.toLp 4 μ ℝ (ContinuousMap.const X (1 : ℝ))) g,
    ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) (ContinuousMap.const X (1 : ℝ))] with x h h1
  simp only [lpIncl, h, h1]
  simp

/-- The inclusion of `L⁴` in `L²` on continuous functions. -/
theorem lpIncl_toLp (v : C(X, V)) :
    lpIncl μ (ContinuousMap.toLp 4 μ ℝ v) = ContinuousMap.toLp 2 μ ℝ v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpIncl μ (ContinuousMap.toLp 4 μ ℝ v),
    ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v] with x h h4 h2
  rw [h, h4, h2]

section Truncation

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {μ}

/-- The bounded contraction `v ↦ v / √(1 + |v|²)`. -/
def contract (v : V) : V := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v

/-- The contraction has values of norm at most one. -/
theorem norm_contract_le (v : V) : ‖contract v‖ ≤ 1 := by
  have hs : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [contract, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The contraction is even up to sign: it is odd. -/
theorem contract_neg (v : V) : contract (-v) = -contract v := by
  simp [contract]

/-- The contraction is `1`-Lipschitz up to the factor two. -/
theorem norm_contract_sub_le (v w : V) : ‖contract v - contract w‖ ≤ 2 * ‖v - w‖ := by
  set s := Real.sqrt (1 + ‖v‖ ^ 2)
  set t := Real.sqrt (1 + ‖w‖ ^ 2)
  have hs : 1 ≤ s := Real.le_sqrt_of_sq_le (by simp)
  have ht : 1 ≤ t := Real.le_sqrt_of_sq_le (by simp)
  have hs' : s ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ht' : t ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hvs : ‖v‖ ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hwt : ‖w‖ ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have hst : |t - s| ≤ ‖v - w‖ := by
    have h1 := abs_norm_sub_norm_le v w
    have h2 : |t - s| * (t + s) = |‖w‖ - ‖v‖| * (‖w‖ + ‖v‖) := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ t + s),
        ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ + ‖v‖), ← abs_mul, ← abs_mul]
      congr 1
      nlinarith
    have h3 : |‖w‖ - ‖v‖| * (‖w‖ + ‖v‖) ≤ ‖v - w‖ * (t + s) :=
      mul_le_mul (by rwa [abs_sub_comm]) (by linarith) (by positivity) (norm_nonneg _)
    nlinarith
  have key : contract v - contract w = s⁻¹ • (v - w) + ((t - s) / (s * t)) • w := by
    rw [contract, contract, smul_sub, sub_add, ← sub_smul]
    congr 2
    field_simp
    ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖s⁻¹ • (v - w)‖ ≤ ‖v - w‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)
  have h5 : ‖((t - s) / (s * t)) • w‖ ≤ ‖v - w‖ := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ s * t),
      Real.norm_eq_abs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul hst (hwt.trans (le_mul_of_one_le_left (by linarith) hs)) (norm_nonneg _)
      (norm_nonneg _)
  linarith

/-- The contraction is continuous. -/
theorem continuous_contract : Continuous (contract : V → V) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun v w => by
    simpa [dist_eq_norm] using norm_contract_sub_le v w).continuous

variable (Q : C(X, V →L[ℝ] V →L[ℝ] U))

/-- The largest norm of the bilinear maps of a field. -/
def fieldBound : NNReal := ⨆ x, ‖Q x‖₊

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Every value of a field is bounded by its bound. -/
theorem norm_le_fieldBound (x : X) : ‖Q x‖ ≤ fieldBound Q :=
  NNReal.coe_le_coe.2 (le_ciSup (f := fun y => ‖Q y‖₊) (isCompact_range
    ((continuous_nnnorm (E := V →L[ℝ] V →L[ℝ] U)).comp Q.continuous)).bddAbove x)

/-- The truncated quadratic map at a point. -/
def truncationFun (f : X → V) (x : X) : U := Q x (contract (f x)) (contract (f x))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- The truncated quadratic map has values bounded by the norm of the field. -/
theorem norm_truncationFun_le (f : X → V) (x : X) : ‖truncationFun Q f x‖ ≤ fieldBound Q := by
  refine ((Q x).le_opNorm₂ _ _).trans ?_
  calc ‖Q x‖ * ‖contract (f x)‖ * ‖contract (f x)‖ ≤ (fieldBound Q : ℝ) * 1 * 1 := by
        gcongr <;> first | exact norm_le_fieldBound Q x | exact norm_contract_le _
    _ = fieldBound Q := by ring

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- The truncated quadratic map of a square integrable function is measurable. -/
theorem aestronglyMeasurable_truncationFun {f : X → V} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (truncationFun Q f) μ := by
  have hu := continuous_contract.comp_aestronglyMeasurable hf
  have : TopologicalSpace.PseudoMetrizableSpace (V →L[ℝ] V →L[ℝ] U) :=
    PseudoEMetricSpace.pseudoMetrizableSpace (α := V →L[ℝ] V →L[ℝ] U)
  exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      Q.continuous.aestronglyMeasurable hu) hu)

/-- The truncated quadratic map `φ ↦ Q(φ, φ) / (1 + |φ|²)` on square integrable functions. -/
def truncation (f : Lp V 2 μ) : Lp U 2 μ :=
  (MemLp.of_bound (aestronglyMeasurable_truncationFun Q (Lp.aestronglyMeasurable f)) (fieldBound Q)
    (Eventually.of_forall (norm_truncationFun_le Q f))).toLp _

/-- The truncation is the pointwise map. -/
theorem coeFn_truncation (f : Lp V 2 μ) : truncation Q f =ᵐ[μ] truncationFun Q f :=
  MemLp.coeFn_toLp _

/-- The truncation has norm bounded independently of the function. -/
theorem norm_truncation_le (f : Lp V 2 μ) :
    ‖truncation Q f‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * fieldBound Q := by
  refine Lp.norm_le_of_ae_bound (fieldBound Q).coe_nonneg ?_
  filter_upwards [coeFn_truncation Q f] with x hx
  rw [hx]
  exact norm_truncationFun_le Q f x

/-- The truncation is even. -/
theorem truncation_neg (f : Lp V 2 μ) : truncation Q (-f) = truncation Q f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_truncation Q f, coeFn_truncation Q (-f), Lp.coeFn_neg f] with x h h' hn
  rw [h, h', truncationFun, truncationFun, hn, Pi.neg_apply, contract_neg]
  simp

/-- The truncation is Lipschitz for the `L²` norms. -/
theorem lipschitzWith_truncation :
    LipschitzWith (4 * fieldBound Q) (truncation Q : Lp V 2 μ → Lp U 2 μ) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_truncation Q f, coeFn_truncation Q g,
    Lp.coeFn_sub (truncation Q f) (truncation Q g), Lp.coeFn_sub f g] with x hf hg hs hd
  rw [hs, hd, Pi.sub_apply, Pi.sub_apply, hf, hg, truncationFun, truncationFun]
  set a := contract (f x)
  set b := contract (g x)
  have hsplit : Q x a a - Q x b b = Q x (a - b) a + Q x b (a - b) := by
    simp [map_sub]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖Q x (a - b) a‖ ≤ fieldBound Q * (2 * ‖f x - g x‖) * 1 :=
    ((Q x).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul (norm_le_fieldBound Q x)
      (norm_contract_sub_le _ _) (norm_nonneg _) (fieldBound Q).coe_nonneg) (norm_contract_le _)
      (norm_nonneg _) (by positivity))
  have h2 : ‖Q x b (a - b)‖ ≤ fieldBound Q * 1 * (2 * ‖f x - g x‖) :=
    ((Q x).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul (norm_le_fieldBound Q x)
      (norm_contract_le _) (norm_nonneg _) (fieldBound Q).coe_nonneg) (norm_contract_sub_le _ _)
      (norm_nonneg _) (by positivity))
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

/-- The truncation of a continuous function, as a continuous function. -/
def truncationMap (v : C(X, V)) : C(X, U) :=
  ⟨truncationFun Q v,
    (Q.continuous.clm_apply (continuous_contract.comp v.continuous)).clm_apply
      (continuous_contract.comp v.continuous)⟩

/-- The truncation of a continuous function is continuous. -/
theorem truncation_toLp (v : C(X, V)) :
    truncation Q (ContinuousMap.toLp 2 μ ℝ v) = ContinuousMap.toLp 2 μ ℝ (truncationMap Q v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_truncation Q (ContinuousMap.toLp 2 μ ℝ v),
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (truncationMap Q v)] with x h hv ht
  rw [h, ht, truncationFun, hv]
  rfl

/-- Where `|Q(v, v)|² ≥ c |v|⁴`, the truncation pairs with `Q(φ, φ)` to at least
`c (‖φ‖² - vol)`. -/
theorem truncation_inner_lower {c : ℝ} (hc : 0 ≤ c) (v : C(X, V))
    (hQ : ∀ x, c * ‖v x‖ ^ 4 ≤ ‖Q x (v x) (v x)‖ ^ 2) :
    c * (‖ContinuousMap.toLp 2 μ ℝ v‖ ^ 2 - μ.real Set.univ) ≤
      ⟪truncation Q (ContinuousMap.toLp 2 μ ℝ v),
        fieldMul μ Q (ContinuousMap.toLp 4 μ ℝ v) (ContinuousMap.toLp 4 μ ℝ v)⟫ := by
  have hv2 : ‖ContinuousMap.toLp 2 μ ℝ v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [truncation_toLp, fieldMul_toLp, L2.inner_def]
  have hcont : Continuous fun x => ⟪truncationMap Q v x, Q x (v x) (v x)⟫ :=
    (truncationMap Q v).continuous.inner
      ((Q.continuous.clm_apply v.continuous).clm_apply v.continuous)
  have hrhs : ∫ x, ⟪(ContinuousMap.toLp 2 μ ℝ (truncationMap Q v)) x,
      (ContinuousMap.toLp 2 μ ℝ (⟨fun x => Q x (v x) (v x),
        (Q.continuous.clm_apply v.continuous).clm_apply v.continuous⟩ : C(X, U))) x⟫ ∂μ =
      ∫ x, ⟪truncationMap Q v x, Q x (v x) (v x)⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (truncationMap Q v),
      ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (⟨fun x => Q x (v x) (v x),
        (Q.continuous.clm_apply v.continuous).clm_apply v.continuous⟩ : C(X, U))] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  have hvc : Continuous fun x => ‖v x‖ ^ 2 := v.continuous.norm.pow 2
  rw [hrhs, hv2, show c * ((∫ x, ‖v x‖ ^ 2 ∂μ) - μ.real Set.univ) =
      ∫ x, c * (‖v x‖ ^ 2 - 1) ∂μ by
    rw [integral_const_mul, integral_sub (hvc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const 1), integral_const, smul_eq_mul,
      mul_one]]
  refine integral_mono
    (((hvc.sub continuous_const).const_smul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x => ?_
  have hpos : (0 : ℝ) < 1 + ‖v x‖ ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + ‖v x‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖v x‖ ^ 2))⁻¹ =
      (1 + ‖v x‖ ^ 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  show c * (‖v x‖ ^ 2 - 1) ≤ ⟪Q x (contract (v x)) (contract (v x)), Q x (v x) (v x)⟫
  simp only [contract, map_smul, smul_apply, smul_smul]
  rw [hsq,
    real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith [hQ x]

/-- A continuous function pairs with `Q(φ, φ)` to at most a multiple of the square of the `L²`
norm of the continuous function `φ`. -/
theorem abs_inner_fieldMul_le (F : C(X, U)) (v : C(X, V)) :
    |⟪ContinuousMap.toLp 2 μ ℝ F,
        fieldMul μ Q (ContinuousMap.toLp 4 μ ℝ v) (ContinuousMap.toLp 4 μ ℝ v)⟫| ≤
      ‖F‖ * fieldBound Q * ‖ContinuousMap.toLp 2 μ ℝ v‖ ^ 2 := by
  have hb : Integrable (fun x => ‖F‖ * fieldBound Q *
      ‖(ContinuousMap.toLp 2 μ ℝ v) x‖ ^ 2) μ :=
    (((Lp.memLp (ContinuousMap.toLp 2 μ ℝ v)).integrable_norm_pow (by norm_num))).const_mul _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← Real.norm_eq_abs,
    ← integral_const_mul]
  simp only [real_inner_self_eq_norm_sq]
  refine norm_integral_le_of_norm_le hb ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) F,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) v,
    coeFn_fieldMul μ Q (ContinuousMap.toLp 4 μ ℝ v) (ContinuousMap.toLp 4 μ ℝ v)] with
    x hF h2 h4 hm
  rw [hF, h2, hm, h4]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖F x‖ * ‖Q x (v x) (v x)‖ ≤ ‖F‖ * (fieldBound Q * ‖v x‖ * ‖v x‖) := by
        gcongr
        · exact F.norm_coe_le_norm x
        · refine ((Q x).le_opNorm₂ _ _).trans ?_
          gcongr
          exact norm_le_fieldBound Q x
    _ = ‖F‖ * fieldBound Q * ‖v x‖ ^ 2 := by ring

end Truncation

end SeibergWitten
