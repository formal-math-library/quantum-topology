/-
Vector-valued Wirtinger derivatives, integration by parts and a mean value inequality.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Calculus on the plane for vector-valued functions

The Wirtinger derivatives of functions on the plane with values in a complex normed space, their
chain rules, integration by parts against functions with compact support in an open set, and the
bound of the differences of a function on a convex compact set by the integral of its derivative.

## Main results

* `LowDimensionalTopology.TwistedHodge.integral_inner_dz_eq_zero`: a holomorphic function is orthogonal to
  `∂` of a test function.
* `LowDimensionalTopology.TwistedHodge.exists_norm_integral_smul_sub_le`: the mean value inequality.
-/

open Complex MeasureTheory Set Filter Topology
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The derivative `∂f = (∂ₓf - i ∂ᵧf) / 2` of a vector-valued function. -/
def dz (f : ℂ → V) (z : ℂ) : V :=
  (2⁻¹ : ℂ) • (fderiv ℝ f z 1 - I • fderiv ℝ f z I)

/-- The derivative `∂̄f = (∂ₓf + i ∂ᵧf) / 2` of a vector-valued function. -/
def dzbar (f : ℂ → V) (z : ℂ) : V :=
  (2⁻¹ : ℂ) • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)

/-- For scalar functions `∂` is the Wirtinger derivative. -/
theorem dz_eq_wirtinger (f : ℂ → ℂ) : dz f = wirtinger f := by
  funext z; simp only [dz, wirtinger, smul_eq_mul]; ring

/-- For scalar functions `∂̄` is the Wirtinger derivative. -/
theorem dzbar_eq_wirtingerBar (f : ℂ → ℂ) : dzbar f = wirtingerBar f := by
  funext z; simp only [dzbar, wirtingerBar, smul_eq_mul]; ring

/-- The real derivative from `∂` and `∂̄`. -/
theorem fderiv_apply_eq_dz (f : ℂ → V) (z v : ℂ) :
    fderiv ℝ f z v = v • dz f z + conj v • dzbar f z := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  rw [dz, dzbar]
  match_scalars <;> apply Complex.ext <;> simp
  all_goals ring

/-- The derivatives `∂` and `∂̄` are read off the real derivative. -/
theorem dz_eq_of_hasFDerivAt {f : ℂ → V} {z : ℂ} {L : ℂ →L[ℝ] V} (hf : HasFDerivAt f L z) {a b : V}
    (h : ∀ v, L v = v • a + conj v • b) : dz f z = a ∧ dzbar f z = b := by
  constructor <;> simp only [dz, dzbar, hf.fderiv, h, map_one, conj_I]
  · match_scalars <;> apply Complex.ext <;> simp
    all_goals norm_num
  · match_scalars <;> apply Complex.ext <;> simp
    all_goals norm_num

/-- Functions equal near a point have the same derivatives there. -/
theorem dz_congr {f g : ℂ → V} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dz f z = dz g z ∧ dzbar f z = dzbar g z := by
  rw [dz, dzbar, h.fderiv_eq]; exact ⟨rfl, rfl⟩

/-- The derivatives vanish off the closed support. -/
theorem dz_of_notMem_tsupport {f : ℂ → V} {z : ℂ} (h : z ∉ tsupport f) :
    dz f z = 0 ∧ dzbar f z = 0 := by
  simp [dz, dzbar, fderiv_of_notMem_tsupport ℝ h]

/-- The derivatives of a sum. -/
theorem dz_add {f g : ℂ → V} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (f + g) z = dz f z + dz g z ∧ dzbar (f + g) z = dzbar f z + dzbar g z := by
  refine dz_eq_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt) fun v => ?_
  simp only [_root_.add_apply, fderiv_apply_eq_dz, smul_add]
  abel

/-- The derivatives commute with complex linear maps. -/
theorem dz_clm {f : ℂ → V} {z : ℂ} (L : V →L[ℂ] W) (hf : DifferentiableAt ℝ f z) :
    dz (fun w => L (f w)) z = L (dz f z) ∧ dzbar (fun w => L (f w)) z = L (dzbar f z) := by
  refine dz_eq_of_hasFDerivAt ((L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt) fun v => ?_
  simp [fderiv_apply_eq_dz, map_add, map_smul]

/-- The derivatives of a multiple. -/
theorem dz_const_smul {f : ℂ → V} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    dz (fun w => c • f w) z = c • dz f z ∧ dzbar (fun w => c • f w) z = c • dzbar f z :=
  dz_clm (c • ContinuousLinearMap.id ℂ V) hf

/-- The derivatives of a scalar function times a constant vector. -/
theorem dz_smul_vec {φ : ℂ → ℂ} {z : ℂ} (e : V) (hφ : DifferentiableAt ℝ φ z) :
    dz (fun w => φ w • e) z = wirtinger φ z • e ∧
      dzbar (fun w => φ w • e) z = wirtingerBar φ z • e := by
  rw [← dz_eq_wirtinger, ← dzbar_eq_wirtingerBar]
  exact dz_clm ((ContinuousLinearMap.id ℂ ℂ).smulRight e) hφ

/-- The chain rule for a holomorphic change of variable. -/
theorem dz_comp {f : ℂ → V} {m : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (m z))
    (hm : DifferentiableAt ℂ m z) :
    dz (f ∘ m) z = deriv m z • dz f (m z) ∧
      dzbar (f ∘ m) z = conj (deriv m z) • dzbar f (m z) := by
  refine dz_eq_of_hasFDerivAt (hf.hasFDerivAt.comp z (hm.hasFDerivAt.restrictScalars ℝ))
    fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    fderiv_eq_smul_deriv, smul_eq_mul, fderiv_apply_eq_dz, map_mul, smul_smul, smul_smul]

/-- The derivatives of a function of class `C¹` on an open set are continuous there. -/
theorem continuousOn_dz {f : ℂ → V} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (dz f) U ∧ ContinuousOn (dzbar f) U := by
  have h : ∀ v, ContinuousOn (fun w => fderiv ℝ f w v) U := fun v =>
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact ⟨((h 1).sub ((h I).const_smul I)).const_smul _,
    ((h 1).add ((h I).const_smul I)).const_smul _⟩

/-- The operator norm of the derivative is at most the sum of those of `∂` and `∂̄`. -/
theorem norm_fderiv_le_dz (f : ℂ → V) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖dz f z‖ + ‖dzbar f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_apply_eq_dz, add_mul]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp [norm_smul, mul_comm]

section Parts

variable {U : Set ℂ}

/-- A product of a function continuous on an open set with one supported in a compact part of
it is integrable. -/
theorem integrable_mul_of_tsupport_subset (hU : IsOpen U) {G φ : ℂ → ℂ} (hG : ContinuousOn G U)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    Integrable fun z => G z * φ z := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
  refine ContinuousOn.continuous_of_tsupport_subset (hG.mul hφ.continuousOn) hU
    ((tsupport_mul_subset_right (f := G) (g := φ)).trans hsub)

/-- **Integration by parts.** -/
theorem integral_fderiv_mul_eq_neg (hU : IsOpen U) {G φ : ℂ → ℂ} (hG : ContDiffOn ℝ 1 G U)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) (v : ℂ) :
    ∫ z, fderiv ℝ G z v * φ z = -∫ z, G z * fderiv ℝ φ z v := by
  have h1 : ContinuousOn (fun z => fderiv ℝ G z v) U :=
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hsub' : tsupport (fun z => fderiv ℝ φ z v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hsub
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := G) (g := φ) (v := v)
    (integrable_mul_of_tsupport_subset hU h1 hφ.continuous hc hsub)
    (integrable_mul_of_tsupport_subset hU hG.continuousOn
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ v) hsub')
    (integrable_mul_of_tsupport_subset hU hG.continuousOn hφ.continuous hc hsub)
    (fun x hx => (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hx)))
    fun x _ => (hφ.differentiable one_ne_zero).differentiableAt, neg_neg]

/-- Integration by parts for the Wirtinger derivatives. -/
theorem integral_wirtinger_mul_eq_neg (hU : IsOpen U) {G φ : ℂ → ℂ} (hG : ContDiffOn ℝ 1 G U)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    (∫ z, wirtinger G z * φ z = -∫ z, G z * wirtinger φ z) ∧
      ∫ z, wirtingerBar G z * φ z = -∫ z, G z * wirtingerBar φ z := by
  have h : ∀ v, ContinuousOn (fun z => fderiv ℝ G z v) U := fun v =>
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hi : ∀ v, Integrable fun z => fderiv ℝ G z v * φ z := fun v =>
    integrable_mul_of_tsupport_subset hU (h v) hφ.continuous hc hsub
  have hi' : ∀ v, Integrable fun z => G z * fderiv ℝ φ z v := fun v =>
    integrable_mul_of_tsupport_subset hU hG.continuousOn
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hsub)
  have e := fun v => integral_fderiv_mul_eq_neg hU hG hφ hc hsub v
  constructor
  · rw [show (fun z => wirtinger G z * φ z) = fun z => (2⁻¹ : ℂ) * (fderiv ℝ G z 1 * φ z) -
        (I / 2) * (fderiv ℝ G z I * φ z) by funext z; rw [wirtinger]; ring,
      show (fun z => G z * wirtinger φ z) = fun z => (2⁻¹ : ℂ) * (G z * fderiv ℝ φ z 1) -
        (I / 2) * (G z * fderiv ℝ φ z I) by funext z; rw [wirtinger]; ring,
      integral_sub ((hi 1).const_mul _) ((hi I).const_mul _),
      integral_sub ((hi' 1).const_mul _) ((hi' I).const_mul _)]
    simp only [integral_const_mul, e]
    ring
  · rw [show (fun z => wirtingerBar G z * φ z) = fun z => (2⁻¹ : ℂ) * (fderiv ℝ G z 1 * φ z) +
        (I / 2) * (fderiv ℝ G z I * φ z) by funext z; rw [wirtingerBar]; ring,
      show (fun z => G z * wirtingerBar φ z) = fun z => (2⁻¹ : ℂ) * (G z * fderiv ℝ φ z 1) +
        (I / 2) * (G z * fderiv ℝ φ z I) by funext z; rw [wirtingerBar]; ring,
      integral_add ((hi 1).const_mul _) ((hi I).const_mul _),
      integral_add ((hi' 1).const_mul _) ((hi' I).const_mul _)]
    simp only [integral_const_mul, e]
    ring

/-- The mixed derivatives of a function of class `C²` agree. -/
theorem wirtinger_wirtingerBar_comm {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    wirtinger (wirtingerBar φ) z = wirtingerBar (wirtinger φ) z := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hv : ∀ v w, fderiv ℝ (fun x => fderiv ℝ φ x v) z w = fderiv ℝ (fderiv ℝ φ) z w v :=
    fun v w => by
      rw [fderiv_clm_apply hd.differentiableAt (differentiableAt_const v)]
      simp
  have hdv : ∀ v, DifferentiableAt ℝ (fun x => fderiv ℝ φ x v) z := fun v =>
    hd.differentiableAt.clm_apply (differentiableAt_const v)
  have hs : fderiv ℝ (fderiv ℝ φ) z I 1 = fderiv ℝ (fderiv ℝ φ) z 1 I :=
    (ContDiffAt.isSymmSndFDerivAt (hφ.contDiffAt (x := z)) (by simp)).eq I 1
  have e1 : fderiv ℝ (wirtingerBar φ) z = (2⁻¹ : ℂ) •
      (fderiv ℝ (fun x => fderiv ℝ φ x 1) z + I • fderiv ℝ (fun x => fderiv ℝ φ x I) z) := by
    refine (HasFDerivAt.congr_of_eventuallyEq
      (((hdv 1).hasFDerivAt.add ((hdv I).hasFDerivAt.const_mul I)).const_mul (2⁻¹ : ℂ))
      (Eventually.of_forall fun x => ?_)).fderiv
    simp only [wirtingerBar, Pi.add_apply]; ring
  have e2 : fderiv ℝ (wirtinger φ) z = (2⁻¹ : ℂ) •
      (fderiv ℝ (fun x => fderiv ℝ φ x 1) z - I • fderiv ℝ (fun x => fderiv ℝ φ x I) z) := by
    refine (HasFDerivAt.congr_of_eventuallyEq
      (((hdv 1).hasFDerivAt.sub ((hdv I).hasFDerivAt.const_mul I)).const_mul (2⁻¹ : ℂ))
      (Eventually.of_forall fun x => ?_)).fderiv
    simp only [wirtinger, Pi.sub_apply]; ring
  simp only [wirtinger, wirtingerBar] at e1 e2 ⊢
  simp only [e1, e2, _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul, hv, hs]
  ring

/-- The two derivatives of a function pair in one way with those of a test function: the
closedness of `df`. -/
theorem integral_wirtinger_mul_wirtingerBar (hU : IsOpen U) {G φ : ℂ → ℂ}
    (hG : ContDiffOn ℝ 1 G U) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    ∫ z, wirtingerBar G z * wirtinger φ z = ∫ z, wirtinger G z * wirtingerBar φ z := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hdv : ∀ v, ContDiff ℝ 1 fun x => fderiv ℝ φ x v := fun v =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hw : ContDiff ℝ 1 (wirtinger φ) :=
    ((hdv 1).sub (contDiff_const.mul (hdv I))).div_const 2
  have hwb : ContDiff ℝ 1 (wirtingerBar φ) :=
    ((hdv 1).add (contDiff_const.mul (hdv I))).div_const 2
  have hs : tsupport (wirtinger φ) ⊆ U ∧ tsupport (wirtingerBar φ) ⊆ U :=
    ⟨(closure_minimal (fun x (hx : wirtinger φ x ≠ 0) => by_contra fun h =>
      hx (wirtinger_of_notMem_tsupport h).1) (isClosed_tsupport φ)).trans hsub,
      (closure_minimal (fun x (hx : wirtingerBar φ x ≠ 0) => by_contra fun h =>
      hx (wirtinger_of_notMem_tsupport h).2) (isClosed_tsupport φ)).trans hsub⟩
  have := hasCompactSupport_wirtinger hc
  rw [(integral_wirtinger_mul_eq_neg hU hG hw this.1 hs.1).2,
    (integral_wirtinger_mul_eq_neg hU hG hwb this.2 hs.2).1]
  simp only [wirtinger_wirtingerBar_comm hφ]

end Parts

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : Set ℂ}

/-- The derivatives of an inner product. -/
theorem wirtinger_inner {A B : ℂ → E} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    wirtinger (fun w => inner ℂ (A w) (B w)) z =
        inner ℂ (dzbar A z) (B z) + inner ℂ (A z) (dz B z) ∧
      wirtingerBar (fun w => inner ℂ (A w) (B w)) z =
        inner ℂ (dz A z) (B z) + inner ℂ (A z) (dzbar B z) := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_inner_apply ℂ hA hB, fderiv_apply_eq_dz A, fderiv_apply_eq_dz B]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_conj]
  ring

/-- A holomorphic function is orthogonal to `∂`, an antiholomorphic one to `∂̄`, of every test
function supported in its domain. -/
theorem integral_inner_dz_eq_zero (hU : IsOpen U) {A : ℂ → E} (hA : ContDiffOn ℝ 1 A U)
    {ψ : ℂ → E} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ U) :
    ((∀ z ∈ U, dzbar A z = 0) → ∫ z, inner ℂ (A z) (dz ψ z) = 0) ∧
      ((∀ z ∈ U, dz A z = 0) → ∫ z, inner ℂ (A z) (dzbar ψ z) = 0) := by
  set F : ℂ → ℂ := fun w => inner ℂ (A w) (ψ w) with hF
  have hts : tsupport F ⊆ tsupport ψ :=
    closure_mono fun w hw h => hw (by simp [hF, h])
  have hFd : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ U
    · exact (hA.contDiffAt (hU.mem_nhds hw)).inner ℂ hψ.contDiffAt
    · exact contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hsub (hts h)))
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport _) hts
  have key : ∀ z, ((∀ z ∈ U, dzbar A z = 0) → inner ℂ (A z) (dz ψ z) = wirtinger F z) ∧
      ((∀ z ∈ U, dz A z = 0) → inner ℂ (A z) (dzbar ψ z) = wirtingerBar F z) := by
    intro z
    by_cases hz : z ∈ U
    · have h := wirtinger_inner ((hA.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz))
        ((hψ.differentiable one_ne_zero).differentiableAt (x := z))
      exact ⟨fun e => by rw [h.1, e z hz, inner_zero_left, zero_add],
        fun e => by rw [h.2, e z hz, inner_zero_left, zero_add]⟩
    · have hz' : z ∉ tsupport ψ := fun h => hz (hsub h)
      have hz'' : z ∉ tsupport F := fun h => hz' (hts h)
      simp [dz_of_notMem_tsupport hz', wirtinger_of_notMem_tsupport hz'']
  have hi := integral_wirtinger_eq_zero hFd hFc
  exact ⟨fun e => by simp only [fun z => (key z).1 e, hi.1],
    fun e => by simp only [fun z => (key z).2 e, hi.2]⟩

end Inner

section MeanValue

variable [CompleteSpace V] {U K : Set ℂ} {g : ℂ → V}

/-- Two values of a function on a convex set differ by at most the integral of its derivative
along the segment. -/
theorem enorm_sub_le_lintegral_segment (hU : IsOpen U) (hK : Convex ℝ K) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    ‖g x - g y‖ₑ ≤
      ‖x - y‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, K.indicator (fun w => ‖fderiv ℝ g w‖ₑ)
          (y + t • (x - y)) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ K := fun t ht =>
    hK.add_smul_sub_mem hy hx ht
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (y + t • (x - y)))
      (fderiv ℝ g (y + t • (x - y)) (x - y)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine ((hg.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU (hseg t ht)))).hasFDerivAt.comp_hasDerivAt t ?_
    simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ g (y + t • (x - y)) (x - y)) (uIcc 0 1) := by
    refine ContinuousOn.clm_apply ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (by fun_prop) fun t ht => hKU (hseg t ?_)) continuousOn_const
    rwa [uIcc_of_le zero_le_one] at ht
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at e
  rw [← e, intervalIntegral.integral_of_le zero_le_one, ← lintegral_const_mul' _ _ enorm_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht => ?_))
  rw [indicator_of_mem (hseg t (Ioc_subset_Icc_self ht)), mul_comm]
  exact ContinuousLinearMap.le_opENorm _ _

/-- On a convex compact set the mean difference of the values of a function is bounded by a
multiple of the integral of its derivative. -/
theorem exists_lintegral_enorm_sub_le (hK : IsCompact K) (hKc : Convex ℝ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set ℂ) (g : ℂ → V), IsOpen U → K ⊆ U → ContDiffOn ℝ 1 g U →
      ∫⁻ x in K, ∫⁻ y in K, ‖g x - g y‖ₑ ≤ C * ∫⁻ w in K, ‖fderiv ℝ g w‖ₑ := by
  let D : Set ℂ := (fun p : ℂ × ℂ => p.1 - p.2) '' K ×ˢ K
  have hD : IsCompact D := (hK.prod hK).image (by fun_prop)
  refine ⟨∫⁻ v in D, ‖v‖ₑ, (IntegrableOn.setLIntegral_lt_top
    (continuous_norm.continuousOn.integrableOn_compact hD) |>.trans_le' (lintegral_mono fun v => by
      rw [← ofReal_norm])).ne, fun U g hU hKU hg => ?_⟩
  set H : ℂ → ℝ≥0∞ := K.indicator fun w => ‖fderiv ℝ g w‖ₑ with hH
  have hHm : Measurable H := (measurable_fderiv ℝ g).enorm.indicator hK.measurableSet
  let B : ℂ → ℂ → ℝ≥0∞ := fun x y => K.indicator (fun _ => K.indicator
    (fun y => ‖x - y‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y))) y) x
  have hBm : Measurable (Function.uncurry B) := by
    have : Function.uncurry B = (K ×ˢ K).indicator fun p : ℂ × ℂ =>
        ‖p.1 - p.2‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, H (p.2 + t • (p.1 - p.2)) := by
      funext ⟨x, y⟩; by_cases h1 : x ∈ K <;> by_cases h2 : y ∈ K <;>
        simp [B, h1, h2, Function.uncurry]
    rw [this]
    exact ((measurable_fst.sub measurable_snd).enorm.mul (Measurable.lintegral_prod_right'
      (f := fun q : (ℂ × ℂ) × ℝ => H (q.1.2 + q.2 • (q.1.1 - q.1.2)))
      (hHm.comp (by fun_prop)))).indicator (hK.measurableSet.prod hK.measurableSet)
  calc ∫⁻ x in K, ∫⁻ y in K, ‖g x - g y‖ₑ
      ≤ ∫⁻ x in K, ∫⁻ y in K, B x y := setLIntegral_mono_ae' hK.measurableSet
        (Eventually.of_forall fun x hx => setLIntegral_mono_ae' hK.measurableSet
          (Eventually.of_forall fun y hy => by
            simpa [B, hx, hy] using enorm_sub_le_lintegral_segment hU hKc hKU hg hx hy))
    _ ≤ ∫⁻ x, ∫⁻ y, B x y :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x =>
          setLIntegral_le_lintegral _ _)
    _ = ∫⁻ v, ∫⁻ x, B x (x - v) := by
        rw [← lintegral_lintegral_swap (f := fun x v => B x (x - v))
          (hBm.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))).aemeasurable]
        exact lintegral_congr fun x => (lintegral_sub_left_eq_self (B x) x).symm
    _ ≤ ∫⁻ v, D.indicator (fun v => ‖v‖ₑ) v * ∫⁻ w, H w := lintegral_mono fun v => by
        by_cases hv : v ∈ D
        · rw [indicator_of_mem hv]
          calc ∫⁻ x, B x (x - v)
              ≤ ∫⁻ x, ‖v‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, H (x - (1 - t) • v) :=
                lintegral_mono fun x => by
                  by_cases h1 : x ∈ K <;> by_cases h2 : x - v ∈ K <;> simp [B, h1, h2]
                  refine mul_le_mul' le_rfl (le_of_eq (lintegral_congr fun t => congrArg H ?_))
                  ring
            _ = ‖v‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, H (x - (1 - t) • v) := by
                rw [lintegral_const_mul' _ _ enorm_ne_top]
                congr 1
                exact lintegral_lintegral_swap
                  (f := fun (x : ℂ) (t : ℝ) => H (x - (1 - t) • v))
                  (hHm.comp (by fun_prop)).aemeasurable
            _ = ‖v‖ₑ * ∫⁻ w, H w := by simp [lintegral_sub_right_eq_self H]
        · rw [indicator_of_notMem hv, zero_mul]
          refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_))
          by_cases h1 : x ∈ K <;> by_cases h2 : x - v ∈ K <;> simp [B, h1, h2]
          exact absurd ⟨(x, x - v), ⟨h1, h2⟩, by simp⟩ hv
    _ = (∫⁻ v in D, ‖v‖ₑ) * ∫⁻ w in K, ‖fderiv ℝ g w‖ₑ := by
        rw [lintegral_mul_const _ (measurable_enorm.indicator hD.measurableSet),
          lintegral_indicator hD.measurableSet, hH, lintegral_indicator hK.measurableSet]

/-- **Mean value inequality.** Two averages of a function over a convex compact set differ by at
most a multiple of the integral of its derivative. -/
theorem exists_norm_integral_smul_sub_le (hK : IsCompact K) (hKc : Convex ℝ K) {f χ : ℂ → ℂ}
    (hf : Continuous f) (hχ : Continuous χ) (hfK : tsupport f ⊆ K) (hχK : tsupport χ ⊆ K) :
    ∃ C : ℝ, ∀ (U : Set ℂ) (g : ℂ → V), IsOpen U → K ⊆ U → ContDiffOn ℝ 1 g U →
      ‖(∫ y, χ y) • (∫ x, f x • g x) - (∫ x, f x) • ∫ y, χ y • g y‖ ≤
        C * ∫ w in K, ‖fderiv ℝ g w‖ := by
  obtain ⟨C, hC, hle⟩ := exists_lintegral_enorm_sub_le (V := V) hK hKc
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  refine ⟨max a 0 * max b 0 * C.toReal, fun U g hU hKU hg => ?_⟩
  have hgc : ContinuousOn g K := hg.continuousOn.mono hKU
  have hin : IntegrableOn (fun w => ‖fderiv ℝ g w‖) K :=
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).norm.integrableOn_compact hK
  have hif : IntegrableOn (fun x => f x • g x) K :=
    (hf.continuousOn.smul hgc).integrableOn_compact hK
  have hiχ : IntegrableOn (fun x => χ x • g x) K :=
    (hχ.continuousOn.smul hgc).integrableOn_compact hK
  have hif1 : IntegrableOn f K := hf.continuousOn.integrableOn_compact hK
  have hiχ1 : IntegrableOn χ K := hχ.continuousOn.integrableOn_compact hK
  have e : ∀ h : ℂ → V, (∀ z ∉ K, h z = 0) → ∫ z, h z = ∫ z in K, h z := fun h hh =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hh).symm
  have e' : ∀ h : ℂ → ℂ, (∀ z ∉ K, h z = 0) → ∫ z, h z = ∫ z in K, h z := fun h hh =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hh).symm
  have hf0 : ∀ z ∉ K, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hfK h)
  have hχ0 : ∀ z ∉ K, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hχK h)
  rw [e _ fun z hz => by simp [hf0 z hz], e _ fun z hz => by simp [hχ0 z hz], e' f hf0, e' χ hχ0]
  have key : (∫ y in K, χ y) • (∫ x in K, f x • g x) - (∫ x in K, f x) • ∫ y in K, χ y • g y =
      ∫ x in K, ∫ y in K, (f x * χ y) • (g x - g y) := by
    have h : ∀ x, ∫ y in K, (f x * χ y) • (g x - g y) =
        (∫ y in K, χ y) • f x • g x - f x • ∫ y in K, χ y • g y := fun x => by
      simp only [smul_sub, ← smul_smul]
      refine (integral_sub ((hiχ1.smul_const (g x)).smul (f x)) (hiχ.smul (f x))).trans ?_
      simp only [Pi.smul_apply, integral_smul, integral_smul_const]
      rw [smul_comm]
    simp only [h]
    refine Eq.trans ?_ (integral_sub (hif.smul (∫ y in K, χ y)) (hif1.smul_const _)).symm
    simp only [Pi.smul_apply, integral_smul, integral_smul_const]
  rw [key]
  have step : ∫⁻ x in K, ∫⁻ y in K, ‖(f x * χ y) • (g x - g y)‖ₑ ≤
      ENNReal.ofReal (max a 0 * max b 0) * (C * ∫⁻ w in K, ‖fderiv ℝ g w‖ₑ) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (hle U g hU hKU hg))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun x hx => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun y hy => ?_)
    rw [enorm_smul, ← ofReal_norm (f x * χ y), norm_mul]
    gcongr
    exacts [le_max_of_le_left (ha x hx), le_max_of_le_left (hb y hy)]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  rw [mul_assoc]
  have e2 : ENNReal.ofReal (max a 0 * max b 0) * (C * ∫⁻ w in K, ‖fderiv ℝ g w‖ₑ) =
      ENNReal.ofReal (max a 0 * max b 0 * (C.toReal * ∫ w in K, ‖fderiv ℝ g w‖)) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm
      (((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).integrableOn_compact hK)]
    conv_lhs => rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((le_trans ?_ step).trans e2.le)
  refine lintegral_mono fun x => ?_
  simpa [ofReal_norm] using enorm_integral_le_lintegral_enorm (fun y => (f x * χ y) • (g x - g y))

end MeanValue

end LowDimensionalTopology.TwistedHodge
