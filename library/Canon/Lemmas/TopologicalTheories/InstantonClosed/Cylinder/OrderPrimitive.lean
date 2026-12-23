/-
The primitive of a velocity one order higher, and the Fredholm property with terms through it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WindowCompactness
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Terms through the primitive one order higher

Let `(R ∘ V)' = R Z - Am V` along a path of operators `An`, read as `Am` one order lower, with a
left inverse `P` gaining one order up to `R`, and let `J` be the primitive with the weight `w`.
Then `J V` is the image under `R` of a path `η`: applied to it `An` solves an integral equation of
Volterra type, whose forcing is `J Z` up to compact terms.  So a term `k η` changes an operator
`Z + N V` by an invertible factor and a compact operator, and the Fredholm property is kept.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_apply_of_isWeakPath`: the equation one order
  lower.
* `FarTopology.InstantonClosed.Cylinder.isUnit_one_add_primitive`: Volterra operators.
* `FarTopology.InstantonClosed.Cylinder.exists_orderPrimitive`: the gain of one order.
* `FarTopology.InstantonClosed.Cylinder.isFredholm_add_orderPrimitive`: the Fredholm property.
-/

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {w : ℝ → ℝ}
  {J : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- **The equation between two orders.**  A weak solution in the order `m + 1` is differentiable
one order lower. -/
theorem hasDerivAt_apply_of_isWeakPath {S : Type*} [AddCommGroup S] [Module ℝ S] {i : S →ₗ[ℝ] H}
    (hi : DenseRange i) {A : ℝ → S →ₗ[ℝ] H} {B B' : ℝ → H →L[ℝ] H} {R : H →L[ℝ] H} {m : ℕ}
    (hR : Function.Injective (R ^ m : H →L[ℝ] H)) {As : ℝ → H →L[ℝ] H} (hAsc : Continuous As)
    (hAs : ∀ t x φ, ⟪(R ^ m) (As t x), i φ⟫ = ⟪(R ^ (m + 1)) x, A t φ⟫)
    (hB : ∀ t x, (R ^ (m + 1)) (B' t x) = B t ((R ^ (m + 1)) x)) {f v : ℝ → H}
    (hv : Continuous v) (hg : Continuous fun t => f t - B' t (v t))
    (h : IsWeakPath i A B (fun t => (R ^ (m + 1)) (f t)) fun t => (R ^ (m + 1)) (v t)) (t : ℝ) :
    HasDerivAt (fun s => R (v s)) (R (f t - B' t (v t)) - As t (v t)) t := by
  refine hasDerivAt_of_weak hi hR (g := fun s => R (f s - B' s (v s)) - As s (v s))
    ((R.continuous.comp hg).sub (hAsc.clm_apply hv)) (fun φ s => ?_) t
  have he : ∀ x, (R ^ m) (R x) = (R ^ (m + 1)) x := fun x => by
    rw [pow_succ, mul_apply_eq_comp]
  simp only [he]
  refine (h φ s).congr_deriv ?_
  simp only [map_sub, inner_sub_left, he, hAs, hB]
  ring

/-- If `1 + b a` is a unit so is `1 + a b`. -/
theorem isUnit_one_add_mul_comm {A : Type*} [Ring A] {a b : A} (h : IsUnit (1 + b * a)) :
    IsUnit (1 + a * b) := by
  obtain ⟨u, hu⟩ := h
  have h1 := u.mul_inv
  have h2 := u.inv_mul
  rw [hu] at h1 h2
  refine ⟨⟨1 + a * b, 1 - a * ↑u⁻¹ * b, ?_, ?_⟩, rfl⟩
  · calc (1 + a * b) * (1 - a * ↑u⁻¹ * b)
        = 1 + a * b - a * ((1 + b * a) * ↑u⁻¹) * b := by noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 - a * ↑u⁻¹ * b) * (1 + a * b)
        = 1 + a * b - a * (↑u⁻¹ * (1 + b * a)) * b := by noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring

section Primitive

variable (hw : Continuous w) (hwi : Integrable w)
  (hJ : ∀ f t, J f t = ∫ s in Iic t, w s • f s)

include hw hwi hJ

omit [CompleteSpace H] in
/-- The iterates of the primitive of a bounded coefficient decay like a factorial. -/
theorem norm_pow_primitive_apply_le (M : ℝ →ᵇ (H →L[ℝ] H)) (n : ℕ) (f : ℝ →ᵇ H) (t : ℝ) :
    ‖((J * mulOp M) ^ n) f t‖ ≤ (‖M‖ * ∫ s in Iic t, |w s|) ^ n / n.factorial * ‖f‖ := by
  induction n generalizing f t with
  | zero => simpa using f.norm_coe_le_norm t
  | succ n ih =>
    set g := ((J * mulOp M) ^ n) f
    set Ω := fun r => ∫ s in Iic r, |w s| with hΩdef
    have hΩd : ∀ r, HasDerivAt Ω |w r| r := fun r => by
      rw [show Ω = fun r => (∫ s in Iic (0 : ℝ), |w s|) + ∫ s in (0 : ℝ)..r, |w s| from funext
        fun r => by
          rw [hΩdef, ← intervalIntegral.integral_Iic_sub_Iic hwi.abs.integrableOn
            hwi.abs.integrableOn]
          ring]
      exact ((hw.abs.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add _
    have hΩc : Continuous Ω := continuous_iff_continuousAt.2 fun r => (hΩd r).continuousAt
    have hΩ0 : ∀ r, 0 ≤ Ω r := fun r => setIntegral_nonneg measurableSet_Iic fun s _ => abs_nonneg _
    have hΩle : ∀ r, Ω r ≤ ∫ s, |w s| := fun r =>
      setIntegral_le_integral hwi.abs (Eventually.of_forall fun s => abs_nonneg _)
    have hi : Integrable fun s => |w s| * Ω s ^ n :=
      hwi.abs.mul_bdd (c := (∫ s, |w s|) ^ n) (hΩc.pow n).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hΩ0 s) n)]
          exact pow_le_pow_left₀ (hΩ0 s) (hΩle s) n)
    have hint : ∫ s in Iic t, |w s| * Ω s ^ n = Ω t ^ (n + 1) / (n + 1) := by
      rw [integral_Iic_of_hasDerivAt_of_tendsto' (f := fun r => Ω r ^ (n + 1) / (n + 1)) (m := 0)
        (fun r _ => (((hΩd r).pow (n + 1)).div_const (n + 1 : ℝ)).congr_deriv (by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp)) hi.integrableOn ?_]
      · simp
      · have h0 : Tendsto Ω atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
        simpa using ((h0.pow (n + 1)).div_const (n + 1 : ℝ))
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hJ]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (integrable_weight_smul hw hwi _).norm.integrableOn
      ((hi.const_mul (‖M‖ ^ (n + 1) / n.factorial * ‖f‖)).integrableOn) measurableSet_Iic
      fun s _ => ?_).trans ?_)
    · rw [norm_smul, mulOp_apply, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (((M s).le_opNorm _).trans
        (mul_le_mul (M.norm_coe_le_norm s) (ih f s) (norm_nonneg _) (norm_nonneg M)))
        (abs_nonneg _)).trans (le_of_eq ?_)
      rw [mul_pow]
      ring
    · rw [integral_const_mul, hint]
      refine le_of_eq ?_
      rw [Nat.factorial_succ, mul_pow]
      push_cast
      simp only [hΩdef]
      field_simp

/-- **Volterra operators.**  The identity plus the primitive of a bounded coefficient is
invertible. -/
theorem isUnit_one_add_primitive (M : ℝ →ᵇ (H →L[ℝ] H)) :
    IsUnit (1 + J * mulOp M) := by
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop
    (‖M‖ * ∫ s, |w s|)).eventually (Iio_mem_nhds one_pos)).exists
  set T := J * mulOp (-M) with hT
  have hnn : 0 ≤ (‖M‖ * ∫ s, |w s|) ^ n / n.factorial := div_nonneg (pow_nonneg
    (mul_nonneg (norm_nonneg M) (integral_nonneg fun s => abs_nonneg _)) n) (Nat.cast_nonneg _)
  have hle : ‖T ^ n‖ ≤ (‖M‖ * ∫ s, |w s|) ^ n / n.factorial := by
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun f => ?_
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hnn (norm_nonneg f))).2 fun t => ?_
    refine (norm_pow_primitive_apply_le hw hwi hJ (-M) n f t).trans ?_
    rw [show ‖-M‖ = ‖M‖ from norm_neg M]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (norm_nonneg M) (setIntegral_nonneg measurableSet_Iic fun s _ => abs_nonneg _))
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hwi.abs
        (Eventually.of_forall fun s => abs_nonneg _)) (norm_nonneg M)) n) (Nat.cast_nonneg _))
      (norm_nonneg f)
  have hu : IsUnit ((1 - T) * ∑ i ∈ Finset.range n, T ^ i) := by
    rw [mul_neg_geom_sum]
    exact ⟨Units.oneSub (T ^ n) (hle.trans_lt hn), rfl⟩
  have he : 1 + J * mulOp M = 1 - T := ContinuousLinearMap.ext fun f => by
    have h : mulOp (-M) f = -mulOp M f := BoundedContinuousFunction.ext fun t => by simp
    rw [hT, add_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h, map_neg, sub_neg_eq_add]
  rw [he]
  exact ((Commute.one_left _).sub_left
    (Commute.sum_right _ _ _ fun i _ => (Commute.refl _).pow_right i)).isUnit_mul_iff.1 hu |>.1

/-- The derivative of the primitive. -/
theorem hasDerivAt_primitive (f : ℝ →ᵇ H) (t : ℝ) : HasDerivAt (J f) (w t • f t) t := by
  obtain ⟨J', hJ', hd, -⟩ := exists_weightedPrimitive (H := H) hw hwi
  rw [show ⇑(J f) = J' f from funext fun s => (hJ f s).trans (hJ' f s).symm]
  exact hd f t

/-- The primitive starts at zero. -/
theorem tendsto_primitive_atBot (f : ℝ →ᵇ H) : Tendsto (J f) atBot (𝓝 0) := by
  obtain ⟨J', hJ', -, h0, -⟩ := exists_weightedPrimitive (H := H) hw hwi
  rw [show ⇑(J f) = J' f from funext fun s => (hJ f s).trans (hJ' f s).symm]
  exact h0 f

end Primitive

/-- The composites of two bounded paths of operators. -/
theorem exists_compPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M P : ℝ →ᵇ (E →L[ℝ] E)) : ∃ N : ℝ →ᵇ (E →L[ℝ] E), ∀ t, N t = M t ∘L P t :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => M t ∘L P t)
    (M.continuous.clm_comp P.continuous) (‖M‖ * ‖P‖) fun t =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (M.norm_coe_le_norm t)
      (P.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg M)), fun _ => rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {R : H →L[ℝ] H} {Am M₁ M P P₁ U U₁ : ℝ →ᵇ (H →L[ℝ] H)} {μ : ℝ →ᵇ ℝ}
  {V Z : X →L[ℝ] (ℝ →ᵇ H)} {ω : ℝ →ᵇ ℝ}

/-- The coefficient `μ` as a path of operators. -/
def scalarPath (μ : ℝ →ᵇ ℝ) : ℝ →ᵇ (H →L[ℝ] H) :=
  scalePath μ μ.continuous μ.norm_coe_le_norm
    (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))

variable (hwi : Integrable ω) (hJ : ∀ f t, J f t = ∫ s in Iic t, ω s • f s)
  (hμ : ∀ t, HasDerivAt ω (ω t * μ t) t) (hw0 : Tendsto ω atBot (𝓝 0))
  (hAm : ∀ t, HasDerivAt Am (ω t • M₁ t) t) (hM : ∀ t x, M₁ t (R x) = R (M t x))
  (hP : ∀ t x, R (P t x) = P₁ t (R x)) (hU : ∀ t x, R (U t x) = U₁ t (R x))
  (hPA : ∀ t x, P₁ t (Am t x) + U₁ t (R x) = x)
  (hd : ∀ p t, HasDerivAt (fun s => R (V p s)) (R (Z p t) - Am t (V p t)) t)

include hwi hJ hμ hw0 hAm hM hP hU hPA hd in
/-- **The gain of one order.**  The primitive of the velocity is the image of a path, which is
the Volterra solution of the primitive of the right hand side and terms of the velocity alone. -/
theorem exists_orderPrimitive :
    ∃ (η : X →L[ℝ] (ℝ →ᵇ H)) (S : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      S * (1 - J * mulOp M * mulOp P) = 1 ∧ (1 - J * mulOp M * mulOp P) * S = 1 ∧
      (∀ p t, R (η p t) = J (V p) t) ∧
      η = mulOp P ∘L S ∘L (J ∘L Z + J ∘L mulOp (scalarPath μ) ∘L V +
          J ∘L mulOp M ∘L mulOp U ∘L J ∘L V -
          mulOp (scalarPath ω) ∘L V) +
        mulOp U ∘L J ∘L V := by
  have hω : Continuous ω := ω.continuous
  obtain ⟨S, hS1, hS2⟩ : ∃ S, S * (1 - J * mulOp M * mulOp P) = 1 ∧
      (1 - J * mulOp M * mulOp P) * S = 1 := by
    obtain ⟨N, hN⟩ := exists_compPath M P
    obtain ⟨u, hu⟩ := isUnit_one_add_primitive hω hwi hJ (-N)
    have he : 1 - J * mulOp M * mulOp P = ↑u := ContinuousLinearMap.ext fun f => by
      have h : mulOp (-N) f = -mulOp M (mulOp P f) :=
        BoundedContinuousFunction.ext fun t => by simp [hN]
      rw [hu, sub_apply, add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, h,
        map_neg, sub_eq_add_neg]
    exact ⟨↑u⁻¹, by rw [he, u.inv_mul], by rw [he, u.mul_inv]⟩
  set K : X →L[ℝ] (ℝ →ᵇ H) := J ∘L mulOp M ∘L mulOp U ∘L J ∘L V with hK
  set c : X →L[ℝ] (ℝ →ᵇ H) := J ∘L Z + J ∘L mulOp (scalarPath μ) ∘L V + K -
    mulOp (scalarPath ω) ∘L V with hc
  set η : X →L[ℝ] (ℝ →ᵇ H) := mulOp P ∘L S ∘L c + mulOp U ∘L J ∘L V with hη
  refine ⟨η, S, hS1, hS2, fun p t => ?_, rfl⟩
  set ζ := S (c p) with hζ
  have hηt : ∀ t, η p t = P t (ζ t) + U t (J (V p) t) := fun t => rfl
  -- the equation of the Volterra solution
  set g := Z p + mulOp (scalarPath μ) (V p) + mulOp M (η p) with hg
  have hsol : ∀ r, ζ r + ω r • V p r = J g r := fun r => by
    have h := congrArg (fun T => T (c p) r) hS2
    have he : mulOp M (η p) = mulOp M (mulOp P ζ) + mulOp M (mulOp U (J (V p))) := by
      rw [← map_add]
      rfl
    simp only [mul_apply_eq_comp, one_apply_eq_self, sub_apply, BoundedContinuousFunction.coe_sub,
      Pi.sub_apply] at h
    rw [hg, map_add, map_add, he, map_add]
    simp only [hζ, hc, hK, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sub, Pi.add_apply,
      Pi.sub_apply] at h ⊢
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    simp [scalarPath]
    abel
  -- the difference from the operator applied to the primitive
  set D := mulOp Am (J (V p)) - mulOp (BoundedContinuousFunction.const ℝ R) ζ with hD
  have hDt : ∀ r, D r = Am r (J (V p) r) - R (ζ r) := fun r => rfl
  have hRη : ∀ r, R (η p r) = J (V p) r - P₁ r (D r) := fun r => by
    rw [hηt, map_add, hP, hU, hDt, map_sub]
    linear_combination (norm := abel) hPA r (J (V p) r)
  have hDd : ∀ r, HasDerivAt D (ω r • M₁ r (P₁ r (D r))) r := fun r => by
    have h1 := (hAm r).clm_apply (hasDerivAt_primitive hω hwi hJ (V p) r)
    have h2 := (R.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_primitive hω hwi hJ g r)).sub
      ((hμ r).smul (hd p r))
    have h3 : (fun s => R (J g s) - ω s • R (V p s)) = fun s => R (ζ s) := funext fun s => by
      rw [← map_smul, ← map_sub, ← hsol, add_sub_cancel_right]
    have h4 := h1.sub (h2.congr_of_eventuallyEq (.of_eq h3.symm))
    refine (h4.congr_of_eventuallyEq (.of_eq (funext fun s => hDt s))).congr_deriv ?_
    rw [show P₁ r (D r) = J (V p) r - R (η p r) by rw [hRη]; abel, map_sub, hM]
    simp only [hg, scalarPath, BoundedContinuousFunction.coe_add, Pi.add_apply, mulOp_apply,
      scalePath_apply, BoundedContinuousFunction.const_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_sub, mul_smul, smul_apply]
    abel
  have hJ0 := fun f => tendsto_primitive_atBot hω hwi hJ f
  have hD0 : Tendsto D atBot (𝓝 0) := by
    have h1 : Tendsto (fun r => Am r (J (V p) r)) atBot (𝓝 0) :=
      squeeze_zero_norm (fun r => ((Am r).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Am.norm_coe_le_norm r) (norm_nonneg _)))
        (by simpa using (hJ0 (V p)).norm.const_mul ‖Am‖)
    have h2 : Tendsto (fun r => R (ζ r)) atBot (𝓝 0) := by
      have h3 : Tendsto (fun r => ω r • V p r) atBot (𝓝 0) :=
        squeeze_zero_norm (fun r => (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left ((V p).norm_coe_le_norm r) (norm_nonneg _)))
          (by simpa using hw0.norm.mul_const ‖V p‖)
      have h4 : Tendsto (fun r => ζ r) atBot (𝓝 0) := by
        simpa [← hsol] using (hJ0 g).sub h3
      simpa [Function.comp_def] using (R.continuous.tendsto 0).comp h4
    simpa [← hDt] using h1.sub h2
  -- so it is the primitive of itself, hence zero
  obtain ⟨N₀, hN₀⟩ := exists_compPath M₁ P₁
  set N := -N₀ with hNdef
  have hfix : D + J (mulOp N D) = 0 := BoundedContinuousFunction.ext fun r => by
    have hdd : ∀ q, HasDerivAt (fun s => D s + J (mulOp N D) s) 0 q := fun q =>
      ((hDd q).add (hasDerivAt_primitive hω hwi hJ (mulOp N D) q)).congr_deriv (by
        simp [hNdef, hN₀])
    have hc0 : ∀ q, D q + J (mulOp N D) q = D r + J (mulOp N D) r := fun q =>
      is_const_of_deriv_eq_zero (fun s => (hdd s).differentiableAt) (fun s => (hdd s).deriv) q r
    have hlim : Tendsto (fun q => D q + J (mulOp N D) q) atBot (𝓝 0) := by
      simpa using hD0.add (hJ0 (mulOp N D))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun q => (hc0 q).symm) hlim
  obtain ⟨u, hu⟩ := isUnit_one_add_primitive hω hwi hJ N
  have hzero : D = 0 := by
    have h1 : (u : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) D = 0 := by
      rw [hu]
      exact hfix
    have h := DFunLike.congr_fun u.inv_mul D
    rw [mul_apply_eq_comp, h1, map_zero, one_apply_eq_self] at h
    exact h.symm
  rw [hRη, hzero, BoundedContinuousFunction.coe_zero, Pi.zero_apply, map_zero, sub_zero]

include hwi hJ hμ hw0 hAm hM hP hU hPA hd in
/-- **The Fredholm property with a term through the primitive.**  If `Z + N V` is Fredholm, so is
`Z + N V + k η` for the path `η` one order higher. -/
theorem isFredholm_add_orderPrimitive [CompleteSpace X] (hR : Function.Injective R)
    (hV : ∀ m : ℝ →ᵇ (H →L[ℝ] H), (∀ c > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ c) →
      IsCompactOperator (mulOp m ∘L V))
    (hω0 : ∀ c > 0, ∃ a, ∀ t, a ≤ |t| → ‖ω t‖ ≤ c) (N k : ℝ →ᵇ (H →L[ℝ] H))
    (hF : (Z + mulOp N ∘L V).IsFredholm) {η : X →L[ℝ] (ℝ →ᵇ H)}
    (hη : ∀ p t, R (η p t) = J (V p) t) : (Z + mulOp N ∘L V + mulOp k ∘L η).IsFredholm := by
  obtain ⟨η', S, hS1, hS2, hη', heq⟩ :=
    exists_orderPrimitive hwi hJ hμ hw0 hAm hM hP hU hPA hd
  obtain rfl : η = η' := ContinuousLinearMap.ext fun p => BoundedContinuousFunction.ext fun t =>
    hR ((hη p t).trans (hη' p t).symm)
  have hω : Continuous ω := ω.continuous
  -- the invertible factor
  obtain ⟨MP, hMP⟩ := exists_compPath M P
  obtain ⟨kP, hkP⟩ := exists_compPath k P
  have hcomp : ∀ {L L' L'' : ℝ →ᵇ (H →L[ℝ] H)}, (∀ t, L t = L' t ∘L L'' t) →
      mulOp L = mulOp L' * mulOp L'' := fun hL =>
    ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun t => by simp [hL]
  have hS : IsUnit S := ⟨⟨S, _, hS1, hS2⟩, rfl⟩
  have hunit : IsUnit (1 + mulOp k * mulOp P * S * J) := by
    have h1 : IsUnit (1 + J * mulOp (kP - MP)) := isUnit_one_add_primitive hω hwi hJ (kP - MP)
    have he : mulOp (kP - MP) = mulOp k * mulOp P - mulOp M * mulOp P := by
      rw [← hcomp hMP, ← hcomp hkP]
      exact ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun t => by simp
    refine isUnit_one_add_mul_comm ?_
    have h2 : 1 + J * (mulOp k * mulOp P * S) =
        (1 + J * mulOp (kP - MP)) * S := by
      conv_lhs => rw [← hS2]
      simp only [he, sub_mul, add_mul, one_mul, mul_sub, mul_assoc]
      abel
    rw [h2]
    exact h1.mul hS
  obtain ⟨Φ, hΦ⟩ := hunit
  let e : (ℝ →ᵇ H) ≃L[ℝ] (ℝ →ᵇ H) := ContinuousLinearEquiv.ofUnit Φ
  have hfred : ((e : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) ∘L (Z + mulOp N ∘L V)).IsFredholm := by
    have := hF.finite_ker
    have := hF.finite_coker
    refine isFredholm_of_finite_ker_coker ?_ ?_
    · rw [show ((e : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) ∘L (Z + mulOp N ∘L V)).ker =
        (Z + mulOp N ∘L V).ker from Submodule.ext fun p => by
          simp [LinearMap.mem_ker, ← map_add]]
      infer_instance
    · refine Module.Finite.equiv (Submodule.Quotient.equiv (Z + mulOp N ∘L V).range _
        e.toLinearEquiv ?_)
      exact (LinearMap.range_comp _ _).symm
  -- the compact remainder
  have hJM : ∀ L : ℝ →ᵇ (H →L[ℝ] H), IsCompactOperator (J ∘L mulOp L ∘L V) :=
    isCompactOperator_weightedPrimitive_comp hV hω hwi hJ
  have hJV : IsCompactOperator (J ∘L V) := by
    refine Eq.mpr (congrArg IsCompactOperator (funext fun p => ?_))
      (hJM (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)))
    exact congrArg J (BoundedContinuousFunction.ext fun t => rfl)
  have hωV : IsCompactOperator (mulOp (scalarPath ω) ∘L V) := hV _ fun c hc => by
    obtain ⟨a, ha⟩ := hω0 c hc
    refine ⟨a, fun t ht => ?_⟩
    simp only [scalarPath, scalePath_apply, BoundedContinuousFunction.const_apply, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (ha t ht)
  set c : X →L[ℝ] (ℝ →ᵇ H) := J ∘L mulOp (scalarPath μ) ∘L V +
    J ∘L mulOp M ∘L mulOp U ∘L J ∘L V - mulOp (scalarPath ω) ∘L V - J ∘L mulOp N ∘L V
  have hc : IsCompactOperator c :=
    (((hJM _).add (hJV.clm_comp (J ∘L mulOp M ∘L mulOp U))).sub hωV).sub (hJM N)
  have hK : IsCompactOperator (mulOp k ∘L mulOp P ∘L S ∘L c +
      mulOp k ∘L mulOp U ∘L J ∘L V) :=
    (hc.clm_comp (mulOp k ∘L mulOp P ∘L S)).add (hJV.clm_comp (mulOp k ∘L mulOp U))
  have h := (FloerAnalysis.isFredholm_add_compact hfred hK).1
  have he : ∀ f, e f = f + mulOp k (mulOp P (S (J f))) := fun f =>
    (congrArg (fun T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => T f) hΦ).trans rfl
  refine Eq.mpr (congrArg ContinuousLinearMap.IsFredholm ?_) h
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [c, heq, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub,
    ContinuousLinearEquiv.coe_coe, he]
  abel

end FarTopology.InstantonClosed.Cylinder

end
