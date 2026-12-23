import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Gluing

/-!
# Gluing non-degenerate triangulations

The partition function of a gluing is the limit of the pairings with shrinking Gaussians of the
differences of identified variables, cut off by widening Gaussians.  For each value of the rescaled
differences the integral over the other variables is a damped integral of the gluing.

## Main results

* `OrderedTriangulation.Shape.IsGluing.tendsto_partitionFunction_of_isNondegenerate`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Finset
open scoped Real SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- Powers of the norm of a sum, up to an exponential of one summand. -/
theorem rpow_one_add_norm_add_le {E : Type*} [SeminormedAddCommGroup E] (a c : E) (r : ℕ) :
    (1 + ‖a + c‖) ^ (-(r : ℝ)) ≤ Real.exp (r * ‖c‖) * (1 + ‖a‖) ^ (-(r : ℝ)) := by
  have h1 : 1 + ‖a‖ ≤ Real.exp ‖c‖ * (1 + ‖a + c‖) := by
    have h2 : ‖a‖ ≤ ‖a + c‖ + ‖c‖ := by simpa using norm_sub_le (a + c) c
    nlinarith [Real.add_one_le_exp ‖c‖, norm_nonneg (a + c), norm_nonneg c]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 r

namespace Shape.IsGluing

variable {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)

/-- The shift of the variables of `Y` by differences across the seams. -/
def seamShift : (h.Seam → ℝ) →ₗ[ℝ] Y.Face → ℝ :=
  Y.faceSection ∘ₗ h.seamForms

/-- The integrand of `X` times a test function of `Y`, at given differences across the seams. -/
def seamIntegrand (b : ℂ) (φ : (Y.BoundaryFace → ℝ) → ℂ) (w : h.Seam → ℝ) (y : Y.Face → ℝ) : ℂ :=
  α.integrand b (h.seamChart (y, w)) * φ (Y.boundaryValues (y - h.seamShift w))

/-- The chart splits into the variables of `Y` and the differences across the seams. -/
theorem seamChart_eq_add (y : Y.Face → ℝ) (w : h.Seam → ℝ) :
    h.seamChart (y, w) = h.unglue (y, 0) + h.seamChart (0, w) := by
  have h1 : ((y, w) : (Y.Face → ℝ) × (h.Seam → ℝ)) = (y, 0) + (0, w) := by simp
  rw [h1, map_add, h.seamChart_apply y 0, map_zero, map_zero, sub_zero]

/-- The arguments of the dilogarithms on the diagonal are those of the gluing. -/
theorem shearVar_unglue_zero (y : Y.Face → ℝ) (t : X.Tet) :
    X.shearVar (h.unglue (y, 0)) t = Y.shearVar y (e t) := by
  simp only [shearVar, h.unglue_zero_face]

/-- The change of the arguments of the dilogarithms with the differences across the seams. -/
def seamShear : (h.Seam → ℝ) →L[ℝ] X.Tet → ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.fst ℝ _ _ ∘ₗ X.decayForm.toLinearMap ∘ₗ
    h.seamChart ∘ₗ LinearMap.inr ℝ _ _)

theorem shearVar_seamChart (y : Y.Face → ℝ) (w : h.Seam → ℝ) :
    X.shearVar (h.seamChart (y, w)) = (fun t => Y.shearVar y (e t)) + h.seamShear w := by
  funext t
  rw [h.seamChart_eq_add, Pi.add_apply, ← h.shearVar_unglue_zero]
  simp only [shearVar, Pi.add_apply]
  change _ = _ + (h.seamChart (0, w) _ - h.seamChart (0, w) _)
  ring

/-- The decay of the integrand at given differences across the seams. -/
theorem exists_norm_seamIntegrand_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (r : ℕ) : ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ ∀ w y,
      ‖h.seamIntegrand b φ w y‖ ≤
        K * Real.exp (a * ‖w‖) * (1 + ‖Y.decayForm y‖) ^ (-(r : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := α.exists_norm_integrand_le_rpow hQ hb r
  set S := (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℂ (Y.BoundaryFace → ℝ) ℂ) φ
  have hS : 0 ≤ S := apply_nonneg _ _
  let L : (h.Seam → ℝ) →L[ℝ] Y.BoundaryFace → ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.snd ℝ _ _ ∘ₗ Y.decayForm.toLinearMap ∘ₗ h.seamShift)
  have hL : ∀ y w, Y.boundaryValues (y - h.seamShift w) = Y.boundaryValues y + -L w :=
    fun y w => funext fun s => sub_eq_add_neg _ _
  refine ⟨K * (2 ^ r * S), r * ‖h.seamShear‖ + r * ‖L‖, by positivity, by positivity,
    fun w y => ?_⟩
  have h1 : ‖α.integrand b (h.seamChart (y, w))‖ ≤
      K * (Real.exp (r * ‖h.seamShear‖ * ‖w‖) * (1 + ‖Y.shearVar y‖) ^ (-(r : ℝ))) := by
    refine (hK _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [h.shearVar_seamChart]
    refine (rpow_one_add_norm_add_le _ _ r).trans ?_
    have h2 : ‖fun t => Y.shearVar y (e t)‖ = ‖Y.shearVar y‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun t =>
        norm_le_pi_norm (Y.shearVar y) (e t)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
      exact e.surjective.forall.2 fun t => norm_le_pi_norm (fun t => Y.shearVar y (e t)) t
    rw [h2, mul_assoc (r : ℝ)]
    gcongr
    exact h.seamShear.le_opNorm w
  have h3 : ‖φ (Y.boundaryValues (y - h.seamShift w))‖ ≤
      2 ^ r * S * (Real.exp (r * ‖L‖ * ‖w‖) * (1 + ‖Y.boundaryValues y‖) ^ (-(r : ℝ))) := by
    refine (norm_schwartz_le φ r _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hL]
    refine (rpow_one_add_norm_add_le _ _ r).trans ?_
    rw [norm_neg, mul_assoc (r : ℝ)]
    gcongr
    exact L.le_opNorm w
  rw [seamIntegrand, norm_mul]
  calc _ ≤ _ := mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
    _ = K * (2 ^ r * S) * Real.exp ((r * ‖h.seamShear‖ + r * ‖L‖) * ‖w‖) *
        ((1 + ‖Y.shearVar y‖) ^ (-(r : ℝ)) * (1 + ‖Y.boundaryValues y‖) ^ (-(r : ℝ))) := by
        rw [add_mul, Real.exp_add]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le y r) (by positivity)

/-- The forms whose squares damp all variables of `X` and, with a second weight, those at the
seams. -/
def seamDamping (p : ℝ × ℝ) : X.Face ⊕ h.Seam → (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim (fun a => p.1 • LinearMap.proj a) fun d => p.2 • LinearMap.proj (X.face d.1.1 d.1.2)

theorem sum_sq_seamDamping (p : ℝ × ℝ) (x : X.Face → ℝ) : ∑ i, h.seamDamping p i x ^ 2 =
    p.1 ^ 2 * ∑ a, x a ^ 2 + p.2 ^ 2 * ∑ d : h.Seam, x (X.face d.1.1 d.1.2) ^ 2 := by
  rw [Fintype.sum_sum_type, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun a _ => mul_pow _ _ 2

/-- The damping sees all variables. -/
theorem eq_zero_of_seamDamping {p : ℝ × ℝ} (hp : 0 < p.1) {x : X.Face → ℝ}
    (hx : ∀ i, h.seamDamping p i x = 0) : x = 0 :=
  funext fun a => (mul_eq_zero.1 (hx (.inl a))).resolve_left hp.ne'

/-- The damping tends to zero. -/
theorem tendsto_seamDamping (i : X.Face ⊕ h.Seam) (x : X.Face → ℝ) :
    Tendsto (fun q : (ℝ × ℝ) × (X.Face → ℝ) => h.seamDamping q.1 i q.2) (𝓝 (0, x)) (𝓝 0) := by
  rcases i with a | d
  · exact ((continuous_fst.comp continuous_fst).mul
      ((continuous_apply a).comp continuous_snd)).tendsto' (0, x) 0 (zero_mul _)
  · exact ((continuous_snd.comp continuous_fst).mul
      ((continuous_apply _).comp continuous_snd)).tendsto' (0, x) 0 (zero_mul _)

/-- The variables of the gluing as variables of `X`. -/
def diagonal : (Y.Face → ℝ) →L[ℝ] X.Face → ℝ :=
  LinearMap.toContinuousLinearMap (h.unglue ∘ₗ LinearMap.inl ℝ _ _)

theorem diagonal_apply (y : Y.Face → ℝ) : h.diagonal y = h.unglue (y, 0) :=
  rfl

theorem diagonal_injective : Function.Injective h.diagonal := fun y y' hy => funext fun a => by
  induction a using Quot.ind with
  | mk s =>
    have h1 := congrFun hy (X.face (e.symm s.1) s.2)
    rw [h.diagonal_apply, h.diagonal_apply, h.unglue_zero_face, h.unglue_zero_face,
      e.apply_symm_apply] at h1
    exact h1

/-- The phase that the differences across the seams add to a translation. -/
def seamPhase (w : h.Seam → ℝ) : (Y.Face → ℝ) →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (X.phaseForm.flip (h.seamChart (0, w)))).comp h.diagonal

theorem seamPhase_apply (w : h.Seam → ℝ) (y : Y.Face → ℝ) :
    h.seamPhase w y = X.phaseForm (h.unglue (y, 0)) (h.seamChart (0, w)) :=
  rfl

theorem tendsto_seamPhase : Tendsto h.seamPhase (𝓝 0) (𝓝 0) := by
  have h1 : Continuous h.seamPhase := continuous_clm_apply.2 fun y =>
    (X.phaseForm (h.unglue (y, 0)) ∘ₗ h.seamChart ∘ₗ
      LinearMap.inr ℝ (Y.Face → ℝ) (h.Seam → ℝ)).continuous_of_finiteDimensional
  refine h1.tendsto' 0 0 (ContinuousLinearMap.ext fun y => ?_)
  rw [h.seamPhase_apply, show ((0, 0) : (Y.Face → ℝ) × (h.Seam → ℝ)) = 0 from rfl, map_zero,
    map_zero]
  rfl

theorem phaseForm_unglue (y y' : Y.Face → ℝ) :
    X.phaseForm (h.unglue (y, 0)) (h.unglue (y', 0)) = Y.phaseForm y y' := by
  rw [phaseForm_apply, phaseForm_apply, ← e.sum_comp]
  simp only [h.unglue_zero_face, h.shearVar_unglue_zero, (h.1 _).1]

/-- The phase of the integrand at given differences across the seams. -/
theorem seamIntegrand_add (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (φ : (Y.BoundaryFace → ℝ) → ℂ)
    (w : h.Seam → ℝ) (y : Y.Face → ℝ) {n : Y.Face → ℝ} (hn : n ∈ Y.silentSpace) :
    h.seamIntegrand b φ w (y + n) =
      h.seamIntegrand b φ w y * exp ((Y.phaseForm n y + h.seamPhase w n : ℝ) * I) := by
  obtain ⟨-, h1, h2⟩ := mem_silentSpace.1 hn
  have h3 : X.shearVar (h.unglue (n, 0)) = 0 := funext fun t => by
    rw [h.shearVar_unglue_zero, h1]; rfl
  have h4 : h.seamChart (y + n, w) = h.seamChart (y, w) + h.unglue (n, 0) := by
    rw [h.seamChart_eq_add, h.seamChart_eq_add y, add_right_comm, ← map_add]
    simp
  have h5 : Y.boundaryValues (y + n - h.seamShift w) = Y.boundaryValues (y - h.seamShift w) :=
    funext fun s => by
      have := congrFun h2 s
      simp only [boundaryValues, Pi.zero_apply] at this
      simp [boundaryValues, this]
  rw [seamIntegrand, seamIntegrand, h4, α.integrand_add hQ hb h3, h5, h.seamChart_eq_add y,
    map_add (X.phaseForm _), h.phaseForm_unglue, ← h.seamPhase_apply]
  ring

/-- The integrand depends continuously on the differences across the seams. -/
theorem continuous_seamIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) :
    Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => h.seamIntegrand b φ p.1 p.2 := by
  have h1 : Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => h.seamChart (p.2, p.1) :=
    h.seamChart.continuous_of_finiteDimensional.comp (continuous_snd.prodMk continuous_fst)
  have h2 : Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => p.2 - h.seamShift p.1 :=
    continuous_snd.sub (h.seamShift.continuous_of_finiteDimensional.comp continuous_fst)
  exact ((α.continuous_integrand hQ hb).comp h1).mul
    (φ.continuous.comp (continuous_boundaryValues.comp h2))

theorem continuous_seamIntegrand_right (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (w : h.Seam → ℝ) : Continuous (h.seamIntegrand b φ w) := by
  have h1 := h.continuous_seamIntegrand hQ hb φ
  fun_prop

theorem seamIntegrand_zero (φ : (Y.BoundaryFace → ℝ) → ℂ) (y : Y.Face → ℝ) :
    h.seamIntegrand b φ 0 y = β.integrand b y * φ (Y.boundaryValues y) := by
  rw [seamIntegrand, map_zero, sub_zero, h.seamChart_apply, map_zero, map_zero, sub_zero,
    h.integrand_unglue_zero]

theorem tendsto_seamChart : Tendsto (fun w => h.seamChart (0, w)) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun w => h.seamChart (0, w) :=
    h.seamChart.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id)
  refine h1.tendsto' 0 0 ?_
  rw [show ((0, 0) : (Y.Face → ℝ) × (h.Seam → ℝ)) = 0 from rfl, map_zero]

/-- The damped integral over the variables of the gluing at given differences across the seams. -/
def seamIntegral (b : ℂ) (φ : (Y.BoundaryFace → ℝ) → ℂ) (p : ℝ × ℝ) (w : h.Seam → ℝ) : ℂ :=
  ∫ y, h.seamIntegrand b φ w y *
    (Real.exp (-∑ i, h.seamDamping p i (h.seamChart (y, w)) ^ 2) : ℝ) ∂Y.constraintMeasure

theorem seamDamping_seamChart (p : ℝ × ℝ) (w : h.Seam → ℝ) (y : Y.Face → ℝ) (i : X.Face ⊕ h.Seam) :
    h.seamDamping p i (h.seamChart (y, w)) =
      (h.seamDamping p i ∘ₗ h.diagonal.toLinearMap) y + h.seamDamping p i (h.seamChart (0, w)) := by
  rw [h.seamChart_eq_add, map_add]
  rfl

theorem eq_zero_of_seamDamping_diagonal {p : ℝ × ℝ} (hp : 0 < p.1) {y : Y.Face → ℝ}
    (hy : ∀ i, (h.seamDamping p i ∘ₗ h.diagonal.toLinearMap) y = 0) : y = 0 :=
  h.diagonal_injective ((h.eq_zero_of_seamDamping hp hy).trans (map_zero _).symm)

/-- The damped integrals grow at most exponentially in the differences across the seams. -/
theorem exists_norm_seamIntegral_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hY : Y.IsNondegenerate)
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) : ∃ K a : ℝ, 0 ≤ a ∧ ∀ (p : ℝ × ℝ) (w : h.Seam → ℝ), 0 < p.1 →
      ‖h.seamIntegral b φ p w‖ ≤ K * Real.exp (a * ‖w‖) := by
  obtain ⟨K, a, -, ha0, hK⟩ := h.exists_norm_seamIntegrand_le hQ hb φ Y.decayExponent
  obtain ⟨B, hB⟩ := hY.exists_norm_integral_le
  refine ⟨B * K, a, ha0, fun p w hp => ?_⟩
  have h1 := (hB _ _ (fun i => h.seamDamping p i (h.seamChart (0, w))) (h.seamPhase w)
    (h.seamIntegrand b φ w) _ (fun n _ hn => h.eq_zero_of_seamDamping_diagonal hp hn)
    (h.continuous_seamIntegrand_right hQ hb φ w) (fun v n hn => h.seamIntegrand_add hQ hb φ w v hn)
    (hK w)).2
  simp only [← h.seamDamping_seamChart] at h1
  rw [mul_assoc]
  exact h1

/-- At given rescaled differences across the seams the damped integrals over the variables of the
gluing tend to its partition function. -/
theorem tendsto_seamIntegral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hY : Y.IsNondegenerate) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) {p : ℕ → ℝ × ℝ}
    (hp : ∀ n, 0 < (p n).1) (hp0 : Tendsto p atTop (𝓝 0)) {w : ℕ → h.Seam → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => h.seamIntegral b φ (p n) (w n)) atTop (𝓝 (β.partitionFunction b φ)) := by
  obtain ⟨K, a, hK0, ha0, hK⟩ := h.exists_norm_seamIntegrand_le hQ hb φ Y.decayExponent
  have h1 := β.tendsto_integral_damped_sum hQ hb hY φ (J := ℕ) (l := atTop)
    (c := fun n i => h.seamDamping (p n) i ∘ₗ h.diagonal.toLinearMap)
    (w := fun n i => h.seamDamping (p n) i (h.seamChart (0, w n)))
    (η := fun n => h.seamPhase (w n)) (F := fun n => h.seamIntegrand b φ (w n))
    (K := K * Real.exp a)
    (Eventually.of_forall fun n m _ hm => h.eq_zero_of_seamDamping_diagonal (hp n) hm)
    ?_ ?_ (h.tendsto_seamPhase.comp hw)
    (Eventually.of_forall fun n => h.continuous_seamIntegrand_right hQ hb φ (w n))
    (Eventually.of_forall fun n v m hm => h.seamIntegrand_add hQ hb φ (w n) v hm) ?_ ?_
  · simp only [← h.seamDamping_seamChart] at h1
    exact h1
  · intro i v
    have h2 : Tendsto (fun q : ℕ × (Y.Face → ℝ) => (p q.1, h.diagonal q.2)) (atTop ×ˢ 𝓝 v)
        (𝓝 (0, h.diagonal v)) := (hp0.comp tendsto_fst).prodMk_nhds
          ((h.diagonal.continuous.tendsto v).comp tendsto_snd)
    have h3 := (h.tendsto_seamDamping i (h.diagonal v)).comp h2
    exact h3
  · refine tendsto_pi_nhds.2 fun i => ?_
    have h3 := (h.tendsto_seamDamping i 0).comp (hp0.prodMk_nhds (h.tendsto_seamChart.comp hw))
    exact h3
  · have h2 : ∀ᶠ n in atTop, ‖w n‖ < 1 := (by simpa using hw.norm :
      Tendsto (fun n => ‖w n‖) atTop (𝓝 0)).eventually (eventually_lt_nhds one_pos)
    filter_upwards [h2] with n hn v
    refine (hK (w n) v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_of_le_one_right ha0 hn.le)) hK0
  · intro v
    rw [← h.seamIntegrand_zero φ v]
    have h2 := ((h.continuous_seamIntegrand hQ hb φ).tendsto (0, v)).comp
      ((hw.comp tendsto_fst).prodMk_nhds (tendsto_snd (f := atTop) (g := 𝓝 v)))
    exact h2

/-- The integrand of the damped pairing with Gaussians at the seams. -/
theorem integrand_mul_gaussian (φ : (Y.BoundaryFace → ℝ) → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (m : ℝ) (y : Y.Face → ℝ) (w : h.Seam → ℝ) :
    α.integrand b (h.seamChart (y, w)) *
      (φ (fun s => X.boundaryValues (h.seamChart (y, w)) (h.boundaryFace s)) *
        ∏ d : h.Seam, ((m * Real.exp (-π *
          ((m * (X.boundaryValues (h.seamChart (y, w)) (h.seamSource d) -
            X.boundaryValues (h.seamChart (y, w)) (h.seamTarget d))) ^ 2 +
            (X.boundaryValues (h.seamChart (y, w)) (h.seamSource d) / m) ^ 2)) : ℝ) : ℂ)) *
      gaussianDamping ε (h.seamChart (y, w)) =
    ((m ^ Fintype.card h.Seam * ∏ d, Real.exp (-π * (m * w d) ^ 2) : ℝ) : ℂ) *
      (h.seamIntegrand b φ w y *
        (Real.exp (-∑ i, h.seamDamping (√ε, √π / m) i (h.seamChart (y, w)) ^ 2) : ℝ)) := by
  have h1 : ∀ d : h.Seam, X.boundaryValues (h.seamChart (y, w)) (h.seamSource d) =
      h.seamChart (y, w) (X.face d.1.1 d.1.2) := fun d => rfl
  have h2 : ∀ d : h.Seam, X.boundaryValues (h.seamChart (y, w)) (h.seamSource d) -
      X.boundaryValues (h.seamChart (y, w)) (h.seamTarget d) = w d := fun d => by
    rw [h.seamChart_apply, h.boundaryValues_seamSource, h.boundaryValues_seamTarget,
      add_sub_cancel_left]
  have h3 : (fun s => X.boundaryValues (h.seamChart (y, w)) (h.boundaryFace s)) =
      Y.boundaryValues (y - h.seamShift w) := funext fun s => by
    rw [h.seamChart_apply, h.boundaryValues_unglue]
    rfl
  simp only [h2, h3]
  simp only [h1]
  have h4 : ∀ d : h.Seam, (m * Real.exp (-π * ((m * w d) ^ 2 +
      (h.seamChart (y, w) (X.face d.1.1 d.1.2) / m) ^ 2)) : ℝ) =
      m * Real.exp (-π * (m * w d) ^ 2) *
        Real.exp (-π * (h.seamChart (y, w) (X.face d.1.1 d.1.2) / m) ^ 2) := fun d => by
    rw [mul_add, Real.exp_add]
    ring
  have h5 : Real.exp (-∑ i, h.seamDamping (√ε, √π / m) i (h.seamChart (y, w)) ^ 2) =
      gaussianDamping ε (h.seamChart (y, w)) *
        ∏ d : h.Seam, Real.exp (-π * (h.seamChart (y, w) (X.face d.1.1 d.1.2) / m) ^ 2) := by
    rw [h.sum_sq_seamDamping, gaussianDamping, ← Real.exp_sum, ← Real.exp_add, Real.sq_sqrt hε,
      div_pow, Real.sq_sqrt Real.pi_pos.le, neg_add, neg_mul, ← neg_mul (π / m ^ 2), mul_sum _ _
      (-(π / m ^ 2))]
    congr 2
    exact sum_congr rfl fun d _ => by ring
  simp only [h4]
  rw [h5, ← ofReal_prod, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, seamIntegrand]
  push_cast
  ring

theorem measurable_seamIntegral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hY : Function.Surjective Y.faceForms) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (p : ℝ × ℝ) :
    StronglyMeasurable (h.seamIntegral b φ p) := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hY
  have : SFinite Y.constraintMeasure := (hμ.eq_constraintMeasure hY).symm ▸ hμ.sfinite
  have h1 := h.continuous_seamIntegrand hQ hb φ
  have h2 : Continuous fun q : (h.Seam → ℝ) × (Y.Face → ℝ) => h.seamChart (q.2, q.1) :=
    h.seamChart.continuous_of_finiteDimensional.comp (continuous_snd.prodMk continuous_fst)
  have h3 : ∀ i, Continuous (h.seamDamping p i) := fun i =>
    (h.seamDamping p i).continuous_of_finiteDimensional
  have h4 : Continuous fun q : (h.Seam → ℝ) × (Y.Face → ℝ) => h.seamIntegrand b φ q.1 q.2 *
      (Real.exp (-∑ i, h.seamDamping p i (h.seamChart (q.2, q.1)) ^ 2) : ℝ) := by fun_prop
  exact h4.stronglyMeasurable.integral_prod_right'

/-- The damped pairing with Gaussians at the seams as an integral over the rescaled differences
across the seams. -/
theorem integral_gaussianDamping_eq (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate)
    (hY : Function.Surjective Y.faceForms) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
    (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {m : ℝ} (hm : 0 < m)
    (hψ : ∀ x, ψ x = φ (fun s => x (h.boundaryFace s)) *
      ∏ d : h.Seam, ((m * Real.exp (-π * ((m * (x (h.seamSource d) - x (h.seamTarget d))) ^ 2 +
        (x (h.seamSource d) / m) ^ 2)) : ℝ) : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, α.integrand b x * ψ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure =
      ∫ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
        h.seamIntegral b φ (√ε, √π / m) (m⁻¹ • v) := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hY
  have : SFinite Y.constraintMeasure := (hμ.eq_constraintMeasure hY).symm ▸ hμ.sfinite
  have hC : Measurable h.seamChart := h.seamChart.continuous_of_finiteDimensional.measurable
  obtain ⟨_, -, hi⟩ := α.exists_norm_integral_gaussianDamping_le hQ hb hX
  have h1 := (hi ψ ε hε).1
  have h2 := h1.aestronglyMeasurable
  rw [h.constraintMeasure_eq hX.1 hY] at h1 h2
  rw [h.constraintMeasure_eq hX.1 hY, integral_map hC.aemeasurable h2]
  refine (integral_prod_symm _ ((integrable_map_measure h2 hC.aemeasurable).1 h1)).trans ?_
  simp only [Function.comp_apply, hψ, h.integrand_mul_gaussian φ hε.le, integral_const_mul]
  have e1 := Measure.integral_comp_inv_smul (volume : Measure (h.Seam → ℝ))
    (fun w => ((m ^ Fintype.card h.Seam * ∏ d, Real.exp (-π * (m * w d) ^ 2) : ℝ) : ℂ) *
      h.seamIntegral b φ (√ε, √π / m) w) m
  rw [Module.finrank_pi, abs_of_nonneg (pow_nonneg hm.le _)] at e1
  have e2 : ∀ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
      h.seamIntegral b φ (√ε, √π / m) (m⁻¹ • v) = ((m ^ Fintype.card h.Seam)⁻¹ : ℝ) •
        (((m ^ Fintype.card h.Seam * ∏ d, Real.exp (-π * (m * (m⁻¹ • v) d) ^ 2) : ℝ) : ℂ) *
          h.seamIntegral b φ (√ε, √π / m) (m⁻¹ • v)) := fun v => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hm.ne']
    rw [real_smul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel_left₀ (pow_pos hm _).ne']
  simp only [e2, integral_smul, e1, smul_smul]
  rw [inv_mul_cancel₀ (pow_pos hm _).ne', one_smul]
  rfl

/-- **The partition function of a gluing** of non-degenerate triangulations is the limit of the
pairings with shrinking Gaussians of the differences of identified variables, cut off by widening
Gaussians. -/
theorem tendsto_partitionFunction_of_isNondegenerate (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsNondegenerate) (hY : Y.IsNondegenerate) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
    (ψ : ℕ → 𝓢(X.BoundaryFace → ℝ, ℂ))
    (hψ : ∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
      open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
            Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then (((n + 1 : ℝ) * Real.exp
          (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
        else 1) :
    Tendsto (fun n => α.partitionFunction b (ψ n)) atTop (𝓝 (β.partitionFunction b φ)) := by
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the damping of each pairing
  have h1 : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
      ‖(∫ x, α.integrand b x * ψ n (X.boundaryValues x) * gaussianDamping ε x
        ∂X.constraintMeasure) - α.partitionFunction b (ψ n)‖ < 1 / ((n : ℝ) + 1) := fun n => by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1
      (α.tendsto_gaussianDamping hQ hb hX (ψ n))).eventually
        (eventually_lt_nhds (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
    obtain ⟨ε, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).exists
    exact ⟨ε, h4.1, h4.2, h3⟩
  choose ε hε0 hε hJ using h1
  have h2 : Tendsto (fun n => ∫ x, α.integrand b x * ψ n (X.boundaryValues x) *
      gaussianDamping (ε n) x ∂X.constraintMeasure) atTop (𝓝 (β.partitionFunction b φ)) := by
    have h3 : ∀ n : ℕ, _ := fun n => h.integral_gaussianDamping_eq hQ hb hX hY.1 φ (ψ n)
      (m := n + 1) (by positivity) (fun x => by rw [hψ, h.prod_pairs_eq]) (hε0 n)
    simp only [h3]
    obtain ⟨K, a, ha0, hK⟩ := h.exists_norm_seamIntegral_le hQ hb hY φ
    obtain ⟨K', hK'⟩ := exists_exp_prod_gaussian_le (ι := h.Seam) a
    have h4 : ∫ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
        β.partitionFunction b φ = β.partitionFunction b φ := by
      simp only [ofReal_prod]
      rw [integral_mul_const, integral_fintype_prod_volume_eq_prod
        (fun (_ : h.Seam) (t : ℝ) => ((Real.exp (-π * t ^ 2) : ℝ) : ℂ)),
        integral_complex_ofReal, integral_gaussian π, div_self Real.pi_ne_zero, Real.sqrt_one,
        ofReal_one, prod_const_one, one_mul]
    rw [← h4]
    refine tendsto_integral_of_dominated_convergence
      (fun v => K * (K' * Real.exp (-1 * ‖v‖))) (fun n => ?_)
      (((AndersenKashaev.integrable_exp_neg_mul_norm volume one_pos).const_mul K').const_mul K)
      (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · have h5 : Continuous fun v : h.Seam → ℝ => ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) := by
        fun_prop
      exact h5.aestronglyMeasurable.mul ((h.measurable_seamIntegral hQ hb hY.1 φ _).comp_measurable
        (measurable_const_smul _)).aestronglyMeasurable
    · have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK (1, 0) 0 one_pos)
      have h5 : ‖((n : ℝ) + 1)⁻¹ • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have h6 : 0 ≤ ∏ d, Real.exp (-π * v d ^ 2) := prod_nonneg fun d _ => (Real.exp_pos _).le
      rw [norm_mul, norm_real, Real.norm_of_nonneg h6]
      calc _ ≤ (∏ d, Real.exp (-π * v d ^ 2)) * (K * Real.exp (a * ‖v‖)) := by
            refine mul_le_mul_of_nonneg_left ((hK _ _ (Real.sqrt_pos.2 (hε0 n))).trans ?_) h6
            gcongr
        _ = K * (Real.exp (a * ‖v‖) * ∏ d, Real.exp (-π * v d ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK' v) hK0
    · refine Tendsto.const_mul _ (h.tendsto_seamIntegral hQ hb hY φ
        (fun n => Real.sqrt_pos.2 (hε0 n)) (Tendsto.prodMk_nhds ?_ ?_) ?_)
      · have h5 := (squeeze_zero (fun n => (hε0 n).le) (fun n => (hε n).le) hr).sqrt
        rwa [Real.sqrt_zero] at h5
      · simpa [div_eq_mul_inv] using hr.const_mul √π
      · simpa [div_eq_mul_inv] using hr.smul_const v
  have h3 := h2.sub (squeeze_zero_norm (fun n => (hJ n).le) hr)
  simpa using h3

end Shape.IsGluing

end QuantumTeichmuller.OrderedTriangulation

end
