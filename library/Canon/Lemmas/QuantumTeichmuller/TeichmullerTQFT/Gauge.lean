/-
Gauge transformations as imaginary translations of the face variables.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FaceShift
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Transport
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight

/-!
# Gauge transformations

A gauge transformation is an imaginary translation of the face variables along a vector in the
kernel of the face forms that vanishes on the boundary.  The integrand extends holomorphically to
a strip of width one, and is on its other side the integrand of the transformed shape, up to the
phase of the level.

## Main results

* `OrderedTriangulation.Shape.extIntegrand_I`
* `OrderedTriangulation.Shape.partitionFunction_of_isIsomorphism`
-/

noncomputable section

open MeasureTheory Complex Finset
open scoped Real SchwartzMap

namespace QuantumTeichmuller

/-- A slice measure is invariant under translations in the kernel. -/
theorem measurePreserving_add_right_constraintMeasure {X : OrderedTriangulation}
    (hX : Function.Surjective X.faceForms) {v : X.Face → ℝ} (hv : X.faceForms v = 0) :
    MeasurePreserving (· + v) X.constraintMeasure X.constraintMeasure := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX
  have := hμ.sfinite
  have hm : Measurable fun x : X.Face → ℝ => x + v := measurable_add_const v
  obtain ⟨s, hs⟩ := X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  have hT : IsSliceMeasure X.faceForms (μ.map (· + v)) := by
    refine IsSliceMeasure.of_section ((ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_) hs ?_
    · filter_upwards [hμ.ae_eq_zero] with x hx
      rw [map_add, hx, hv, add_zero]
    · have h := (measurePreserving_add_right (volume : Measure (X.Face → ℝ)) v).comp
        (hμ.measurePreserving s hs)
      have hp : MeasurePreserving (Prod.map (· + v) id) (μ.prod volume)
          ((μ.map (· + v)).prod (volume : Measure (X.Tet → ℝ))) :=
        MeasurePreserving.prod ⟨hm, rfl⟩ (MeasurePreserving.id _)
      have hms : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
        measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
      refine ⟨hms, ?_⟩
      rw [← hp.map_eq, Measure.map_map hms hp.measurable, ← h.map_eq]
      congr 1
      funext p
      simp [add_right_comm]
  refine ⟨hm, ?_⟩
  conv_rhs => rw [hT.eq_constraintMeasure hX]
  rw [hμ.eq_constraintMeasure hX]

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- The product of the extended weights along the line `z ↦ x + z δ`. -/
def Shape.extIntegrand (α : X.Shape) (b : ℂ) (Q : ℝ) (δ : X.Face → ℝ) (z : ℂ) (x : X.Face → ℝ) :
    ℂ :=
  ∏ t, extWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
    (((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ) +
      z * ((δ (X.face t 3) - δ (X.face t 2) : ℝ) : ℂ))
    ((x (X.face t 0) : ℂ) + z * (δ (X.face t 0) : ℂ))

theorem Shape.angle_div_pi_mem (α : X.Shape) (t : X.Tet) :
    0 < α.angle t 0 / π ∧ α.angle t 0 / π < 1 := by
  have h := α.sum_angle t
  rw [Fin.sum_univ_three] at h
  exact ⟨div_pos (α.angle_pos t 0) Real.pi_pos,
    (div_lt_one Real.pi_pos).2 (by linarith [α.angle_pos t 1, α.angle_pos t 2])⟩

variable {b : ℂ} {Q : ℝ}

theorem Shape.integrand_eq_prod (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (x : X.Face → ℝ) :
    α.integrand b x = ∏ t, extWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
      ((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ) (x (X.face t 0)) :=
  prod_congr rfl fun t _ =>
    tetrahedralFactor_eq_extWeight hQ hb (X.sign t) _ _ fun i => x (X.face t i)

/-- The integrand is continuous for `b + b⁻¹ > 0`. -/
theorem Shape.continuous_integrand (α : X.Shape) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    Continuous (α.integrand b) := by
  rw [show α.integrand b = _ from funext (α.integrand_eq_prod hQ hb)]
  refine continuous_finsetProd _ fun t _ => ?_
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hq : Continuous fun x : X.Face → ℝ =>
      ((((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ), (x (X.face t 0) : ℂ)) : ℂ × ℂ) := by fun_prop
  have hs := continuousAt_extWeight hQ hb (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
    (q := (((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ), (x (X.face t 0) : ℂ)))
    (by
      simpa using abs_shift_lt hQ (α.angle_div_pi_mem t).1 (α.angle_div_pi_mem t).2.le)
  have h2 := ContinuousAt.comp_of_eq hs hq.continuousAt rfl
  exact h2

/-- A real translation is absorbed by the variables. -/
theorem Shape.extIntegrand_add (α : X.Shape) (δ : X.Face → ℝ) (z : ℂ) (r : ℝ) (x : X.Face → ℝ) :
    α.extIntegrand b Q δ (z + r) x = α.extIntegrand b Q δ z (x + r • δ) := by
  refine prod_congr rfl fun t _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  congr 1 <;> ring

/-- At a real parameter it is the integrand at the translated point. -/
theorem Shape.extIntegrand_ofReal (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (δ : X.Face → ℝ) (r : ℝ) (x : X.Face → ℝ) :
    α.extIntegrand b Q δ r x = α.integrand b (x + r • δ) := by
  rw [← zero_add (r : ℂ), α.extIntegrand_add, α.integrand_eq_prod hQ hb]
  simp [Shape.extIntegrand]

/-- The gauge shift of the face variables. -/
def gaugeShift (Q : ℝ) (g : X.Edge → ℝ) : X.Face → ℝ :=
  (-(Q / 2)) • faceShift g

theorem faceForms_gaugeShift (Q : ℝ) (g : X.Edge → ℝ) :
    X.faceForms (gaugeShift Q g) = 0 := by
  rw [gaugeShift, map_smul, faceForms_faceShift, smul_zero]

theorem boundaryValues_add_gaugeShift {g : X.Edge → ℝ}
    (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) (Q r : ℝ) (x : X.Face → ℝ) :
    X.boundaryValues (x + r • gaugeShift Q g) = X.boundaryValues x := by
  funext s
  simp [boundaryValues, gaugeShift, faceShift_boundary hg s]

/-- The phase of the translation of one tetrahedron by `iτ` times the gauge shift. -/
def gaugePhase (Q : ℝ) (α β : X.Shape) (g : X.Edge → ℝ) (τ : ℝ) (t : X.Tet) : ℝ :=
  shiftPhase Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
    ((1 - τ) * (α.angle t 2 / π) + τ * (β.angle t 2 / π))
    (τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2)))
    (τ * gaugeShift Q g (X.face t 0))

/-- The weight of the intermediate shape. -/
def interWeight (b : ℂ) (Q : ℝ) (α β : X.Shape) (τ : ℝ) (x : X.Face → ℝ) (t : X.Tet) : ℂ :=
  extWeight b Q (X.sign t) ((1 - τ) * (α.angle t 0 / π) + τ * (β.angle t 0 / π))
    ((1 - τ) * (α.angle t 2 / π) + τ * (β.angle t 2 / π))
    ((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ) (x (X.face t 0))

section Gauge

variable {α β : X.Shape} {g : X.Edge → ℝ}
  (hang : ∀ t j, β.angle t j = α.angle t j + π * X.cyclicDiff t (X.pairSum g t) j)

include hang in
/-- The changes of the first and third angle. -/
theorem angle_diff (t : X.Tet) :
    β.angle t 0 / π - α.angle t 0 / π =
        ((X.sign t : ℤ) : ℝ) * (X.pairSum g t 1 - X.pairSum g t 2) ∧
      β.angle t 2 / π - α.angle t 2 / π =
        ((X.sign t : ℤ) : ℝ) * (X.pairSum g t 0 - X.pairSum g t 1) := by
  constructor <;>
    · rw [hang, cyclicDiff, add_div, mul_div_cancel_left₀ _ Real.pi_ne_zero, add_sub_cancel_left]
      rfl

include hang in
/-- On the zero set of the forms an imaginary translation by the gauge shift gives the
intermediate weights, up to a phase. -/
theorem Shape.extIntegrand_mul_I (hQ : 0 < Q) (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) (τ : ℝ)
    {x : X.Face → ℝ} (hx : X.faceForms x = 0) :
    α.extIntegrand b Q (gaugeShift Q g) (τ * I) x =
      exp (((∑ t, gaugePhase Q α β g τ t : ℝ) : ℂ) * I) *
        ∏ t, interWeight b Q α β τ x t := by
  set L : X.Tet → ℝ := fun t =>
    ((X.sign t : ℤ) : ℝ) * -(2 * π * (τ * gaugeShift Q g (X.face t 0) *
        (x (X.face t 3) - x (X.face t 2)) +
      τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2)) * x (X.face t 0))) +
      π * Q * (α.angle t 2 / π - ((1 - τ) * (α.angle t 2 / π) + τ * (β.angle t 2 / π))) *
        (x (X.face t 3) - x (X.face t 2)) with hL
  have hterm : ∀ t, extWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
      (((x (X.face t 3) - x (X.face t 2) : ℝ) : ℂ) + τ * I *
        ((gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2) : ℝ) : ℂ))
      ((x (X.face t 0) : ℂ) + τ * I * (gaugeShift Q g (X.face t 0) : ℂ)) =
      exp ((gaugePhase Q α β g τ t : ℂ) * I) * exp (L t : ℂ) * interWeight b Q α β τ x t := by
    intro t
    have h := extWeight_add_mul_I (b := b) hQ (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
      ((1 - τ) * (α.angle t 2 / π) + τ * (β.angle t 2 / π))
      (τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2)))
      (τ * gaugeShift Q g (X.face t 0)) (x (X.face t 3) - x (X.face t 2)) (x (X.face t 0))
    have e : α.angle t 0 / π + ((X.sign t : ℤ) : ℝ) *
        (τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2))) / (Q / 2) =
        (1 - τ) * (α.angle t 0 / π) + τ * (β.angle t 0 / π) := by
      have h0 := (angle_diff hang t).1
      simp only [gaugeShift, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, (faceShift_sub g t).1]
      field_simp
      field_simp at h0
      linear_combination (-τ) * h0
    rw [e] at h
    simp only [gaugePhase, interWeight, hL]
    push_cast at h ⊢
    rw [← h]
    congr 1 <;> ring
  have hsum : ∑ t, L t = 0 := by
    have h : ∀ t, L t = τ * π * Q * (((X.sign t : ℤ) : ℝ) *
        ∑ i : Fin 4, (-1) ^ (i : ℕ) * x (X.face t i) * sideCharge g (t, i)) := by
      intro t
      rw [sum_charge_tet g t (fun i => x (X.face t i)) (congrFun hx t)]
      simp only [hL, gaugeShift, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, (faceShift_sub g t).1, (faceShift_sub g t).2]
      obtain ⟨p0, p1, p2⟩ := pairSum_eq g t
      have h2 := (angle_diff hang t).2
      rw [p0, p1] at h2
      rw [p1, p2]
      linear_combination (-(π * Q * τ * (x (X.face t 3) - x (X.face t 2)))) * h2
    simp only [h, ← mul_sum]
    rw [sum_sideCharge_eq_zero hg x, mul_zero]
  rw [Shape.extIntegrand, prod_congr rfl fun t _ => hterm t, prod_mul_distrib, prod_mul_distrib,
    ← exp_sum, ← exp_sum, ← ofReal_sum, hsum, ofReal_zero, exp_zero, mul_one, ← sum_mul,
    ← ofReal_sum]

include hang in
/-- The total phase at `τ = 1` is that of the change of the level. -/
theorem sum_gaugePhase_one (hQ : 0 < Q) (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) :
    ∑ t, gaugePhase Q α β g 1 t = π * Q ^ 2 / 4 *
      ∑ x : X.Tet × TuraevViro.TetEdge,
        g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) := by
  have hlev : ∀ t : X.Tet, ∑ s : TuraevViro.TetEdge,
      g (X.edge t s) * (1 / 3 - α.angle t s.parameterIndex / π) =
        ∑ j : Fin 3, X.pairSum g t j * (1 / 3 - α.angle t j / π) := fun t => by
    simp only [pairSum, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  have hquad : ∀ t, gaugePhase Q α β g 1 t = π * Q ^ 2 / 4 *
      ((∑ s : TuraevViro.TetEdge,
        g (X.edge t s) * (1 / 3 - α.angle t s.parameterIndex / π)) +
        -1 * (((X.sign t : ℤ) : ℝ) * ∑ i : Fin 4,
          (-1) ^ (i : ℕ) * faceShift g (X.face t i) * sideCharge g (t, i))) := by
    intro t
    rw [hlev, Fin.sum_univ_three,
      sum_charge_tet g t (fun i => faceShift g (X.face t i)) (congrFun (faceForms_faceShift g) t)]
    obtain ⟨p0, p1, p2⟩ := pairSum_eq g t
    obtain ⟨h0, h2⟩ := angle_diff hang t
    obtain ⟨f1, f0⟩ := faceShift_sub g t
    have hs := α.sum_angle t
    rw [Fin.sum_univ_three] at hs
    have hmid : α.angle t 1 / π = 1 - α.angle t 0 / π - α.angle t 2 / π := by
      field_simp
      linarith
    simp only [gaugePhase, shiftPhase, weightPhase, gaugeShift, Pi.smul_apply, smul_eq_mul,
      sub_self, zero_mul, zero_add, one_mul, ← mul_sub, f1, f0, hmid]
    rw [p0, p1] at h2
    rw [p1, p2] at h0
    rw [p0, p1, p2]
    generalize α.angle t 0 / π = a₁ at *
    generalize α.angle t 2 / π = a₃ at *
    generalize β.angle t 0 / π = b₁ at *
    generalize β.angle t 2 / π = b₃ at *
    obtain rfl := sub_eq_iff_eq_add'.1 h2
    generalize tetValue g t 0 1 = g01
    generalize tetValue g t 2 3 = g23
    generalize tetValue g t 0 2 = g02
    generalize tetValue g t 1 3 = g13
    generalize tetValue g t 0 3 = g03
    generalize tetValue g t 1 2 = g12
    rcases Int.units_eq_one_or (X.sign t) with hε | hε <;>
      simp only [hε, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;>
      · field_simp
        ring
  simp only [hquad, ← mul_sum, sum_add_distrib, sum_sideCharge_eq_zero hg (faceShift g), mul_zero,
    add_zero, Fintype.sum_prod_type]

/-- The modulus of the intermediate weights is dominated by those at the two ends. -/
theorem exists_norm_interWeight_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α β : X.Shape) :
    ∃ C : ℝ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ x : X.Face → ℝ,
      ‖∏ t, interWeight b Q α β τ x t‖ ≤ C * (‖α.integrand b x‖ + ‖β.integrand b x‖) := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ t, δ ≤ α.angle t 0 / π ∧ δ ≤ β.angle t 0 / π := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, -, ht₀⟩ := (univ : Finset X.Tet).exists_min_image
        (fun t => min (α.angle t 0 / π) (β.angle t 0 / π)) univ_nonempty
      exact ⟨_, lt_min (α.angle_div_pi_mem t₀).1 (β.angle_div_pi_mem t₀).1, fun t =>
        ⟨(ht₀ t (mem_univ t)).trans (min_le_left _ _),
          (ht₀ t (mem_univ t)).trans (min_le_right _ _)⟩⟩
  obtain ⟨C, hC⟩ := exists_norm_extWeight_bounds hQ hb hδ0
  refine ⟨Real.exp (2 * Fintype.card X.Tet * C), fun τ h0 h1 x => ?_⟩
  set u : X.Tet → ℝ := fun t => x (X.face t 3) - x (X.face t 2)
  set RA : ℝ := ∑ t, weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) (u t)
  set RB : ℝ := ∑ t, weightRate Q (β.angle t 0 / π) (β.angle t 2 / π) (u t)
  have lower : ∀ γ : X.Shape, (∀ t, δ ≤ γ.angle t 0 / π) →
      Real.exp ((∑ t, weightRate Q (γ.angle t 0 / π) (γ.angle t 2 / π) (u t)) -
        Fintype.card X.Tet * C) ≤ ‖γ.integrand b x‖ := fun γ hγ => by
    rw [γ.integrand_eq_prod hQ hb, norm_prod, ← card_univ, ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib, Real.exp_sum]
    exact prod_le_prod (fun t _ => (Real.exp_pos _).le) fun t _ =>
      (hC (X.sign t) _ _ (hγ t) (γ.angle_div_pi_mem t).2.le (u t) (x (X.face t 0))).1
  have upper : ‖∏ t, interWeight b Q α β τ x t‖ ≤
      Real.exp ((1 - τ) * RA + τ * RB + Fintype.card X.Tet * C) := by
    rw [norm_prod, mul_sum, mul_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib,
      ← sum_add_distrib, Real.exp_sum]
    refine prod_le_prod (fun t _ => norm_nonneg _) fun t _ => ?_
    refine (hC (X.sign t) _ _ ?_ ?_ (u t) (x (X.face t 0))).2.trans (le_of_eq ?_)
    · nlinarith [(hδ t).1, (hδ t).2]
    · nlinarith [(α.angle_div_pi_mem t).2, (β.angle_div_pi_mem t).2]
    · congr 1
      simp only [weightRate]
      ring
  have hmax : (1 - τ) * RA + τ * RB ≤ max RA RB := by
    nlinarith [le_max_left RA RB, le_max_right RA RB]
  calc ‖∏ t, interWeight b Q α β τ x t‖
      ≤ Real.exp ((1 - τ) * RA + τ * RB + Fintype.card X.Tet * C) := upper
    _ ≤ Real.exp (2 * Fintype.card X.Tet * C) *
        (Real.exp (RA - Fintype.card X.Tet * C) + Real.exp (RB - Fintype.card X.Tet * C)) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]
        refine (Real.exp_le_exp.2 (add_le_add hmax le_rfl)).trans ?_
        rcases le_total RA RB with h | h
        · rw [max_eq_right h]
          refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
        · rw [max_eq_left h]
          refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact add_le_add (lower α fun t => (hδ t).1) (lower β fun t => (hδ t).2)

include hang in
/-- The strip condition along the gauge shift. -/
theorem abs_gauge_strip_lt (hQ : 0 < Q) (t : X.Tet) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    |((X.sign t : ℤ) : ℝ) *
        (τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2))) -
      (1 - α.angle t 0 / π) * (Q / 2)| < Q / 2 := by
  have e : ((X.sign t : ℤ) : ℝ) *
      (τ * (gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2))) -
        (1 - α.angle t 0 / π) * (Q / 2) =
      -((1 - ((1 - τ) * (α.angle t 0 / π) + τ * (β.angle t 0 / π))) * (Q / 2)) := by
    have h := (angle_diff hang t).1
    simp only [gaugeShift, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, (faceShift_sub g t).1]
    linear_combination -(τ * (Q / 2)) * h
  rw [e, abs_neg]
  obtain ⟨a0, a1⟩ := α.angle_div_pi_mem t
  obtain ⟨b0, b1⟩ := β.angle_div_pi_mem t
  refine abs_shift_lt hQ ?_ (by nlinarith)
  rcases eq_or_lt_of_le h1 with rfl | h
  · simpa using b0
  · nlinarith

include hang in
/-- The extended integrand is continuous on the closed strip. -/
theorem continuousAt_extIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {p : ℂ × (X.Face → ℝ)} (h0 : 0 ≤ p.1.im) (h1 : p.1.im ≤ 1) :
    ContinuousAt (fun p : ℂ × (X.Face → ℝ) => α.extIntegrand b Q (gaugeShift Q g) p.1 p.2) p := by
  simp only [Shape.extIntegrand]
  change Filter.Tendsto _ _ (nhds (∏ t, _))
  refine tendsto_finsetProd _ fun t _ => ?_
  have hq : Continuous fun p : ℂ × (X.Face → ℝ) =>
      ((((p.2 (X.face t 3) - p.2 (X.face t 2) : ℝ) : ℂ) +
        p.1 * ((gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2) : ℝ) : ℂ),
        (p.2 (X.face t 0) : ℂ) + p.1 * (gaugeShift Q g (X.face t 0) : ℂ)) : ℂ × ℂ) := by
    fun_prop
  have hs := continuousAt_extWeight hQ hb (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
    (q := (((p.2 (X.face t 3) - p.2 (X.face t 2) : ℝ) : ℂ) +
      p.1 * ((gaugeShift Q g (X.face t 3) - gaugeShift Q g (X.face t 2) : ℝ) : ℂ),
      (p.2 (X.face t 0) : ℂ) + p.1 * (gaugeShift Q g (X.face t 0) : ℂ)))
    (by simpa using abs_gauge_strip_lt hang hQ t h0 h1)
  have h2 := ContinuousAt.comp_of_eq hs hq.continuousAt rfl
  exact h2.tendsto

include hang in
/-- The extended integrand is holomorphic on the closed strip. -/
theorem differentiableAt_extIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (x : X.Face → ℝ)
    {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ 1) :
    DifferentiableAt ℂ (fun z => α.extIntegrand b Q (gaugeShift Q g) z x) z := by
  simp only [Shape.extIntegrand]
  refine DifferentiableAt.fun_finsetProd fun t _ => ?_
  exact differentiableAt_extWeight_line hQ hb _ _ _ _ _ _ _
    (by simpa using abs_gauge_strip_lt hang hQ t h0 h1)

include hang in
/-- At `z = i` the extended integrand is the other integrand, times the phase of the level. -/
theorem Shape.extIntegrand_I (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) {x : X.Face → ℝ} (hx : X.faceForms x = 0) :
    α.extIntegrand b Q (gaugeShift Q g) I x =
      exp (((π * Q ^ 2 / 4 * ∑ x : X.Tet × TuraevViro.TetEdge,
        g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) : ℝ) : ℂ) * I) *
        β.integrand b x := by
  have h := Shape.extIntegrand_mul_I (b := b) hang hQ hg 1 hx
  rw [sum_gaugePhase_one hang hQ hg] at h
  rw [ofReal_one, one_mul] at h
  rw [h, β.integrand_eq_prod hQ hb]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  simp [interWeight]

end Gauge

/-- **Invariance under isomorphisms** of shaped triangulations. -/
theorem Shape.partitionFunction_of_isIsomorphism {α : X.Shape} {β : Y.Shape}
    {e : X.Tet ≃ Y.Tet} {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsIsomorphism β e B)
    (hY : Function.Surjective Y.faceForms) (ψ : (Y.BoundaryFace → ℝ) → ℂ) :
    β.partitionFunction b ψ = α.partitionFunction b fun x => ψ fun s => x (B.symm s) := by
  have hαe : β.pullback e = α := by
    rcases α with ⟨angle, h₁, h₂⟩
    simp only [Shape.pullback, Shape.mk.injEq]
    exact funext fun t => (h.1 t).2
  rw [Shape.partitionFunction_pullback e h.2.1 (fun t => (h.1 t).1) B h.2.2 β b hY ψ, hαe]

end OrderedTriangulation

end QuantumTeichmuller

end
