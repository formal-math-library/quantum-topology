/-
The official sign of a trajectory from systems of equations which are complex linear at some times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VelocityCondition
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange
import Canon.Lemmas.SeibergWitten.VortexSurface.LateCut

/-!
# The official sign of a trajectory

A trajectory of index one between monopoles has the sign of the linearised equations with one more
equation, which is positive on translations.  Two systems with further unknowns and equations, which
are complex linear at some times, are cut into pieces.  One of them contains the equations along the
trajectory, and the other one has a complex linear piece instead.  So the relative sign of these two
systems gives the official sign, up to factors which belong to the two monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_sign_velocityOperator_eq`: **the official sign**.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Signs of systems which are cut into pieces. -/
private theorem eq_mul_of_mul_self {p q r s : ℤ} (h1 : p * q * r * (p * q * r) = 1)
    (h2 : s * r * (s * r) = 1) : p = p * q * r * (s * r) * q * s := by
  have h3 : q * q = 1 := Int.isUnit_mul_self (.of_mul_eq_one (p * r * (p * q * r)) (by
    linear_combination h1))
  linear_combination -p * q * q * h2 - p * h3

variable {D : SliceDatum}

/-- Products of quaternionic fields with paths of class `L²_1`. -/
theorem inner_quaternionLp_jetValue {V : ℝ → D.Slice → SpinorPair} (hV : IsCompactPath V)
    {κ : ℝ → MonopoleFloer.Field D.Slice} {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, κ))) :
    ⟪D.quaternionLp V, D.spinc.pairs.jetValue J⟫ =
      ∫ p : ℝ × D.Slice, ⟪extendedSection (0, κ p.1) p.2, V p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame)) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have h : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_quaternionLp hU hV, hJ.fst_ae_eq] with q h1 h2
  have h3 : D.spinc.pairs.jetValue J q = U q (extendedSection (0, κ q.1) q.2) := h2.trans (hU 0 κ q)
  rw [h1, h3, LinearIsometryEquiv.inner_map_map, real_inner_comm]

private theorem corner_vortexLine_eq (r a : ℝ) (B : ℝ →ᵇ D.ZeroTerm) (φ : ℝ → D.Slice → ℍ[ℝ])
    (b : FunctionBorder D.Slice) (X : Matrix (Fin b.n) (Fin b.m) ℝ) :
    corner (D.vortexLine r a B φ b X) = D.line B :=
  corner_borderedBy _ _ _ _

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

variable {v : D.Slice → Fin 3 → ℝ}
  (hv : D.IsTurnStructure G v) (hD : D.HasRegularLines) {x y : D.Monopole}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (h1 : D.flow x.1 y.1 = 1)
  {B : ℝ →ᵇ D.ZeroTerm} (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t))
  {r a δ K : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
  (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ₀ p.1 p.2)

section Line

include hD hB

/-- The equations along a trajectory. -/
private theorem operator_eq_line : D.operator (D.pathEquiv (0, z)) = D.line B := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨B', h1, h2, -⟩ := exists_operator_eq_line (hN x) (hN y) hz
  obtain rfl : B' = B := BoundedContinuousFunction.ext fun t => (h2 t).trans (hB t).symm
  exact h1

/-- Equations which are changed for a bounded time have the limits of the trajectory. -/
private theorem line_deformedPath_mem_lines (s s' : ℝ) :
    D.line (deformedPath hG δ (timeSwitch s s') B) ∈ D.lines (-1) (by norm_num)
      (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth) := by
  obtain ⟨h0, h1⟩ := hD.tendsto_term hz hB
  have h2 := continuous_timeSwitch s s'
  refine ⟨_, ((tendsto_deformedPath hG h1 h2).1 ?_).comp
    (tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm),
      ((tendsto_deformedPath hG h0 h2).1 ?_).comp
        (tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm), rfl⟩
  · filter_upwards [eventually_ge_atTop (s' + 1)] with t ht
    rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (x := s' + 1 - t) (by linarith), mul_zero]
  · filter_upwards [eventually_le_atBot (s - 1)] with t ht
    rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

include h1 hφ₀

/-- The equation which is positive on translations gives the sign of the velocity. -/
private theorem sign_translationBorder_eq
    {ρ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : Orients (D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth)) ρ)
    {χ : ℝ → D.Slice → ℝ} (hχ : IsTestField univ fun t y => χ t y • imQ (v y)) (ha : 0 < a) {t : ℝ}
    (ht : timeDeriv 1 z t ≠ 0)
    (hχ0 : 0 < ∫ p : ℝ × D.Slice, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2,
      borderField r φ₀ (fun t y => χ t y • imQ (v y)) p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame)))
    (hi : (D.vortexLine r a B φ₀ (translationBorder v χ) 0).IsInvertible) :
    ρ (D.vortexLine r a B φ₀ (translationBorder v χ) 0) = ρ (D.velocityOperator hz.smooth t) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨J, hJ⟩ := exists_isJet_timeDeriv hz (hN x) (hN y)
  have h2 : HasKernelSign ρ (D.operator (D.pathEquiv (0, z))) ![] (fun _ : Fin 1 => J)
      (ρ (D.velocityOperator hz.smooth t)) :=
    .of_withForms (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht) (by
      rw [Matrix.det_fin_one]
      exact velocityForm_atTime_pos hz.smooth ht hJ 0)
  refine h2.apply_eq hρ (operator_mem_lines (hN x) (hN y) hz)
    (fun _ => operator_timeDeriv hz (hN x) (hN y) hJ) hi (fun J p => ?_) ?_
  · rw [operator_eq_line hD hz hB, Fin.sum_univ_zero, add_zero, Subsingleton.elim p 0]
    exact DFunLike.congr_fun (corner_vortexLine_eq r a B φ₀ (translationBorder v χ) 0) J
  · rw [Matrix.det_fin_one]
    have h3 := inner_quaternionLp_jetValue (isTestField_borderField r hφ₀ hχ).isCompactPath hJ
    have h4 : 0 < ⟪a • D.quaternionLp (borderField r φ₀ fun t y => χ t y • imQ (v y)),
        D.spinc.pairs.jetValue J⟫ + (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec 0 0 := by
      rw [real_inner_smul_left, h3, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      exact mul_pos ha hχ0
    exact h4

end Line

variable {τ : FieldLabel hG → FieldLabel hG →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ)
  {φ φ' : D.Slice → ℍ[ℝ]} (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
  (hφ' : ∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ' p‖| ≤ ε) {χ : ℝ → D.Slice → ℝ}
  {F F' F₁ c : FunctionBorder D.Slice}
  (hF : ∀ b ∈ ({translationBorder v χ, F, F', F₁, c} : Set (FunctionBorder D.Slice)),
    b.IsBounded D.frame univ K)
  (hF2 : Even F.m) (hF₁ : Even F₁.m) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {σ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hστ : ∀ x y : D.Monopole, IsMultiple 1 (D.lines (-1) (by norm_num) (D.limitTerm x.2.smooth)
    (D.limitTerm y.2.smooth)) (σ (.inl x) (.inl y)) (τ (.inl x) (.inl y)))

include hv hD hz h1 hB hφ₀ hτ hφ hφ' hF hF2 hF₁ hs₀ hστ

/-- **The official sign** of a trajectory, from two systems of equations with further unknowns and
equations. -/
theorem exists_sign_velocityOperator_eq (ha : 0 < a) {t : ℝ} (ht : timeDeriv 1 z t ≠ 0)
    (hχ0 : 0 < ∫ p : ℝ × D.Slice, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2,
      borderField r φ₀ (fun t y => χ t y • imQ (v y)) p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame))) :
    let before := (translationBorder v χ).before F F'
    let after := F₁.after (c.double (-v)) F'
    let line θ b := D.vortexLine r a (deformedPath hG δ θ B) φ₀ b 0
    (∀ s s', s₀ ≤ s → s₀ ≤ s' → ((line (timeSwitch (-s') s) (after s s')).IsInvertible ∧
        ∀ J, ‖J‖ ≤ K * ‖line (timeSwitch (-s') s) (after s s') J‖) ∧
      (s + s₀ ≤ s' → (line (timeSwitch (-s') (-s)) (before s s')).IsInvertible ∧
        ∀ J, ‖J‖ ≤ K * ‖line (timeSwitch (-s') (-s)) (before s s') J‖)) →
    let β (x : D.Monopole) := deformedTerm hG δ (D.limitTerm x.2.smooth)
    let half (x : D.Monopole) φ F := D.vortexLine r a (deformedPath hG δ
      (fun t => Real.smoothTransition (1 - t)) (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F 0
    (half x φ F).IsInvertible ∧ (half y φ' F₁).IsInvertible ∧
    ∃ (hx : (D.line (.const ℝ (β x))).IsInvertible) (hy : (D.line (.const ℝ (β y))).IsInvertible),
      σ (.inl y) (.inl x) (D.velocityOperator hz.smooth t) =
        sign (line (timeSwitch (-(2 * s₀)) (-s₀)) (before s₀ (2 * s₀)))
            (line (timeSwitch (-(2 * s₀)) s₀) (after s₀ (2 * s₀))) *
          τ (.inl x) (.inr ⟨β x, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x φ F) *
          τ (.inl y) (.inr ⟨β y, isLinearTerm_deformedTerm hG δ _, hy⟩) (half y φ' F₁) := by
  intro before after line h β half
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  have hc {b : FunctionBorder D.Slice}
      (hb : b ∈ ({translationBorder v χ, F, F', F₁, c} : Set (FunctionBorder D.Slice))) :
      b.IsCompact := (hF b hb).isCompact
  have h2 := exists_sign_before_eq (a := a) (δ := δ) (r := r) (hG := hG) hD hz hB
    hφ₀.continuous.norm hτ hφ (hc (.inl rfl)) (hc (.inr (.inl rfl))) (hc (.inr (.inr (.inl rfl))))
    ⟨0, rfl⟩ hF2 hs₀ fun s s' hs hs' => (h s s' hs (by linarith)).2 hs'
  obtain ⟨hT, hxF, hx, h2⟩ := h2
  have h3 := exists_sign_after_eq (a := a) (δ := δ) (r := r) (hG := hG) hv hD hz hB
    hφ₀.continuous.norm hτ hφ hφ' (hc (.inr (.inr (.inr (.inl rfl)))))
    (hc (.inr (.inr (.inr (.inr rfl))))) (hc (.inr (.inr (.inl rfl)))) hF₁
    fun s s' hs hs' => (h s s' hs hs').1
  obtain ⟨hyF, h3⟩ := h3
  obtain ⟨hy, h3⟩ := h3 hx
  refine ⟨hxF, hyF, hx, hy, ?_⟩
  have h4 := h2 s₀ (2 * s₀) le_rfl (by linarith)
  have h5 := h3 s₀ (2 * s₀) le_rfl (by linarith)
  have h6 := h s₀ (2 * s₀) le_rfl (by linarith)
  have h7 (s s' : ℝ) (b : FunctionBorder D.Slice) : corner (line (timeSwitch s s') b) ∈
      D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth) :=
    (corner_vortexLine_eq r a _ φ₀ b 0).symm ▸ line_deformedPath_mem_lines hG hD hz hB s s'
  have hO := hτ.orients (.inl y) (.inl x)
  have h8 := hO.mul_self (h7 _ _ _) (h6.2 (by linarith)).1
  have h9 := hO.mul_self (h7 _ _ _) h6.1.1
  have h10 := sign_translationBorder_eq hD hz h1 hB hφ₀ hO
    (hF _ (.inl rfl) _ (.inr ⟨(0 : Fin 1), rfl⟩)).1 ha ht hχ0 hT
  have h11 := hστ y x (D.velocityOperator hz.smooth t) (operator_mem_lines (hN x) (hN y) hz)
    (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht)
  rw [← hO.mul_eq_sign (h7 _ _ _) (h7 _ _ _) (h6.2 (by linarith)).1 h6.1.1, ← one_mul (σ _ _ _),
    ← h11, ← h10]
  rw [h4] at h8 ⊢
  rw [h5] at h9 ⊢
  exact eq_mul_of_mul_self h8 h9

end FurtherProofs.MonopoleKnot.SliceDatum
