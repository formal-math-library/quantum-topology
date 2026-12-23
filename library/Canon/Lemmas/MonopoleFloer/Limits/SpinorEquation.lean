/-
The equation of the unit spinor of a line on the blow-up near a reducible pair.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.NearReducible
import Canon.Lemmas.MonopoleFloer.Push.Gradient
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# The equation of the unit spinor near a reducible pair

The unit spinor `φ` of a line on the blow-up solves `φ' = ⟪φ, D φ + η⟫ φ - (D φ + η)`, where `D` is
the perturbed Dirac operator at a reducible pair.  The error `η` is small in order zero while the
line below is near to the pair in the second order.  Radial perturbations do not appear, as they
only change the multiple of `φ`, nor does a one-form.  If the perturbation has a weight that depends
on the time, then the error is bounded.

## Main results

* `MonopoleFloer.rate_add_form`: a one-form does not change the rate.
* `MonopoleFloer.exists_spinor_equation_smul`: the equation for perturbations with a weight.
* `MonopoleFloer.exists_spinor_equation`: **the equation**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Form

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Y → Fin 3 → ℝ) (p : Field Y → Field Y) (c : BlownUp Y)

/-- A one-form as a further perturbation does not change the spinor part of the vector field. -/
theorem spinorGradient_add_form :
    spinorGradient he u ((fun _ => (b, 0)) + p) c = spinorGradient he u p c := by
  funext y
  simp [spinorGradient, blownPerturbation]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A one-form as a further perturbation does not change the rate. -/
theorem rate_add_form : rate he u ((fun _ => (b, 0)) + p) c = rate he u p c := by
  rw [rate, spinorGradient_add_form, rate]

end Form

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- **The spinors of a smooth path** are a smooth curve in the completion. -/
theorem hasDerivAt_spinorAt (z : smoothPaths Y) (t : ℝ) :
    HasDerivAt (fun s => (spinorAt e.isFrame s z : Completion (FrameFields e.isFrame ℍ[ℝ])))
      (spinorAt e.isFrame t (pathVelocity z) : Completion (FrameFields e.isFrame ℍ[ℝ])) t := by
  have h := ((contDiff_spinorAt e.isFrame z).differentiable (by simp) t).hasDerivAt
  rw [deriv_spinorAt] at h
  exact (Completion.toComplL (𝕜 := ℝ)
    (E := FrameFields e.isFrame ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h

variable [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)

include hu hu0 in
/-- The rate in terms of the Dirac operator at a reducible pair and the error. -/
theorem inner_add_eq_rate (p : Field Y → Field Y) {c : BlownUp Y} {ξ : Y → ℝ}
    {φ η : FrameFields e.isFrame ℍ[ℝ]} (hφ : ⇑φ = c.spinor)
    (hη : ∀ y, η y = spinorGradient e.isFrame u p c y +
      ξ y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) -
        reducibleDirac e.isFrame u q a c.spinor y) :
    ⟪φ, reducibleOperator hu hu0 hq ha φ + η⟫ = rate e.isFrame u p c := by
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 : (reducibleOperator hu hu0 hq ha φ + η) y =
      reducibleDirac e.isFrame u q a c.spinor y + η y := by
    rw [← hφ]
    rfl
  beta_reduce
  rw [h1, hη, add_sub_cancel, inner_add_right, hφ, real_inner_smul_right, inner_spinorSMul_I,
    mul_zero, add_zero]

include hu hu0 hq ha

/-- The perturbation changes the Dirac operator at a reducible pair by a bounded operator. -/
theorem exists_norm_reducibleOperator_sub_le
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (h0 : IsTame e.isFrame u (0 : Field Y → Field Y)) : ∃ C, ∀ φ : FrameFields e.isFrame ℍ[ℝ],
      ‖reducibleOperator hu hu0 hq ha φ - reducibleOperator hu hu0 h0 ha φ‖ ≤ C * ‖φ‖ := by
  obtain ⟨Q, hQ⟩ := hq.exists_tameFamily
  let x : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (contMDiff_extendedSection (w := (0, a, 0)) ⟨contMDiff_const, ha, contMDiff_const⟩)
  obtain ⟨C, hC, h⟩ := exists_meanNorm_fieldDerivative_sub_le hu hu0 h0 ℝ (hT := hT)
    (isCompact_singleton (x := hT.embed 2 x)) (x := x) rfl
  obtain ⟨ρ, hρ, h⟩ := h Q 1 one_pos
  refine ⟨(ρ / 2)⁻¹, fun φ => ?_⟩
  have h1 := h (ρ / 2) x (by rw [Real.norm_of_nonneg (by positivity)]; linarith) ⟨_, rfl, by simpa⟩
    0 ⟨le_rfl, zero_le_one⟩ φ φ.contMDiff
  have h2 (p : Field Y → Field Y) (y : Y) : (fieldDerivative p ![((0, ⇑φ) : Field Y)] (a, 0)).2 y =
      deriv (fun s : ℝ => (p (a, s • ⇑φ)).2 y) 0 := by simp [fieldDerivative]
  have h3 : (fieldDerivative (0 + Q.map (ρ / 2)) ![((0, ⇑φ) : Field Y)]
      ((extendedSection.symm ⇑x).2.1, (0 : ℝ) • (extendedSection.symm ⇑x).2.2)).2 -
        (fieldDerivative 0 ![((0, ⇑φ) : Field Y)] (a, 0)).2 =
      ⇑((ρ / 2) • (reducibleOperator hu hu0 hq ha φ - reducibleOperator hu hu0 h0 ha φ)) := by
    funext y
    have h4 : (extendedSection.symm ⇑x).2.1 = a := by
      rw [FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
    have h5 : (fieldDerivative (0 : Field Y → Field Y) ![((0, ⇑φ) : Field Y)] (a, 0)).2 y = 0 := by
      rw [h2]
      exact deriv_const _ _
    rw [h4, zero_smul, zero_add, hQ, fieldDerivative_smul]
    change (ρ / 2) • (fieldDerivative q ![((0, ⇑φ) : Field Y)] (a, 0)).2 y -
      (fieldDerivative (0 : Field Y → Field Y) ![((0, ⇑φ) : Field Y)] (a, 0)).2 y =
        (ρ / 2) • (reducibleDirac e.isFrame u q a φ y - reducibleDirac e.isFrame u 0 a φ y)
    rw [h5, h2, reducibleDirac, reducibleDirac]
    simp
  rw [h3, ← FrameFields.norm_eq, norm_smul, Real.norm_of_nonneg (by positivity), sub_self,
    norm_zero, mul_zero, zero_add, one_mul, ← FrameFields.norm_eq] at h1
  rwa [le_inv_mul_iff₀ (by positivity)]

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 hq ha in
/-- The spinor part of the vector field for a multiple of the perturbation. -/
theorem spinorGradient_smul (r : ℝ) (p : Field Y → Field Y) (c : BlownUp Y) (y : Y) :
    spinorGradient e.isFrame u (r • p) c y =
      r • spinorGradient e.isFrame u p c y + (1 - r) • spinorGradient e.isFrame u 0 c y := by
  have h1 : blownPerturbation (0 : Field Y → Field Y) c = 0 := by
    simpa using blownPerturbation_smul 0 p c
  rw [spinorGradient, spinorGradient, spinorGradient, blownPerturbation_smul, h1, Pi.smul_apply,
    Pi.zero_apply]
  module

variable [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set (Completion (FrameFields e.isFrame SpinorPair))} (hK : IsCompact K)
  {x : FrameFields e.isFrame SpinorPair}

include hK in
/-- **The spinor part of the vector field** for a multiple of the perturbation near a reducible pair
is near to the Dirac operator there, in order zero. -/
theorem exists_norm_spinorGradient_smul_sub_le (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C ≥ 0, ∀ Q : TameFamily e.isFrame u E, ∀ σ > 0, ∃ ρ > 0,
      ∀ (ε : E) (w : FrameFields e.isFrame SpinorPair), ‖ε‖ < ρ →
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ (c : BlownUp Y)
        (η : FrameFields e.isFrame ℍ[ℝ]),
      IsConfiguration e.toFun c → (extendedSection.symm ⇑w).2 = c.blowDown →
      (∀ y, η y = spinorGradient e.isFrame u (r • (q + Q.map ε)) c y +
        (extendedSection.symm ⇑w).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) -
            reducibleDirac e.isFrame u q a c.spinor y) →
      ‖η‖ ≤ C * (‖hT.embed 2 w - hT.embed 2 x‖ + (1 - r)) + σ := by
  have h0 : IsTame e.isFrame u (0 : Field Y → Field Y) := by simpa using hq.smul 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_spinorGradient_sub_le hu hu0 hq E (hT := hT) hK ha hx
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_spinorGradient_sub_le hu hu0 h0 E (hT := hT) hK ha hx
  obtain ⟨C₂, h₂⟩ := exists_norm_reducibleOperator_sub_le hu hu0 hq ha hT h0
  refine ⟨C₁ + C₀ + |C₂|, by positivity, fun Q σ hσ => ?_⟩
  obtain ⟨ρ₁, hρ₁, h₁⟩ := h₁ Q σ hσ
  obtain ⟨ρ₀, hρ₀, h₀⟩ := h₀ Q σ hσ
  refine ⟨min ρ₁ ρ₀, lt_min hρ₁ hρ₀, fun ε w hε hw r hr c η hc hwc hη => ?_⟩
  let φ : FrameFields e.isFrame ℍ[ℝ] := .mk e.isFrame _ hc.1.2
  have hφ : ‖φ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, ← hc.2.2]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_self_eq_norm_sq (c.spinor y))
  let S {p : Field Y → Field Y} (hp : IsTame e.isFrame u p) : FrameFields e.isFrame ℍ[ℝ] :=
    .mk e.isFrame (fun y => spinorGradient e.isFrame u p c y + (extendedSection.symm ⇑w).1 y •
      spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y))
      ((contMDiff_spinorGradient_of_isTame hu hu0 hp hc.1).add
        ((isSmoothExtended_symm w.contMDiff).1.smul
          (contMDiff_spinorSMul hn contMDiff_const hc.1.2)))
  have h3 := h₁ ε w (hε.trans_le (min_le_left _ _)) (hw.imp fun y hy =>
    ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩) c (S (isTame_add hu hu0 hq (Q.isTame ε)) -
      reducibleOperator hu hu0 hq ha φ) hc hwc fun y => rfl
  have h4 := h₀ 0 w (by rwa [norm_zero]) (hw.imp fun y hy =>
    ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩) c (S h0 - reducibleOperator hu hu0 h0 ha φ) hc hwc
      fun y => by rw [map_zero, add_zero]; rfl
  have h5 := h₂ φ
  have h6 : η = r • (S (isTame_add hu hu0 hq (Q.isTame ε)) - reducibleOperator hu hu0 hq ha φ) +
      (1 - r) • (S h0 - reducibleOperator hu hu0 h0 ha φ -
        (reducibleOperator hu hu0 hq ha φ - reducibleOperator hu hu0 h0 ha φ)) := by
    refine FrameFields.ext' (funext fun y => ?_)
    rw [hη, spinorGradient_smul]
    change _ = r • (spinorGradient e.isFrame u (q + Q.map ε) c y + _ -
      reducibleDirac e.isFrame u q a c.spinor y) + (1 - r) • (spinorGradient e.isFrame u 0 c y + _ -
        reducibleDirac e.isFrame u 0 a c.spinor y - (reducibleDirac e.isFrame u q a c.spinor y -
          reducibleDirac e.isFrame u 0 a c.spinor y))
    module
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  have h7 := mul_le_mul_of_nonneg_left h3 hr.1
  have h8 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h4 h5))
    (sub_nonneg.2 hr.2)
  rw [hφ, mul_one] at h8
  have h9 := norm_nonneg (hT.embed 2 w - hT.embed 2 x)
  have h10 := hr.1
  have h11 := hr.2
  have h12 := mul_le_mul_of_nonneg_left (le_abs_self C₂) (sub_nonneg.2 hr.2)
  have h13 : r * (C₁ * ‖hT.embed 2 w - hT.embed 2 x‖) ≤ C₁ * ‖hT.embed 2 w - hT.embed 2 x‖ :=
    mul_le_of_le_one_left (by positivity) hr.2
  have h14 : (1 - r) * (C₀ * ‖hT.embed 2 w - hT.embed 2 x‖) ≤ C₀ * ‖hT.embed 2 w - hT.embed 2 x‖ :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h15 : 0 ≤ |C₂| * ‖hT.embed 2 w - hT.embed 2 x‖ := by positivity
  have h16 : 0 ≤ (C₁ + C₀) * (1 - r) := mul_nonneg (by positivity) (by linarith)
  linarith

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 hq ha in
/-- Multiples of radial perturbations are radial. -/
theorem smul_add_radialTerm (r : ℝ) (p : Field Y → Field Y) (κ : ℝ → ℝ) :
    r • (p + radialTerm e.toFun κ) = r • p + radialTerm e.toFun fun s => r * κ s := by
  rw [smul_add]
  congr 1
  funext x
  simp [radialTerm, mul_smul]

include hK in
/-- **The equation of the unit spinor** of a line on the blow-up near a reducible pair, where the
perturbation has a weight, up to a one-form. -/
theorem exists_spinor_equation_smul (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C, ∀ (Q : TameFamily e.isFrame u E) (σ : ℝ), 0 < σ → ∃ r > 0, ∀ (b : Y → Fin 3 → ℝ) (ε : E)
      (κ β : ℝ → ℝ) (I : Set ℝ) (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ ≤ r →
      ContDiff ℝ ∞ κ → ContDiff ℝ ∞ β → (∀ t, β t ∈ Icc 0 1) → IsLineOver u I
        (fun t => (fun _ => (b, 0)) + β t • (q + Q.map ε + radialTerm e.toFun κ)) v w →
      ∃ φ η : ℝ → FrameFields e.isFrame ℍ[ℝ],
        let D := reducibleOperator (he := e.isFrame) hu hu0 hq ha
        (∀ t, ⇑(φ t) = (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).spinor ∧ ‖φ t‖ = 1) ∧
        (Continuous fun t => (η t : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
        (Differentiable ℝ fun t => (D (φ t) : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
        (∀ t, HasDerivAt (fun s => (φ s : Completion (FrameFields e.isFrame ℍ[ℝ])))
          (↑(⟪φ t, D (φ t) + η t⟫ • φ t - (D (φ t) + η t)) : Completion _) t) ∧
        ∀ t ∈ I, (∃ y ∈ K, ‖hT.embed 2 (w t) - y‖ ≤ r) →
          ‖η t‖ ≤ C * (‖hT.embed 2 (w t) - hT.embed 2 x‖ + (1 - β t)) + σ ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε' : E, ‖ε'‖ ≤ r → |rate e.isFrame u (s • (q + Q.map ε'))
            (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) - ⟪φ t, D (φ t)⟫| ≤
              C * (‖hT.embed 2 (w t) - hT.embed 2 x‖ + (1 - s)) + σ := by
  have h0 : IsTame e.isFrame u (0 : Field Y → Field Y) := by simpa using hq.smul 0
  obtain ⟨C, hC, h⟩ := exists_norm_spinorGradient_smul_sub_le hu hu0 hq ha (E := E) (hT := hT) hK hx
  refine ⟨C, fun Q σ hσ => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := h Q σ hσ
  refine ⟨ρ / 2, half_pos hρ, fun b ε κ β I v w hε hκ hβ hβ1 hv => ?_⟩
  have hp := isTame_add hu hu0 hq (Q.isTame ε)
  have h1 := hv.toIsSmoothLine.isSmoothTangentPath hv.spinor_ne_zero
  have h2 {t : ℝ} (ht : t ∈ I) := hv.toIsSmoothLine.hasDerivAt_pairPoint hv.spinor_ne_zero ht
  have hξ := (isSmoothLine_iff.1 hv.toIsSmoothLine).1
  have hc (t : ℝ) : IsConfiguration e.toFun (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) :=
    isConfiguration_pairPoint e.isFrame (isSmoothExtended_symm (v t).contMDiff).2
      (hv.radius_nonneg t)
  have hw (t : ℝ) : extendedSection.symm ⇑(w t) = ((extendedSection.symm ⇑(v t)).1,
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).blowDown) := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    rfl
  set c : ℝ → BlownUp Y := fun t => pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
  set ξ : ℝ → Y → ℝ := fun t => (extendedSection.symm ⇑(v t)).1
  have hD : IsSmoothFamily fun t => ((0, reducibleDirac e.isFrame u q a (c t).spinor) : Field Y) :=
    ⟨contMDiff_const, (contMDiff_spinorGradient_family hu hu0 hq (P := ℝ)
      (z := fun t => (a, (c t).spinor)) ⟨ha.comp contMDiff_snd, h1.1.2⟩ (r := fun _ => 0)
        contDiff_const).congr fun y => by rw [spinorGradient_reducible]⟩
  -- the error for a perturbation
  let η (p : Field Y → Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] := spinorGradient e.isFrame u p (c t) y +
    ξ t y • spinorSMul (direction e.isFrame u y) Complex.I ((c t).spinor y) -
      reducibleDirac e.isFrame u q a (c t).spinor y
  have hη {p : Field Y → Field Y} (hp : IsTame e.isFrame u p) :
      IsSmoothFamily fun t => ((0, η p t) : Field Y) :=
    ⟨contMDiff_const, ((contMDiff_spinorGradient_family hu hu0 hp h1.1 h1.2).add
      (isSmoothFamily_orbitDirection hn h1.1 hξ).2).sub hD.2⟩
  have hηβ (r : ℝ) (p : Field Y → Field Y) (t : ℝ) :
      η (r • p) t = r • η p t + (1 - r) • η 0 t := by
    funext y
    simp only [η, spinorGradient_smul r p, Pi.add_apply, Pi.smul_apply]
    module
  have hηs : IsSmoothFamily fun t => ((0, η (β t • (q + Q.map ε)) t) : Field Y) := by
    have h3 : (fun t => β t • ((0, η (q + Q.map ε) t) : Field Y)) ∈ smoothPaths Y :=
      isSmoothFamily_smul (hη hp) hβ
    have h4 : (fun t => (1 - β t) • ((0, η 0 t) : Field Y)) ∈ smoothPaths Y :=
      isSmoothFamily_smul (hη h0) (contDiff_const.sub hβ)
    refine (congrArg IsSmoothFamily (funext fun t => ?_)).mp ((smoothPaths Y).add_mem h3 h4)
    rw [hηβ]
    exact Prod.ext (by simp) rfl
  let zφ : smoothPaths Y := ⟨fun t => ((c t).form, (c t).spinor), h1.1⟩
  let zη : smoothPaths Y := ⟨fun t => (0, η (β t • (q + Q.map ε)) t), hηs⟩
  let zD : smoothPaths Y := ⟨fun t => (0, reducibleDirac e.isFrame u q a (c t).spinor), hD⟩
  let φ (t : ℝ) : FrameFields e.isFrame ℍ[ℝ] := spinorAt e.isFrame t zφ
  let φ' (t : ℝ) : FrameFields e.isFrame ℍ[ℝ] := spinorAt e.isFrame t (pathVelocity zφ)
  let D := reducibleOperator (he := e.isFrame) hu hu0 hq ha
  let R (t : ℝ) : ℝ := rate e.isFrame u (β t • (q + Q.map ε)) (c t)
  have hφ (t : ℝ) : ‖φ t‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((norm_spinorAt_sq e.isFrame t zφ).trans (hc t).2.2)
  have hR (t : ℝ) : ⟪φ t, D (φ t) + spinorAt e.isFrame t zη⟫ = R t :=
    inner_add_eq_rate hu hu0 hq ha _ (c := c t) (ξ := ξ t) rfl fun y => rfl
  have hφ' (t : ℝ) : ⟪φ t, φ' t⟫ = 0 := by
    have h3 := (hasDerivAt_spinorAt (e := e) zφ t).norm_sq
    have h4 : (fun s => ‖(spinorAt e.isFrame s zφ : Completion (FrameFields e.isFrame ℍ[ℝ]))‖ ^ 2) =
        fun _ => 1 := funext fun s => by rw [Completion.norm_coe, hφ s, one_pow]
    rw [h4, Completion.inner_coe] at h3
    linarith [h3.unique (hasDerivAt_const t 1)]
  have hηI {t : ℝ} (ht : t ∈ I) : R t • φ t - D (φ t) - φ' t = spinorAt e.isFrame t zη := by
    refine FrameFields.ext' (funext fun y => ?_)
    have h3 := ((h2 ht).2 y).2.deriv
    have h5 (p : Field Y → Field Y) : (blownGradient e.isFrame u ((fun _ => (b, 0)) + p) (c t)).2 =
        (blownGradient e.isFrame u p (c t)).2 := by
      simp only [blownGradient, rate_add_form, spinorGradient_add_form]
    rw [smul_add_radialTerm, Prod.snd_add, h5, (blownGradient_add_radialTerm hu hu0
      (hp.smul (β t)) (contDiff_const.mul hκ) (hc t)).2] at h3
    have h4 : φ' t y = deriv (fun s => (c s).spinor y) t :=
      congrArg (fun x : Field Y => x.2 y) (timeDeriv_one zφ.1 t)
    change R t • (c t).spinor y - reducibleDirac e.isFrame u q a (c t).spinor y - φ' t y =
      η (β t • (q + Q.map ε)) t y
    rw [h4, h3]
    simp [η, R, blownGradient, gaugeDirection]
    abel
  have hd (t : ℝ) : D (φ t) + (R t • φ t - D (φ t) - φ' t) = R t • φ t - φ' t := by abel
  refine ⟨φ, fun t => R t • φ t - D (φ t) - φ' t, fun t => ⟨rfl, hφ t⟩, ?_, fun t =>
    (hasDerivAt_spinorAt zD t).differentiableAt, fun t => ?_, fun t ht ⟨y, hy, hwy⟩ => ?_⟩
  · have h3 (z : smoothPaths Y) : Continuous fun t =>
        (spinorAt e.isFrame t z : Completion (FrameFields e.isFrame ℍ[ℝ])) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_spinorAt z t).continuousAt
    have h4 : Continuous R := by
      refine ((h3 zφ).inner ((h3 zD).add (h3 zη))).congr fun t => ?_
      rw [← hR, Pi.add_apply, ← Completion.coe_add, Completion.inner_coe]
      rfl
    simp only [Completion.coe_sub, Completion.coe_smul]
    exact ((h4.smul (h3 zφ)).sub (h3 zD)).sub (h3 (pathVelocity zφ))
  · refine (hasDerivAt_spinorAt zφ t).congr_deriv (congrArg _ ?_)
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ, hφ']
    simp [φ']
  · have h4 (ε : E) (hε : ‖ε‖ ≤ ρ / 2) := h ε (w t) (hε.trans_lt (half_lt_self hρ))
      ⟨y, hy, hwy.trans_lt (half_lt_self hρ)⟩
    beta_reduce
    rw [hηI ht]
    refine ⟨h4 ε hε (β t) (hβ1 t) (c t) _ (hc t) (by rw [hw]) fun y => by rw [hw]; rfl,
      fun s hs ε' hε' => ?_⟩
    let zs : smoothPaths Y := ⟨fun t => (0, η (s • (q + Q.map ε')) t),
      hη ((isTame_add hu hu0 hq (Q.isTame ε')).smul s)⟩
    have h3 := inner_add_eq_rate hu hu0 hq ha (s • (q + Q.map ε')) (c := c t) (ξ := ξ t) (φ := φ t)
      (η := spinorAt e.isFrame t zs) rfl fun y => rfl
    have h5 := h4 ε' hε' s hs (c t) (spinorAt e.isFrame t zs) (hc t) (by rw [hw]) fun y => by
      rw [hw]
      rfl
    rw [← h3, inner_add_right, add_sub_cancel_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hφ, one_mul]

include hK in
/-- **The equation of the unit spinor** of a line on the blow-up near a reducible pair. -/
theorem exists_spinor_equation (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C, ∀ (Q : TameFamily e.isFrame u E) (σ : ℝ), 0 < σ → ∃ r > 0, ∀ (ε : E) (κ : ℝ → ℝ)
      (I : Set ℝ) (v w : ℝ → FrameFields e.isFrame SpinorPair), ‖ε‖ ≤ r → ContDiff ℝ ∞ κ →
      IsLineOver u I (fun _ => q + Q.map ε + radialTerm e.toFun κ) v w →
      ∃ φ η : ℝ → FrameFields e.isFrame ℍ[ℝ],
        let D := reducibleOperator (he := e.isFrame) hu hu0 hq ha
        (∀ t, ⇑(φ t) = (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).spinor ∧ ‖φ t‖ = 1) ∧
        (Continuous fun t => (η t : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
        (Differentiable ℝ fun t => (D (φ t) : Completion (FrameFields e.isFrame ℍ[ℝ]))) ∧
        (∀ t, HasDerivAt (fun s => (φ s : Completion (FrameFields e.isFrame ℍ[ℝ])))
          (↑(⟪φ t, D (φ t) + η t⟫ • φ t - (D (φ t) + η t)) : Completion _) t) ∧
        ∀ t ∈ I, (∃ y ∈ K, ‖hT.embed 2 (w t) - y‖ ≤ r) →
          ‖η t‖ ≤ C * ‖hT.embed 2 (w t) - hT.embed 2 x‖ + σ ∧
          |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) -
            ⟪φ t, D (φ t)⟫| ≤ C * ‖hT.embed 2 (w t) - hT.embed 2 x‖ + σ := by
  obtain ⟨C, h⟩ := exists_spinor_equation_smul hu hu0 hq ha (E := E) (hT := hT) hK hx
  refine ⟨C, fun Q σ hσ => ?_⟩
  obtain ⟨r, hr, h⟩ := h Q σ hσ
  refine ⟨r, hr, fun ε κ I v w hε hκ hv => ?_⟩
  obtain ⟨φ, η, h1, h2, h3, h4, h5⟩ := h 0 ε κ (fun _ => 1) I v w hε hκ contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by
      convert hv using 2 with t
      rw [one_smul]
      exact zero_add _)
  refine ⟨φ, η, h1, h2, h3, h4, fun t ht hy => ?_⟩
  obtain ⟨h6, h7⟩ := h5 t ht hy
  exact ⟨by simpa using h6, by simpa using h7 1 ⟨zero_le_one, le_rfl⟩ 0 (by simpa using hr.le)⟩

end MonopoleFloer
