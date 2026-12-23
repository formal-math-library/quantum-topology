/-
Obstructions on the blow-up are orthogonal to velocities and gauge orbits.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound

/-!
# Orthogonality of obstructions

The scalar product of an obstruction with a solution of the linearised equation is constant in time.
If the solution is bounded at one end the product is zero.  So an obstruction along a trajectory is
orthogonal to its velocity and to the gauge orbits.

## Main results

* `MonopoleFloer.tangentInner_sq_le`: the Cauchy–Schwarz inequality for variations.
* `MonopoleFloer.IsObstructionWithin.tangentInner_velocity`,
  `MonopoleFloer.IsObstructionWithin.tangentInner_gaugeDirection`: orthogonality.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The scalar product of variations is symmetric. -/
theorem tangentInner_comm (v w : Tangent Y) : tangentInner e v w = tangentInner e w v := by
  rw [tangentInner, fieldInner_comm, mul_comm, tangentInner]

/-- The square of a variation is not negative. -/
theorem tangentInner_self_nonneg (v : Tangent Y) : 0 ≤ tangentInner e v v :=
  add_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _)

variable [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The Cauchy–Schwarz inequality** for variations. -/
theorem tangentInner_sq_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v w : Tangent Y} (hv : IsSmoothField (v.1, v.2.2)) (hw : IsSmoothField (w.1, w.2.2)) :
    tangentInner e v w ^ 2 ≤ tangentInner e v v * tangentInner e w w := by
  have h (s : ℝ) : 0 ≤ tangentInner e w w * (s * s) + 2 * tangentInner e v w * s +
      tangentInner e v v := by
    have h1 := isSmoothField_add_smul hv hw s
    have h2 : (1 : ℝ) • v + s • w = v + s • w := by rw [one_smul]
    have h3 := tangentInner_smul_add_smul he (k := v + s • w) h1 hv hw 1 s
    rw [h2, tangentInner_comm (v + s • w) v, tangentInner_comm (v + s • w) w, ← h2,
      tangentInner_smul_add_smul he hv hv hw, tangentInner_smul_add_smul he hw hv hw,
      tangentInner_comm w v] at h3
    linarith [tangentInner_self_nonneg (e := e) ((1 : ℝ) • v + s • w)]
  have h1 := discrim_le_zero h
  rw [discrim] at h1
  linarith

/-- The scalar product of an obstruction with a path of variations that is bounded tends to zero. -/
theorem IsObstructionWithin.tendsto_tangentInner_of_le {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y}
    {κ v : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) {l : Filter ℝ}
    (hl : l ≤ cocompact ℝ) (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) {B : ℝ}
    (hB : ∀ᶠ t in l, tangentInner e (v t) (v t) ≤ B) :
    Tendsto (fun t => tangentInner e (κ t) (v t)) l (𝓝 0) := by
  obtain ⟨C, δ, hδ, hC⟩ := hκ.exists_tangentInner_le
  have h1 : Tendsto (fun t : ℝ => √(C * Real.exp (-δ * |t|) * B)) l (𝓝 0) := by
    have h2 := Real.tendsto_exp_atBot.comp
      ((tendsto_norm_cocompact_atTop.mono_left hl).const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
    simpa using ((h2.const_mul C).mul_const B).sqrt
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hB] with t ht
  exact Real.abs_le_sqrt ((tangentInner_sq_le he (hκ.isTangentAlong.2 t).1 (hv t)).trans
    (mul_le_mul (hC t) ht (tangentInner_self_nonneg _) ((tangentInner_self_nonneg _).trans (hC t))))

/-- **Obstructions are orthogonal to the solutions of the linearised equation** which are bounded at
one end. -/
theorem IsObstructionWithin.tangentInner_eq_zero {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y}
    {κ v : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) (hv : IsTangentAlong e γ v)
    (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (fun t => χ t • v t) ∈ T)
    (hL : linearisedFlow he u q γ v = 0) {B : ℝ}
    (hB : ∀ᶠ t in atTop, tangentInner e (v t) (v t) ≤ B) (t : ℝ) :
    tangentInner e (κ t) (v t) = 0 := by
  have h1 (s : ℝ) : HasDerivAt (fun s => tangentInner e (κ s) (v s)) 0 s := by
    have h := hκ.hasDerivAt_tangentInner hv hT
      (hL ▸ ⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩) s
    simpa [hL, tangentInner, fieldInner] using h
  have h2 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) s t
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (h2 s).symm)
    (hκ.tendsto_tangentInner_of_le atTop_le_cocompact (fun t => (hv.2 t).1) hB)

omit [CompactSpace Y] in
/-- Infinitesimal gauge transformations along a path of points. -/
theorem isTangentAlong_gaugeDirection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsTangentAlong e γ fun t => gaugeDirection (e := e) he u (γ t) f := by
  have hs (t : ℝ) := isSmoothField_gaugeDirection he hn (isSmoothField_slice hγ.1 t) hf
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul (direction he u y) Complex.I 1 :=
    contMDiff_spinorSMul hn contMDiff_const contMDiff_const
  have h2 : IsSmoothFamily fun _ : ℝ =>
      ((0, fun y => f y • spinorSMul (direction he u y) Complex.I 1) : Field Y) :=
    isSmoothFamily_const ⟨contMDiff_const, hf.smul h1⟩
  refine ⟨⟨⟨(isSmoothFamily_const (hs 0)).1, ?_⟩, contDiff_const⟩, fun t =>
    ⟨hs t, integral_inner_gaugeDirection _ f⟩⟩
  refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff
    (hγ.1.2.prodMk_space h2.2)).congr fun p => ?_
  simp [gaugeDirection, spinorSMul, coordinates]

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {T : Set (ℝ → Tangent Y)} {κ : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ)

include hu hu0 hq hγ hκ

/-- **Obstructions are orthogonal to the velocity** of a trajectory. -/
theorem IsObstructionWithin.tangentInner_velocity (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (fun t => χ t • tangentTimeDeriv (coordinates γ) t) ∈ T) (t : ℝ) :
    tangentInner e (κ t) (tangentTimeDeriv (coordinates γ) t) = 0 := by
  have h1 := isSmoothFamily_blownGradient hu hu0 hq hγ.1.1 hγ.1.2
  obtain ⟨c, hc, h2⟩ := hγ.2.2.2.2
  obtain ⟨B, hB⟩ := exists_tangentInner_blownGradient_le hu hu0 hq hγ.2.1 hc.1.1 h2
  refine hκ.tangentInner_eq_zero ⟨?_, isTangent_tangentTimeDeriv he hγ.1 hγ.2.1⟩ hT
    (linearisedFlow_velocity hu hu0 hq hγ.1 hγ.2.2.1) (B := B) ?_ t
  · rw [funext hγ.2.2.1]
    exact ⟨⟨h1.1.1.neg, h1.1.2.neg⟩, h1.2.neg⟩
  · refine hB.mono fun t ht => ?_
    rw [hγ.2.2.1]
    simpa [tangentInner, fieldInner] using ht

/-- **Obstructions are orthogonal to the gauge orbits.** -/
theorem IsObstructionWithin.tangentInner_gaugeDirection {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (fun t => χ t • gaugeDirection (e := e) he u (γ t) f) ∈ T) (t : ℝ) :
    tangentInner e (κ t) (gaugeDirection (e := e) he u (γ t) f) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨F, hF⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  set d := (gaugeDirection (e := e) he u (γ 0) f).1
  refine hκ.tangentInner_eq_zero (isTangentAlong_gaugeDirection hn hγ.1 hf) hT
    (linearisedFlow_gaugeDirection hu hu0 hq hγ.1 hγ.2.2.1 hf)
      (B := fieldInner e (d, 0) (d, 0) + F ^ 2) (.of_forall fun t => ?_) t
  have hs (t : ℝ) := isSmoothField_gaugeDirection he hn (hγ.2.1 t).1 hf
  have hd : IsSmoothField ((d, 0) : Field Y) := ⟨(hs 0).1, contMDiff_const⟩
  have i1 := integrable_frameVolume he (continuous_fieldInner hd hd)
  have i2 : Integrable (fun y => F ^ 2 * ‖(γ t).spinor y‖ ^ 2) (frameVolume e) :=
    (integrable_frameVolume he ((hγ.2.1 t).1.2.continuous.norm.pow 2)).const_mul _
  rw [← mul_one (F ^ 2), ← (hγ.2.1 t).2.2, ← integral_const_mul, fieldInner, ← integral_add i1 i2,
    tangentInner]
  refine (add_eq_left.2 (mul_self_eq_zero.2 rfl)).trans_le
    (integral_mono (integrable_frameVolume he (continuous_fieldInner (hs t) (hs t))) (i1.add i2)
      fun y => ?_)
  have h1 : ‖f y • spinorSMul (direction he u y) Complex.I ((γ t).spinor y)‖ ^ 2 ≤
      F ^ 2 * ‖(γ t).spinor y‖ ^ 2 := by
    rw [norm_smul, SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u
      (hu0 y)) (by simp), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF y trivial) 2)
      (sq_nonneg _)
  rw [← real_inner_self_eq_norm_sq] at h1
  simpa [gaugeDirection, d, add_comm] using h1

end MonopoleFloer
