/-
Families of perturbations which separate paths detect the obstructions along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConstantTrajectory
import Canon.Lemmas.MonopoleFloer.BlownUp.Orthogonality
import Canon.Lemmas.MonopoleFloer.BlownUp.Separation

/-!
# Detection of obstructions on the blow-up

An obstruction along a trajectory gives a path of variations of the pairs below.  If it is
orthogonal to all perturbations of a family which separates paths, it is a multiple of the velocity
up to gauge.  But it is orthogonal to the velocity and to the gauge orbits, and so it is zero.

## Main results

* `MonopoleFloer.detectsWithin_univ`: trajectories off the boundary.
* `MonopoleFloer.IsObstructionWithin.of_separatesReducible`,
  `MonopoleFloer.IsObstructionWithin.spinor_eq_zero`: obstructions along trajectories on the
  boundary.
* `MonopoleFloer.detectsWithin_boundaryVariations`: trajectories on the boundary.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed.Cylinder (integrable_exp_neg_abs_time)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [T2Space Y] in
/-- A variation of length zero is zero. -/
theorem eq_zero_of_tangentInner_self
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) (h : tangentInner e v v = 0) : v = 0 := by
  have h1 := (add_eq_zero_iff_of_nonneg (fieldInner_self_nonneg _ _)
    (mul_self_nonneg v.2.1)).1 h
  have h2 := eq_zero_of_fieldInner_self he hv h1.1
  exact Prod.ext (congrArg Prod.fst h2 :) (Prod.ext (mul_self_eq_zero.1 h1.2)
    (congrArg Prod.snd h2 :))

omit [CompactSpace Y] [T2Space Y] in
/-- Functions which are bounded by an obstruction are integrable. -/
theorem IsObstructionWithin.integrable {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y}
    {κ : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (h : ∀ t, f t ^ 2 ≤ K * tangentInner e (κ t) (κ t)) : Integrable f := by
  obtain ⟨C, δ, hδ, hC⟩ := hκ.exists_tangentInner_le
  refine ((integrable_exp_neg_abs_time (half_pos hδ)).const_mul √(|K| * |C|)).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun t => abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, mul_assoc,
    show ((2 : ℕ) : ℝ) * (-(δ / 2) * |t|) = -δ * |t| by push_cast; ring]
  exact (h t).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (tangentInner_self_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((hC t).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le)) (abs_nonneg K)))

omit [CompactSpace Y] [T2Space Y] in
/-- The change of the vector field off the boundary. -/
theorem liftedValue_eq (p : Field Y → Field Y) {c : BlownUp Y} (hr : c.radius ≠ 0) :
    liftedValue e p c = liftTangent e c (p c.blowDown) := by
  have h1 : blownPerturbation p c = c.radius⁻¹ • (p c.blowDown).2 := funext fun y => if_pos hr
  have h2 : liftedRate e p c =
      c.radius⁻¹ * ∫ y, ⟪c.spinor y, (p c.blowDown).2 y⟫ ∂frameVolume e := by
    rw [liftedRate, h1, ← integral_const_mul]
    simp [real_inner_smul_right]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun y => ?_))
  · rw [liftedValue, h2, mul_right_comm, inv_mul_cancel₀ hr, one_mul]
    rfl
  · simp [liftedValue, liftTangent, h1, h2, smul_sub, mul_smul]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The velocity of a flow line which is not constant is not a gauge direction. -/
theorem timeDeriv_ne_orbitDirection {x y : Field Y} {z : ℝ → Field Y}
    (hz : IsFlowLine he u q x y z) (h : z 0 ≠ x) (t : ℝ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : timeDeriv 1 z t ≠ orbitDirection he u (z t) f :=
  fun ht => by
    have hzt := isSmoothField_slice hz.smooth t
    have h1 := fieldInner_gradient_orbitDirection hf hu hu0 hq hzt
    rw [← ht, hz.flow, fieldInner_neg_right, neg_eq_zero] at h1
    exact h (hz.eq_of_gradient_eq_zero hu hu0 hq (eq_zero_of_fieldInner_self he
      (isSmoothField_apply (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth) hzt)
        h1) 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily he u E}
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

/-- **Families which separate irreducible paths detect the obstructions** along trajectories off the
boundary which are not constant. -/
theorem detectsWithin_univ
    (hQ : Q.SeparatesIrreducibly {x | IsSmoothField x ∧ gradient he u q x = 0})
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, 0 < (γ t).radius)
    (hne : ¬ IsConstantModuloGauge (e := e) he u γ) :
    Q.DetectsWithin univ q γ := by
  intro κ hκ hQκ
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1.1 hc'.1.1 h1 h2
  have hC := isStationary_blowDown hu hu0 hq hc.1
  have hC' := isStationary_blowDown hu hu0 hq hc'.1
  set z : ℝ → Field Y := fun t => (γ t).blowDown
  have hzs := isSmoothField_slice hz.smooth
  have hκ' := hκ.isTangentAlong
  -- the flow line below the trajectory is not constant
  have h0 : z 0 ≠ c.blowDown := fun h0 => hne fun t => by
    have h3 := hz.eq_of_gradient_eq_zero hu hu0 hq (t₀ := 0) (h0 ▸ hC.2)
    have h4 (t : ℝ) : γ t = blowUp e (z t) := (blowUp_blowDown (hγ.2.1 t) (hr t).ne').symm
    refine ⟨_, const_mem_gaugeGroup norm_one, ?_⟩
    rw [h4 t, h4 0, ← blowUp_gaugeField hu0 (const_mem_gaugeGroup norm_one), gaugeField_one, h3, h3]
  -- the obstruction as a path of variations of this flow line
  set w : ℝ → Field Y := fun t => dualTangent (γ t) (κ t)
  have hw : IsSmoothFamily w :=
    ⟨hκ'.1.1.1, ((hκ'.1.2.contMDiff.comp contMDiff_fst).smul hγ.1.1.2).add
      (((hγ.1.2.inv fun t => (hr t).ne').contMDiff.comp contMDiff_fst).smul hκ'.1.1.2)⟩
  have hws := isSmoothField_slice hw
  have hi : Integrable fun t => fieldNorm e 0 (0, (z t).2) * fieldNorm e 0 (w t) := by
    have h3 {l : Filter ℝ} {r : ℝ} (h : Tendsto (fun t => (γ t).radius) l (𝓝 r)) :
        ∀ᶠ t in l, ∀ _ : Unit, ‖(γ t).radius - r‖ < 1 :=
      (Metric.tendsto_nhds.1 h 1 one_pos).mono fun t ht _ => by rwa [← dist_eq_norm]
    obtain ⟨R, hR⟩ := exists_norm_le_of_eventually (f := fun t (_ : Unit) => (γ t).radius)
      (hγ.1.2.continuous.comp continuous_fst) continuous_const continuous_const (h3 h1.2.1)
        (h3 h2.2.1)
    refine hκ.integrable (K := 4 * R ^ 2 + 2) ((continuous_fieldNorm_family he
      (z := fun t => ((0, (z t).2) : Field Y)) ⟨contMDiff_const, hz.smooth.2⟩ 0).mul
        (continuous_fieldNorm_family he hw 0)) fun t => ?_
    rw [fieldNorm_spinor, sqrt_integral_blowDown (hγ.2.1 t), mul_pow]
    refine (mul_le_mul_of_nonneg_left (fieldNorm_dualTangent_sq_le he (hγ.2.1 t) (hκ'.2 t))
      (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (tangentInner_self_nonneg _)
    have h4 := pow_le_pow_left₀ (hr t).le ((le_abs_self _).trans (hR t ())) 2
    have h5 := mul_inv_cancel₀ (pow_pos (hr t) 2).ne'
    rw [inv_pow]
    linarith
  have hQw (ε : E) : ∫ t, fieldInner e (Q.map ε (z t)) (w t) = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans (hQκ ε)
    rw [liftedValue_eq _ (hr t).ne', tangentInner_liftTangent he (hγ.2.1 t) (hκ'.2 t)
      (isSmoothField_apply (Q.isTame ε).smooth (hzs t)), fieldInner_comm]
  funext t
  obtain ⟨r, f, hf, h3⟩ := hQ _ ⟨hC.1, hC.2⟩ _ ⟨hC'.1, hC'.2⟩ z w hz.smooth hw
    hz.tendsto_atBot hz.tendsto_atTop
    (fun t => ⟨smul_ne_zero (hr t).ne' (spinor_ne_zero (hγ.2.1 t)), fun ht =>
      h0 (hz.eq_of_gradient_eq_zero hu hu0 hq ht.2 0)⟩)
    (fun s t g hg hst => hz.eq_of_eq_gaugeField hu hu0 hq h0 hg hst)
    (fun t f hf => timeDeriv_ne_orbitDirection hu hu0 hq hz h0 t hf) hi hQw t
  -- the tangent vector over it is orthogonal to the obstruction
  set U : Tangent Y := (1 : ℝ) • gaugeDirection (e := e) he u (γ t) f +
    r • tangentTimeDeriv (coordinates γ) t
  have hg := (isTangentAlong_gaugeDirection (he := he) hn hγ.1 hf).2 t
  have hv := isTangent_tangentTimeDeriv he hγ.1 hγ.2.1 t
  have hU : IsTangent e (γ t) U := by
    simpa only [U, one_smul] using isTangent_add_smul he (hγ.2.1 t) hg hv r
  have h4 : pushTangent (γ t) U = w t := by
    have e1 : timeDeriv 1 z t = pushTangent (γ t) (tangentTimeDeriv (coordinates γ) t) :=
      timeDeriv_blowDown hγ.1 t
    have e2 : orbitDirection he u (z t) f =
        pushTangent (γ t) (gaugeDirection (e := e) he u (γ t) f) :=
      (pushTangent_gaugeDirection _ f).symm
    rw [h3, e1, e2, pushTangent_add, one_smul, add_comm]
    refine congrArg (· + _) (Prod.ext rfl ?_)
    simp only [pushTangent, Prod.smul_snd, Prod.smul_fst]
    module
  have h5 : fieldInner e (w t) (w t) = 0 := by
    rw [← tangentInner_liftTangent he (hγ.2.1 t) (hκ'.2 t) (hws t), ← h4,
      liftTangent_pushTangent he (hγ.2.1 t) (hr t).ne' hU.1.2.continuous hU.2,
      tangentInner_smul_add_smul he (hκ'.2 t).1 hg.1 hv.1,
      hκ.tangentInner_velocity hu hu0 hq hγ (fun _ _ => mem_univ _),
      hκ.tangentInner_gaugeDirection hu hu0 hq hγ hf (fun _ _ => mem_univ _), mul_zero, mul_zero,
      add_zero]
  have h6 : dualTangent (γ t) (κ t) = 0 := eq_zero_of_fieldInner_self he (hws t) h5
  refine eq_zero_of_tangentInner_self he (hκ'.2 t).1 ?_
  nth_rw 2 [← liftTangent_pushTangent he (hγ.2.1 t) (hr t).ne' (hκ'.2 t).1.2.continuous (hκ'.2 t).2]
  rw [tangentInner_liftTangent he (hγ.2.1 t) (hκ'.2 t)
    (isSmoothField_pushTangent (hγ.2.1 t).1 (hκ'.2 t).1), h6]
  simp [fieldInner]

section Boundary

variable (hγ : IsTrajectory he u q a b γ) {κ : ℝ → Tangent Y}
  (hκ : IsObstructionWithin he u q boundaryVariations γ κ)

include hγ hκ

/-- An obstruction along a trajectory on the boundary with moving one-forms, if it is orthogonal to
a family which separates reducible paths. -/
theorem IsObstructionWithin.of_separatesReducible (hr : ∀ t, (γ t).radius = 0)
    (hf : ∃ t, (γ t).form ≠ (γ 0).form) {R : (ℝ → Field Y) → (ℝ → Field Y) → Prop}
    (hQ : Q.SeparatesReducible {x | IsSmoothField x ∧ gradient he u q x = 0} R)
    (hQκ : ∀ ε, ∫ t, tangentInner e (κ t) (liftedValue e (Q.map ε) (γ t)) = 0) :
    R (fun t => ((γ t).form, (γ t).spinor)) fun t => ((κ t).1, (κ t).2.2) := by
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1.1 hc'.1.1 h1 h2
  have hC := isStationary_blowDown hu hu0 hq hc.1
  have hC' := isStationary_blowDown hu hu0 hq hc'.1
  have e1 {c : BlownUp Y} (hr : c.radius = 0) : c.blowDown = (c.form, 0) := by
    rw [BlownUp.blowDown, hr, zero_smul]
  have e2 {l : Filter ℝ} [l.NeBot] {r : ℝ} (h : Tendsto (fun t => (γ t).radius) l (𝓝 r)) : r = 0 :=
    tendsto_nhds_unique h (by simpa only [hr] using tendsto_const_nhds)
  simp only [e1 (hr _), e1 (e2 h1.2.1), e1 (e2 h2.2.1)] at hz hC hC'
  have h0 : (((γ 0).form, 0) : Field Y) ≠ (c.form, 0) := fun h0 => hf.elim fun t ht => ht <| by
    have h3 := hz.eq_of_gradient_eq_zero hu hu0 hq (t₀ := 0) (h0 ▸ hC.2)
    exact congrArg Prod.fst ((h3 t).trans (h3 0).symm)
  have hκ' := hκ.isTangentAlong
  have hκr (t : ℝ) : (κ t).2.1 = 0 := hκ.mem t
  set z : ℝ → Field Y := fun t => ((γ t).form, (γ t).spinor)
  set w : ℝ → Field Y := fun t => ((κ t).1, (κ t).2.2)
  have hzs := isSmoothField_slice (z := z) hγ.1.1
  have hws := isSmoothField_slice (z := w) hκ'.1.1
  have hi : Integrable fun t => fieldNorm e 0 (w t) :=
    hκ.integrable (K := 4) (continuous_fieldNorm_family he hκ'.1.1 0) fun t =>
      (fieldNorm_zero_sq_le_fieldInner he (hws t)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_self_nonneg _)) (by norm_num))
  have hQw (ε : E) : ∫ t, fieldInner e ((Q.map ε ((z t).1, 0)).1,
      (fieldDerivative (Q.map ε) ![(0, (z t).2)] ((z t).1, 0)).2) (w t) = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans (hQκ ε)
    have hp := (Q.isTame ε).smooth
    have ha : IsSmoothField (((γ t).form, 0) : Field Y) := ⟨(hzs t).1, contMDiff_const⟩
    have hφ : IsSmoothField ((0, (γ t).spinor) : Field Y) := ⟨contMDiff_const, (hzs t).2⟩
    have h3 : blownPerturbation (Q.map ε) (γ t) =
        (fieldDerivative (Q.map ε) ![(0, (γ t).spinor)] ((γ t).form, 0)).2 := funext fun y => by
      rw [blownPerturbation, if_neg (not_not.2 (hr t))]
      simp [fieldDerivative]
    have h4 := fieldInner_sub_left he (x := ((Q.map ε ((γ t).form, 0)).1,
      (fieldDerivative (Q.map ε) ![(0, (γ t).spinor)] ((γ t).form, 0)).2))
        (x' := (0, liftedRate e (Q.map ε) (γ t) • (γ t).spinor))
          ⟨(isSmoothField_apply hp ha).1, (isSmoothField_fieldDerivative hp ha hφ).2⟩
            ⟨contMDiff_const, (isSmoothField_smul hφ (liftedRate e (Q.map ε) (γ t))).2⟩ (hws t)
    have h5 : fieldInner e (0, liftedRate e (Q.map ε) (γ t) • (γ t).spinor) (w t) = 0 := by
      simp [fieldInner, real_inner_smul_left, integral_const_mul, w, (hκ'.2 t).2]
    rw [h5, sub_zero] at h4
    rw [tangentInner, hκr, zero_mul, add_zero, liftedValue, e1 (hr t), h3]
    exact h4.symm.trans ((fieldInner_comm _ _).trans (congrArg (fieldInner e (w t))
      (Prod.ext (sub_zero _) rfl)))
  refine hQ _ _ ⟨hC.1, hC.2⟩ ⟨hC'.1, hC'.2⟩ z w hγ.1.1 hκ'.1.1
    (fun t => spinor_ne_zero (hγ.2.1 t)) (fun t ht =>
      h0 (hz.eq_of_gradient_eq_zero hu hu0 hq ht.2 0)) hz.tendsto_atBot hz.tendsto_atTop
        ⟨1, fun t => by rw [fieldNorm_spinor, (hγ.2.1 t).2.2, Real.sqrt_one]⟩
          (fun s t g hg hst => hz.eq_of_eq_gaugeField hu hu0 hq h0 hg hst)
            (fun t f hf h => ?_) hi hQw
  refine timeDeriv_ne_orbitDirection hu hu0 hq hz h0 t hf (Prod.ext ?_ (funext fun y => ?_))
  · rw [timeDeriv_one] at h ⊢
    exact h
  · simp [timeDeriv_one, orbitDirection, spinorSMul]

/-- An obstruction within the boundary is orthogonal to the gauge orbits. -/
private theorem tangentInner_gaugeDirection_boundary {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
    tangentInner e (κ t) (gaugeDirection (e := e) he u (γ t) f) = 0 :=
  hκ.tangentInner_gaugeDirection hu hu0 hq hγ hf (fun χ _ t => by simp [gaugeDirection]) t

/-- An obstruction whose spinors are multiples of `i φ` has none. -/
theorem IsObstructionWithin.spinor_eq_zero
    (h : AreSpinorsTurned he u (fun t => ((γ t).form, (γ t).spinor)) fun t => ((κ t).1, (κ t).2.2))
    (t : ℝ) : (κ t).2.2 = 0 := by
  obtain ⟨s, h4⟩ := h t
  replace h4 : (κ t).2.2 = fun y =>
    s • spinorSMul (direction he u y) Complex.I ((γ t).spinor y) := h4
  have h5 : s = 0 := by
    have h6 := tangentInner_gaugeDirection_boundary hu hu0 hq hγ hκ (f := fun _ => 1)
      contMDiff_const t
    have h7 (k : Fin 3) (y : Y) : frameDeriv e k (fun _ => (1 : ℝ)) y = 0 := by
      simp [frameDeriv]
      rfl
    have h8 (y : Y) (ψ : ℍ[ℝ]) : ‖spinorSMul (direction he u y) Complex.I ψ‖ = ‖ψ‖ :=
      SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I ψ
    rw [tangentInner, show (κ t).2.1 = 0 from hκ.mem t, zero_mul, add_zero, h4] at h6
    simpa [fieldInner, gaugeDirection, h7, h8, real_inner_smul_left, integral_const_mul,
      (hγ.2.1 t).2.2] using h6
  exact funext fun y => by simp [h4, h5]

end Boundary

/-- **Families which separate reducible paths detect the obstructions** along trajectories on the
boundary with moving connections. -/
theorem detectsWithin_boundaryVariations
    (hQ : Q.SeparatesReducible {x | IsSmoothField x ∧ gradient he u q x = 0}
      fun z w => AreSpinorsTurned he u z w ∧ AreFormsTangent he u z w)
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∃ t, (γ t).form ≠ (γ 0).form) :
    Q.DetectsWithin boundaryVariations q γ := by
  intro κ hκ hQκ
  have hn := contMDiff_direction he u hu hu0
  have hκ' := hκ.isTangentAlong
  have hκr (t : ℝ) : (κ t).2.1 = 0 := hκ.mem t
  obtain ⟨hs, hv⟩ := hκ.of_separatesReducible hu hu0 hq hγ hr hf hQ hQκ
  replace hs := hκ.spinor_eq_zero hu hu0 hq hγ hs
  funext t
  obtain ⟨r, f, hf, h3⟩ := hv t
  have h4 : (timeDeriv 1 (fun t => ((γ t).form, (γ t).spinor)) t).1 =
      (tangentTimeDeriv (coordinates γ) t).1 := by
    rw [timeDeriv_one]
    exact funext fun y => deriv_pi fun k =>
      (contDiff_pi.1 (contDiff_of_isSmoothFamily hγ.1.1 y).1 k).differentiable (by simp) t
  have h7 := tangentInner_smul_add_smul he (hκ'.2 t).1
    ((isTangentAlong_gaugeDirection (he := he) hn hγ.1 hf).2 t).1
      (isTangent_tangentTimeDeriv he hγ.1 hγ.2.1 t).1 1 r
  rw [tangentInner_gaugeDirection_boundary hu hu0 hq hγ hκ hf, hκ.tangentInner_velocity hu hu0 hq hγ
    fun χ _ t => by simp [tangentTimeDeriv, coordinates, hr], mul_zero, mul_zero, add_zero] at h7
  have h8 : (κ t).1 = ((1 : ℝ) • gaugeDirection (e := e) he u (γ t) f +
      r • tangentTimeDeriv (coordinates γ) t).1 := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← h4, one_smul, add_comm]
    exact h3
  refine eq_zero_of_tangentInner_self he (hκ'.2 t).1 (Eq.trans ?_ h7)
  simp only [tangentInner, fieldInner, hκr, hs, Pi.zero_apply, ← h8, inner_zero_left, zero_mul]

end MonopoleFloer
