/-
The component normal to the boundary of the linearised equation over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ScalarPart

/-!
# The component normal to the boundary

Along a trajectory in the boundary of the blow-up the linearised equation is a scalar equation for
the component normal to the boundary, and the rate is its coefficient.  So equations with another
coefficient in this direction bound the normal component of the fields over the cylinder, if the
coefficient has a sign, up to the derivative of a bounded function.  If the coefficient becomes
positive, one number is needed as well.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_normal_fields`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_normal_point`: the scalar equation at critical
  points.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_line_sub_le`: **the bound** for coefficients
  with a sign.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_line_sub_le_add`: the bound for coefficients
  which become positive.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace
open Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The spinors of a path as a section over the cylinder. -/
private theorem isSmooth_spinor {γ : ℝ → BlownUp D.Slice} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
    𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => (γ p.1).spinor p.2) :
    D.pairs.cylinder.IsSmooth fun p => D.toSection (0, (0, (γ p.1).spinor)) p.2 := by
  have h : D.spinc.pairs.IsSmooth (D.pathEquiv (fun _ => 0, fun t => (0, (γ t).spinor))) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2
      (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hφ))
  exact funext (D.slicePair_pathEquiv (fun _ => 0) fun t => (0, (γ t).spinor)) ▸
    D.isParallel_slicePair.isSmooth h

/-- The product with a spinor. -/
private theorem inner_spinor {φ : D.Slice → ℍ[ℝ]}
    (h : IsSmoothExtended ((0, 0, φ) : Extended D.Slice))
    (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ⟪D.sectionEquiv (.mk D.isLocalFrameOn _ (contMDiff_extendedSection h)), D.sectionEquiv v⟫ =
      ∫ y, ⟪φ y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume D.frame := by
  rw [LinearIsometryEquiv.inner_map_map, FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 := inner_extendedSection (0, 0, φ) (extendedSection.symm ⇑v) y
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h2.trans (by simp)

/-- Another rate in the direction of a unit vector. -/
theorem inner_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {φ φ' v w : S} (hφ : ‖φ‖ = 1) {β P : Completion S →L[ℝ] Completion S}
    (hP : P v = ⟪φ, v⟫ • (φ : Completion S)) {l : ℝ}
    (h : ⟪(φ : Completion S), w + β v⟫ = l * ⟪φ, v⟫ + ⟪φ', v⟫) (m : ℝ) :
    ⟪(φ : Completion S), w + (β + m • P) v⟫ = (l + m) * ⟪φ, v⟫ + ⟪φ', v⟫ := by
  rw [add_apply, ← add_assoc, inner_add_right, h, smul_apply, hP, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Completion.norm_coe, hφ]
  ring

/-- **The direction normal to the boundary** along a trajectory in the boundary. -/
theorem exists_normal {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0) :
    ∃ (σ : ℝ × D.Slice → SlicePair) (hσ : D.pairs.cylinder.IsSmooth σ), (∀ t, ‖hσ.path t‖ = 1) ∧
      (∀ t, ∃ w : FrameFields D.isLocalFrameOn SpinorPair, hσ.path t = D.sectionEquiv w ∧
        ⇑w = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor))) ∧
      (∀ t (v : SmoothSection D.pairs), D.normalTerm (γ t) v =
        ⟪hσ.path t, v⟫ • (hσ.path t : Completion (SmoothSection D.pairs))) ∧
      ∀ t (β : D.ZeroTerm), D.IsPointTerm (γ t) β → ∀ v : SmoothSection D.pairs,
        ⟪(hσ.path t : Completion (SmoothSection D.pairs)),
          D.isParallelSymbol_slicePairSymbol.operator v + β v⟫ =
            rate D.isLocalFrameOn D.field D.perturbation (γ t) * ⟪hσ.path t, v⟫ +
              ⟪hσ.cylinder_deriv_zero.path t, v⟫ := by
  have hσ := isSmooth_spinor (γ := γ) hγ.1.1.2
  have h (t : ℝ) : IsSmoothExtended ((0, 0, (γ t).spinor) : Extended D.Slice) :=
    ⟨contMDiff_const, contMDiff_const, (hγ.2.1 t).1.2⟩
  have h1 (t : ℝ) : hσ.path t =
      D.sectionEquiv (.mk D.isLocalFrameOn _ (contMDiff_extendedSection (h t))) :=
    DFunLike.ext _ _ fun y => congrArg (D.toSection · y) (extendedSection.symm_apply_apply _).symm
  have h2 (t : ℝ) (v : FrameFields D.isLocalFrameOn SpinorPair) : ⟪hσ.path t, D.sectionEquiv v⟫ =
      ∫ y, ⟪(γ t).spinor y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume D.frame := by
    rw [h1, inner_spinor (h t)]
  have h3 (t : ℝ) : ‖hσ.path t‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← real_inner_self_eq_norm_sq, one_pow, ← (hγ.2.1 t).2.2]
    nth_rw 2 [h1]
    rw [h2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ⟪(γ t).spinor y, (extendedSection.symm (extendedSection (0, 0, (γ t).spinor))).2.2 y⟫ = _
    rw [LinearEquiv.symm_apply_apply, real_inner_self_eq_norm_sq]
  have h4 (t : ℝ) (v : SmoothSection D.pairs) : D.normalTerm (γ t) v =
      ⟪hσ.path t, v⟫ • (hσ.path t : Completion (SmoothSection D.pairs)) := by
    rw [normalTerm, dif_pos (contMDiff_extendedSection (h t)), h1, ← Completion.inner_coe]
    rfl
  refine ⟨_, hσ, h3, fun t => ⟨_, h1 t, rfl⟩, h4,
    fun t β hβ => D.sectionEquiv.surjective.forall.2 fun v => ?_⟩
  obtain ⟨w, hw, h5⟩ := hβ v
  have h6 := isSmoothExtended_symm v.contMDiff
  have h7 := hasDerivAt_radialPart D.contMDiff_field D.field_ne_zero D.isTame hγ h0
    (w := fun _ => extendedSection.symm ⇑v) (h6.1.comp contMDiff_snd)
    ⟨h6.2.1.comp contMDiff_snd, h6.2.2.comp contMDiff_snd⟩ t
  have h8 : pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0)
      (fun _ => extendedSection.symm ⇑v) t = extendedSection.symm ⇑w := by
    have h9 : extendedTimeDeriv (fun _ => extendedSection.symm ⇑v) t = 0 := by
      simp only [extendedTimeDeriv, deriv_const]
      rfl
    rw [hw, LinearEquiv.symm_apply_apply]
    simp [pathOperator, deformedHessian, h9]
  have h9 := (hσ.hasDerivAt_path t).inner ℝ (hasDerivAt_const t (D.sectionEquiv v))
  rw [inner_zero_right, zero_add, funext fun s => h2 s v] at h9
  have h10 := h7.unique h9
  rw [h8] at h10
  rw [h5, ← Completion.coe_add, add_sub_cancel, Completion.inner_coe, h2, h2, ← h10]
  exact (add_sub_cancel _ _).symm

/-- Paths of triples have the same products. -/
theorem inner_pairLp (f g : Lp PairSpace 2 D.metric.cylinder.volume) :
    ⟪D.pairLp f, D.pairLp g⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_pairLp f, coeFn_pairLp g] with p h1 h2
  rw [h1, h2, slicePair.inner_map_map]

private theorem norm_pairLp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.pairLp f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_pairLp]

/-- The change of the equation by a term of order zero. -/
private theorem norm_line_add_sub (c N : ℝ →ᵇ D.ZeroTerm) (v : D.spinc.pairs.jets) :
    ‖D.line (c + N) v - D.line c v‖ =
      ‖D.pairs.sliceTerm N (D.pairs.cylinder.jetValue (D.pairJets v))‖ := by
  have h1 := (evolution_pairJets (c + N) v).symm.trans
    (MetricBundle.evolution_add (B := c) (P := N) (D.pairJets v))
  have h2 := h1.trans (congrArg (· + _) (evolution_pairJets c v))
  exact (norm_pairLp _).symm.trans
    (congrArg norm ((map_sub D.pairLp _ _).trans (sub_eq_of_eq_add' h2)))

/-- **The component normal to the boundary** of fields over the cylinder along a trajectory in the
boundary.  The equations whose coefficient in this direction has a sign, up to a derivative, bound
it. -/
theorem exists_norm_line_sub_le {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0) {c N : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) (hN : ∀ t, N t = D.normalTerm (γ t)) {s ε : ℝ}
    (hs : s * s = 1) (hε : 0 < ε) (M : ℝ) :
    ∃ K, ∀ {m A : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}, Continuous m → ContDiff ℝ 1 A →
      (∀ t, |A t| ≤ M) →
      (∀ t, ε ≤ s * (rate D.isLocalFrameOn D.field D.perturbation (γ t) + m t + deriv A t)) →
      (∀ t, c' t = c t + m t • N t) →
        ∀ v, ‖D.line (c + N) v - D.line c v‖ ≤ K * ‖D.line c' v‖ := by
  obtain ⟨σ, hσ, h1, -, h2, h3⟩ := exists_normal hγ h0
  refine ⟨Real.exp (2 * M) / ε, fun {m A c'} hm hA hM hl hc' v => ?_⟩
  have h4 (t : ℝ) (v : SmoothSection D.pairs) := inner_add_smul (h1 t) (h2 t v)
    (h3 t (c t) (hc t) v) (m t)
  simp only [← hN, ← hc'] at h4
  have h5 : Continuous fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t) + m t :=
    (contDiff_rate D.contMDiff_field D.field_ne_zero D.isTame hγ.1).continuous.add hm
  have h6 := norm_sliceTerm_jetValue_le D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol hσ h1 h4 (P := N)
    (fun t v => (DFunLike.congr_fun (hN t) _).trans (h2 t v)) h5 hA hs hε hM hl (D.pairJets v)
  have h7 := (congrArg norm (evolution_pairJets c' v)).trans (norm_pairLp _)
  exact (norm_line_add_sub c N v).trans_le (h6.trans_eq (congrArg (_ * ·) h7))

/-- A critical point is a constant trajectory. -/
private theorem isTrajectory_const (x : D.Point) : IsTrajectory D.isLocalFrameOn D.field
    D.perturbation (Quot.mk _ x) (Quot.mk _ x) fun _ => x.1 := by
  have hl {l : Filter ℝ} : TendsToPoint D.frame l (fun _ => x.1) x.1 :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  refine ⟨⟨⟨x.2.1.1.1.comp contMDiff_snd, x.2.1.1.2.comp contMDiff_snd⟩, contDiff_const⟩,
    fun _ => x.2.1, fun t => ?_, ⟨_, ⟨x.2, rfl⟩, hl⟩, _, ⟨x.2, rfl⟩, hl⟩
  rw [x.2.2, neg_zero]
  exact Prod.ext (funext fun y => funext fun k => deriv_const _ _)
    (Prod.ext (deriv_const _ _) (funext fun y => deriv_const _ _))

/-- Multiples of a triple as square integrable sections. -/
theorem sliceEquiv_pathLp_of_eq_smul {w : Extended D.Slice} {z : ℝ → Extended D.Slice}
    {v : FrameFields D.isLocalFrameOn SpinorPair} (hv : ⇑v = extendedSection w) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hz : ∀ t, z t = χ t • w) :
    D.pairs.sliceEquiv (D.pairLp (D.pathLp z)) =ᵐ[volume]
      fun t => χ t • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) := by
  obtain ⟨u, hu⟩ : ∃ u : decayingPaths D.Slice, ∀ t, pathsCongr D.sectionEquiv
      (slowSections D.isLocalFrameOn 0 ∘ₗ Submodule.inclusion
        (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)) u t = χ t • D.sectionEquiv v :=
    (isSquareSpace_decayingPaths.exists_eq_smul hχ hχc _).imp fun u hu => congrFun hu
  have h1 : u.1 = z := funext fun t => by
    have h2 := D.sectionEquiv.injective ((hu t).trans (map_smul D.sectionEquiv _ _).symm)
    have h3 : extendedSection (u.1 t) = extendedSection (χ t • w) :=
      (congrArg DFunLike.coe h2).trans
        ((congrArg (χ t • ·) hv).trans (map_smul extendedSection _ _).symm)
    exact (extendedSection.injective h3).trans (hz t).symm
  have h3 : D.pairLp (D.pathLp z) = D.decayingSpaces.value u := by
    have h4 : D.pathLp u.1 = D.pairLp.symm (D.decayingSpaces.value u) := dif_pos u.2
    rw [← h1, h4]
    exact D.pairLp.apply_symm_apply _
  refine (Filter.EventuallyEq.of_eq (congrArg (fun f => ⇑(D.pairs.sliceEquiv f)) h3)).trans
    ((isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const u).trans
      (.of_forall fun t => ?_))
  simp only [Real.exp_zero, one_smul]
  exact (congrArg _ (hu t)).trans (Completion.coe_smul _ _)

/-- Multiples of a spinor as square integrable sections. -/
theorem sliceEquiv_pathLp {φ : D.Slice → ℍ[ℝ]} {v : FrameFields D.isLocalFrameOn SpinorPair}
    (hv : ⇑v = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), φ))) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    D.pairs.sliceEquiv (D.pairLp (D.pathLp fun t => (0, (0, fun y => χ t • φ y)))) =ᵐ[volume]
      fun t => χ t • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) :=
  sliceEquiv_pathLp_of_eq_smul hv hχ hχc fun _ =>
    Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)

/-- **The component normal to the boundary** at a critical point in the boundary.  The equations
whose coefficient in this direction becomes positive bound it up to one number. -/
theorem exists_norm_line_sub_le_add (x : D.Point) (h0 : x.1.radius = 0) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (M T : ℝ) :
    ∃ K, ∀ {m : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}, Continuous m → (∀ t, |m t| ≤ M) →
      (∀ t, T ≤ t → ε ≤ rate D.isLocalFrameOn D.field D.perturbation x.1 + m t) →
      (∀ t, t ≤ -T → rate D.isLocalFrameOn D.field D.perturbation x.1 + m t ≤ -ε) →
      (∀ t, c' t = D.pointTerm x.1 + m t • D.normalTerm x.1) → ∀ v : D.spinc.pairs.jets,
        ‖D.line (.const ℝ (D.pointTerm x.1 + D.normalTerm x.1)) v -
          D.line (.const ℝ (D.pointTerm x.1)) v‖ ≤ K * (‖D.line c' v‖ +
            |⟪D.pathLp fun t => (0, (0, fun y => χ t • x.1.spinor y)),
              D.spinc.pairs.jetValue v⟫|) := by
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_normal (isTrajectory_const x) fun _ => h0
  obtain ⟨w, -, hw⟩ := h2 0
  have h5 := sliceEquiv_pathLp hw hχ hχc
  have h6 (t : ℝ) : D.sectionEquiv w = hσ.path t := by
    obtain ⟨w', h, hw'⟩ := h2 t
    rw [h, FrameFields.ext' (hw.trans hw'.symm)]
  obtain ⟨K, hK⟩ := exists_norm_sliceTerm_jetValue_le D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hσ h1
    (P := .const ℝ (D.normalTerm x.1)) h3 hχ.continuous hχc hχ0 hχ1
    (h5.trans (.of_forall fun t => by simp only [h6 t])) hε
    (|rate D.isLocalFrameOn D.field D.perturbation x.1| + M) T
  refine ⟨K, fun {m c'} hm hM hl₁ hl₂ hc' v => ?_⟩
  have h7 := hK (l := fun t => rate D.isLocalFrameOn D.field D.perturbation x.1 + m t) (B := c')
    (continuous_const.add hm) (fun t => (abs_add_le _ _).trans (add_le_add_right (hM t) _)) hl₁ hl₂
    (fun t v => by
      rw [hc']
      exact inner_add_smul (h1 t) (h3 t v) (h4 t _ (isPointTerm_pointTerm x) v) (m t))
    (D.pairJets v)
  have h8 := (congrArg norm (evolution_pairJets c' v)).trans (norm_pairLp _)
  have h9 := (congrArg (⟪D.pairLp (D.pathLp fun t => (0, (0, fun y => χ t • x.1.spinor y))), ·⟫)
    (jetValue_pairJets v)).trans (inner_pairLp _ _)
  have h10 : BoundedContinuousFunction.const ℝ (D.pointTerm x.1 + D.normalTerm x.1) =
      .const ℝ (D.pointTerm x.1) + .const ℝ (D.normalTerm x.1) := rfl
  rw [h10]
  exact (norm_line_add_sub _ _ v).trans_le
    (h7.trans_eq (congrArg₂ (fun a b => K * (a + |b|)) h8 h9))

/-- **The direction normal to the boundary** at a critical point in the boundary is that of its
spinor. -/
theorem exists_normal_fields (x : D.Point) (h0 : x.1.radius = 0) :
    ∃ w : FrameFields D.isLocalFrameOn SpinorPair,
      ⇑w = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), x.1.spinor)) ∧ ‖D.sectionEquiv w‖ = 1 ∧
      (∀ v : SmoothSection D.pairs, D.normalTerm x.1 v =
        ⟪D.sectionEquiv w, v⟫ • (D.sectionEquiv w : Completion (SmoothSection D.pairs))) ∧
      ∀ v : SmoothSection D.pairs, ⟪(D.sectionEquiv w : Completion (SmoothSection D.pairs)),
        D.isParallelSymbol_slicePairSymbol.operator v + D.pointTerm x.1 v⟫ =
          rate D.isLocalFrameOn D.field D.perturbation x.1 * ⟪D.sectionEquiv w, v⟫ := by
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_normal (isTrajectory_const x) fun _ => h0
  obtain ⟨w, hw, hw'⟩ := h2 0
  have h5 (t : ℝ) : hσ.path t = D.sectionEquiv w := by
    obtain ⟨w', h, h6⟩ := h2 t
    rw [h, FrameFields.ext' (h6.trans hw'.symm)]
  have h6 : hσ.cylinder_deriv_zero.path 0 = 0 :=
    (hσ.hasDerivAt_path 0).unique (funext h5 ▸ hasDerivAt_const _ _)
  refine ⟨w, hw', hw ▸ h1 0, hw ▸ h3 0, fun v => ?_⟩
  rw [← hw, h4 0 _ (isPointTerm_pointTerm x) v, h6, inner_zero_left, add_zero]

/-- **The direction normal to the boundary** at a critical point in the boundary. -/
theorem exists_normal_point (x : D.Point) (h0 : x.1.radius = 0) : ∃ w : SmoothSection D.pairs,
    ‖w‖ = 1 ∧ (∀ v : SmoothSection D.pairs, D.normalTerm x.1 v =
      ⟪w, v⟫ • (w : Completion (SmoothSection D.pairs))) ∧
    ∀ v : SmoothSection D.pairs, ⟪(w : Completion (SmoothSection D.pairs)),
      D.isParallelSymbol_slicePairSymbol.operator v + D.pointTerm x.1 v⟫ =
        rate D.isLocalFrameOn D.field D.perturbation x.1 * ⟪w, v⟫ :=
  have ⟨_, _, h⟩ := exists_normal_fields x h0
  ⟨_, h⟩

end FurtherProofs.MonopoleKnot.SliceDatum
