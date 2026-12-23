/-
The gauge action and the gauge fixing along trajectories of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeEquation
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugePaths

/-!
# The gauge action along trajectories

The gauge fixing on the blow-up, composed with the infinitesimal gauge action, is positive, and a
function on a slice is bounded by its infinitesimal gauge transformation.  Along a trajectory the
infinitesimal gauge transformations which converge at both ends, and the variations held by pairs
which tend to zero, decay modulo gauge.

## Main results

* `MonopoleFloer.integral_mul_gaugeFixing`: the gauge fixing in the mean.
* `MonopoleFloer.exists_integral_sq_le_fieldNorm`: the bound on a slice.
* `MonopoleFloer.IsTrajectory.isDecaying_toTangent`: pairs which tend to zero.
* `MonopoleFloer.IsTrajectory.isDecaying_gaugeDirection_family`: infinitesimal gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

section Fixing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [CompactSpace Y] [T2Space Y] in
/-- The gauge fixing of the opposite pair. -/
theorem gaugeFixing_neg (c : BlownUp Y) (x : Field Y) :
    gaugeFixing he u c (-x) = -gaugeFixing he u c x := by
  funext y
  have h1 (i : Fin 3) : frameDeriv e i (fun z => -x.1 z i) y =
      -frameDeriv e i (fun z => x.1 z i) y := by
    change frameDeriv e i (-fun z => x.1 z i) y = _
    rw [frameDeriv, mfderiv_neg]
    rfl
  simp only [gaugeFixing, h1, Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, inner_neg_right,
    integral_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib]

/-- **The gauge fixing in the mean**: it is the adjoint of the infinitesimal gauge action at the
spinor `r² φ`, up to a mean over the slice. -/
theorem integral_mul_gaugeFixing (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {x : Field Y} (hx : IsSmoothField x)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ y, f y * gaugeFixing he u c x y ∂frameVolume e =
      fieldInner e (orbitDirection he u (c.form, c.radius ^ 2 • c.spinor) f) x +
        (∫ y, ‖c.spinor y‖ ^ 2 * f y ∂frameVolume e) *
          ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), x.2 y⟫ ∂frameVolume e := by
  have hc' : IsSmoothField (c.form, c.radius ^ 2 • c.spinor) :=
    ⟨hc.1, (c.radius ^ 2 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  rw [fieldInner_orbitDirection hn hc' hx hf]
  set s := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), x.2 y⟫ ∂frameVolume e
  have h1 (y : Y) : f y * gaugeFixing he u c x y =
      f y * orbitAdjoint he u (c.form, c.radius ^ 2 • c.spinor) x y +
        ‖c.spinor y‖ ^ 2 * f y * s := by
    simp only [gaugeFixing, orbitAdjoint, spinorSMul, Pi.smul_apply, smul_mul_assoc,
      real_inner_smul_left, s]
    ring
  have h2 : Continuous (orbitAdjoint he u (c.form, c.radius ^ 2 • c.spinor) x) :=
    (isSmoothExtended_pairHessian hn isSmoothMap_zero hc' (w := (0, x))
      ⟨contMDiff_const, hx⟩).1.continuous
  have i1 : Integrable (fun y => f y * orbitAdjoint he u (c.form, c.radius ^ 2 • c.spinor) x y)
    (frameVolume e) := integrable_frameVolume he (hf.continuous.mul h2)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2 * f y) (frameVolume e) :=
    integrable_frameVolume he ((hc.2.continuous.norm.pow 2).mul hf.continuous)
  simp only [h1]
  rw [integral_add i1 (i2.mul_const s), integral_mul_const]

/-- **The gauge fixing of an infinitesimal gauge transformation** is positive. -/
theorem integral_mul_gaugeFixing_orbitDirection_nonneg
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
    {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : 0 ≤ ∫ y, f y * gaugeFixing he u c
      (orbitDirection he u (c.form, c.spinor) f) y ∂frameVolume e := by
  have h1 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y),
      (orbitDirection he u (c.form, c.spinor) f).2 y⟫ = ‖c.spinor y‖ ^ 2 * f y := by
    simp only [orbitDirection, real_inner_smul_right, real_inner_self_eq_norm_sq,
      SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I, mul_comm]
  have h2 (v : ℍ[ℝ]) (a r : ℝ) : 0 ≤ ⟪a • (r ^ 2 • v), a • v⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    have h3 : a * (r ^ 2 * (a * ⟪v, v⟫)) = (a * r) ^ 2 * ⟪v, v⟫ := by ring
    rw [h3]
    exact mul_nonneg (sq_nonneg _) real_inner_self_nonneg
  rw [integral_mul_gaugeFixing hn hc (isSmoothField_orbitDirection hf hn hc) hf]
  simp only [h1]
  refine add_nonneg (integral_nonneg fun y => add_nonneg ?_ (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun k _ => mul_self_nonneg _))) (mul_self_nonneg _)
  refine (h2 (spinorSMul (direction he u y) Complex.I (c.spinor y)) (f y) c.radius).trans_eq ?_
  exact congrArg (fun v => ⟪f y • v, _⟫) (smul_mul_assoc (c.radius ^ 2) (c.spinor y) _).symm

variable (he) in
/-- **Functions on a slice** are bounded by their infinitesimal gauge transformations. -/
theorem exists_integral_sq_le_fieldNorm [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : BlownUp Y, IsConfiguration e c → (∀ y, ‖c.spinor y‖ ≤ C) →
      ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∫ y, f y ^ 2 ∂frameVolume e ≤
        K * fieldNorm e 0 (orbitDirection he u (c.form, c.spinor) f) ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_integral_sq_le_energy_add_sq he (C ^ 2)
  refine ⟨K, hK, fun c hc hC f hf => ?_⟩
  have hρ : Continuous fun y => ‖c.spinor y‖ ^ 2 := hc.1.2.continuous.norm.pow 2
  refine (h (fun y => ‖c.spinor y‖ ^ 2) hρ (fun y => ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
    (hC y) 2⟩) hc.2.2 f hf).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  have h1 := (integral_nonneg fun y => mul_nonneg (sq_nonneg ‖c.spinor y‖) (sq_nonneg
    (f y - ∫ y, ‖c.spinor y‖ ^ 2 * f y ∂frameVolume e))).trans_eq
      (integral_mul_sub_sq he hρ hc.2.2 hf.continuous)
  have i1 : Integrable (fun y => ∑ i, frameDeriv e i f y ^ 2) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous.pow 2)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2 * f y ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hρ.mul (hf.continuous.pow 2))
  refine (add_le_add le_rfl (sub_nonneg.1 h1)).trans ?_
  have hS := isSmoothField_orbitDirection (he := he) hf hn hc.1
  rw [← integral_add i1 i2, fieldNorm_zero_sq]
  refine integral_mono (i1.add i2) (integrable_frameVolume he
    ((hS.2.continuous.norm.fun_pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hS.1.continuous).pow 2))) fun y => ?_
  have h2 : ‖(orbitDirection he u (c.form, c.spinor) f).2 y‖ = ‖f y‖ * ‖c.spinor y‖ := by
    rw [orbitDirection, norm_smul, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
  simp only [h2, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [add_comm, mul_comm (f y ^ 2)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have h3 : (orbitDirection he u (c.form, c.spinor) f).1 y i = -2 * frameDeriv e i f y := rfl
  rw [h3]
  linarith [sq_nonneg (frameDeriv e i f y)]

end Fixing

section Variations

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **Paths of pairs which tend to zero** hold variations that decay. -/
theorem IsTrajectory.isDecaying_toTangent {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {w : ExtendedPath Y}
    (hw : IsSmoothFamily fun t => (w t).2) (h₀ : TendsToField e atBot (fun t => (w t).2) 0)
    (h₁ : TendsToField e atTop (fun t => (w t).2) 0) :
    IsDecaying he u γ fun t => toTangent e (γ t) (w t).2 := by
  have hs := isSmoothField_slice hγ.1.1
  have hws := isSmoothField_slice hw
  have key {l : Filter ℝ} [l.IsCountablyGenerated] {c : BlownUp Y} (hc : IsConfiguration e c)
      (h : TendsToPoint e l γ c) (h' : TendsToField e l (fun t => (w t).2) 0) :
      ∃ c v, TendsToPoint e l γ c ∧ IsOrbitTangent he u c v ∧
        TendsToTangent e l (fun t => toTangent e (γ t) (w t).2) v := by
    have h1 := tendsto_integral_inner he (fun t => (hs t).2.continuous)
      (fun t => (hws t).2.continuous) hc.1.2.continuous continuous_zero h.2.2 h'.2
    simp only [Pi.zero_apply, inner_zero_right, integral_zero] at h1
    have h2 (r : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • φ) := (r • ContinuousLinearMap.id ℝ _).contMDiff.comp hφ
    have h3 := tendsSmoothly_add he (g := 0) (fun t => (hws t).2) (fun t => h2 _ (hs t).2)
      contMDiff_const (h2 _ hc.1.2) h'.2
      (tendsSmoothly_smul he (fun t => (hs t).2) hc.1.2 h1.neg h.2.2)
    rw [neg_zero, zero_smul, add_zero] at h3
    have h4 := orbitDirection_zero (he := he) (u := u) (x := (c.form, c.spinor))
    refine ⟨c, 0, h, ⟨0, contMDiff_const, Prod.ext (congrArg Prod.fst h4).symm
      (Prod.ext rfl (congrArg Prod.snd h4).symm)⟩, h'.1, h1,
        Eq.mp (congrArg (TendsSmoothly e l · 0) (funext fun t => ?_)) h3⟩
    exact (congrArg _ (neg_smul (toTangent e (γ t) (w t).2).2.1 (γ t).spinor)).trans
      (sub_eq_add_neg _ _).symm
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  exact ⟨isTangentAlong_of_isSmoothFamily he hγ.1 hγ.2.1 hw, key hc.1.1 h1 h₀, key hc'.1.1 h2 h₁⟩

/-- **Infinitesimal gauge transformations which converge** at both ends decay modulo gauge. -/
theorem IsTrajectory.isDecaying_gaugeDirection_family {o : Manifold.Orientation (𝓡 3) Y}
    {e : InstantonFloer.Closed.OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
    {q : Field Y → Field Y} {a b : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a b γ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F) {f f' : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f')
    (h₀ : TendsSmoothly e.toFun atBot F f) (h₁ : TendsSmoothly e.toFun atTop F f') :
    IsDecaying e.isFrame u γ fun t =>
      gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t) := by
  have hFt := FarTopology.InstantonClosed.contMDiff_slice hF
  have hs := isSmoothFamily_orbitDirection (e := e) hn hγ.1.1 hF
  have key {l : Filter ℝ} {c : BlownUp Y} {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hc : IsConfiguration e.toFun c) (h : TendsToPoint e.toFun l γ c)
      (h1 : TendsSmoothly e.toFun l F f) : ∃ c v, TendsToPoint e.toFun l γ c ∧
        IsOrbitTangent e.isFrame u c v ∧ TendsToTangent e.toFun l
          (fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t)) v := by
    have h2 := tendsToField_orbitDirection hn (isSmoothField_slice hγ.1.1) hc.1 ⟨h.1, h.2.2⟩ hFt hf
      h1
    exact ⟨c, _, h, ⟨f, hf, rfl⟩, h2.1, tendsto_const_nhds, h2.2⟩
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  exact ⟨⟨⟨hs, contDiff_const⟩, fun t => ⟨isSmoothField_slice hs t,
    integral_inner_gaugeDirection _ _⟩⟩, key hf hc.1.1 h1 h₀, key hf' hc'.1.1 h2 h₁⟩

end Variations

end MonopoleFloer
