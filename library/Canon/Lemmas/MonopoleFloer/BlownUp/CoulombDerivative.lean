/-
The derivative of the flow on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect

/-!
# The derivative of the flow in Coulomb gauge

The vector field on the triples `(ξ, a, (1 + r) φ)` takes smooth paths to smooth paths, and its
derivative at a triple consists of that of the vector field on the blow-up and of the derivatives of
the gauge condition.  So the maps of the semilinear flow in a Hilbert space have this derivative at
smooth triples, in every order.

## Main definition

* `MonopoleFloer.coulombDerivative he u s q w k`: the derivative at `w` along `k`.

## Main results

* `MonopoleFloer.isSmoothFamily_coulombField`: smooth paths.
* `MonopoleFloer.hasDerivAt_coulombField`: the derivative along a path.
* `MonopoleFloer.IsCoulombFlow.exists_fderiv`: the derivative in every order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Moved along `ψ` by a suitable parameter, which has velocity one at zero, `φ` does not become
zero. -/
theorem exists_curve_ne_zero {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ ψ : Y → V}
    (h : φ ≠ 0) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ a 0 = 0 ∧ HasDerivAt a 1 0 ∧
      ∀ t, φ + a t • ψ ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h
  have h1 : Continuous fun t : ℝ => φ y + t • ψ y := by fun_prop
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 ((h1.tendsto 0).eventually_ne
    (by simpa using hy : φ y + (0 : ℝ) • ψ y ≠ 0))
  refine ⟨fun t => δ / 2 * Real.sin (t / (δ / 2)), by fun_prop, by simp, ?_, fun t h3 => ?_⟩
  · refine ((((hasDerivAt_id (0 : ℝ)).div_const (δ / 2)).sin).const_mul (δ / 2)).congr_deriv ?_
    simp [hδ.ne']
  · refine h2 (y := δ / 2 * Real.sin (t / (δ / 2))) ?_ (congrFun h3 y)
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (by positivity)]
    have := Real.abs_sin_le_one (t / (δ / 2))
    rw [← Real.norm_eq_abs] at this
    nlinarith

/-- The velocity of a smooth path of variations at a point. -/
theorem IsSmoothTangentPath.hasDerivAt {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v)
    (t : ℝ) (y : Y) : HasDerivAt (fun s => (v s).1 y) ((tangentTimeDeriv v t).1 y) t ∧
      HasDerivAt (fun s => (v s).2.1) (tangentTimeDeriv v t).2.1 t ∧
      HasDerivAt (fun s => (v s).2.2 y) ((tangentTimeDeriv v t).2.2 y) t := by
  have h := contDiff_of_isSmoothFamily hv.1 y
  exact ⟨hasDerivAt_pi.2 fun k => ((contDiff_pi.1 h.1 k).differentiable (by simp) t).hasDerivAt,
    (hv.2.differentiable (by simp) t).hasDerivAt, (h.2.differentiable (by simp) t).hasDerivAt⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The derivative of the vector field on triples at `w` along `k`. -/
def coulombDerivative {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (s : ℝ) (q : Field Y → Field Y) (w k : Extended Y) :
    Extended Y :=
  let c := pairPoint e w.2
  let v := liftTangent e (blowUp e w.2) k.2
  let x := blownGradient he u q c
  let h := hessian he u q c v
  (fun y => orbitAdjoint he u 0 k.2 y + ∫ z, k.1 z ∂frameVolume e,
    (h.1, (1 + c.radius) • h.2.2 + v.2.1 • x.2.2 + ((s * x.2.1 + (1 - s) * c.radius) • v.2.2 +
        (s * h.2.1 + (1 - s) * v.2.1) • c.spinor)) + (orbitDirection he u w.2 k.1 +
      (0, fun y => w.1 y • spinorSMul (direction he u y) Complex.I (k.2.2 y))))

variable [CompactSpace Y]

/-- The velocity of the points of the blow-up over a path of pairs. -/
theorem tangentTimeDeriv_blowUp {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → Field Y} (hz : IsSmoothFamily z) (h0 : ∀ t, (z t).2 ≠ 0) (t : ℝ) :
    tangentTimeDeriv (coordinates fun t => blowUp e (z t)) t =
      liftTangent e (blowUp e (z t)) (timeDeriv 1 z t) := by
  have hγ := isSmoothTangentPath_blowUp he hz h0
  have hs := isSmoothField_slice hz
  have hc := fun t => isConfiguration_blowUp he (hs t) (h0 t)
  have h1 := isTangent_tangentTimeDeriv he hγ (fun t => (hc t).1) t
  have h2 : (fun t => (blowUp e (z t)).blowDown) = z :=
    funext fun t => blowDown_blowUp he (hs t) (h0 t)
  rw [← liftTangent_pushTangent he (hc t).1 (hc t).2.ne' h1.1.2.continuous h1.2,
    ← timeDeriv_blowDown hγ, h2]

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {s : ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame e.isFrame u q) {w : ℝ → Extended Y}
  (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (w t))
  (h0 : ∀ t, (w t).2.2 ≠ 0)

include hu hu0 hq hw h0

/-- The points of the blow-up which a smooth path of pairs records, and the vector field there. -/
theorem isSmoothTangentPath_blownGradient_pairPoint :
    IsSmoothTangentPath (coordinates fun t => pairPoint e.toFun (w t).2) ∧
      IsSmoothTangentPath fun t => blownGradient e.isFrame u q (pairPoint e.toFun (w t).2) := by
  have hz := (isSmoothFamily_extendedSection_iff.1 hw).2
  have hγ := isSmoothTangentPath_blowUp e.isFrame hz h0
  have h1 := isSmoothFamily_blownGradient hu hu0 hq hγ.1 (hγ.2.sub (contDiff_const (c := (1 : ℝ))))
  exact ⟨⟨hγ.1, hγ.2.sub contDiff_const⟩, h1⟩

/-- **The vector field on triples takes smooth paths to smooth paths.** -/
theorem isSmoothFamily_coulombField : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
    extendedSection (coulombField e.isFrame u s q (w t)) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨hξ, hz⟩ := isSmoothFamily_extendedSection_iff.1 hw
  obtain ⟨hc, hX⟩ := isSmoothTangentPath_blownGradient_pairPoint hu hu0 hq hw h0
  have hr : ContDiff ℝ ∞ fun t => (pairPoint e.toFun (w t).2).radius := hc.2
  have hS := isSmoothFamily_orbitDirection hn hz hξ
  have h1 := isSmoothFamily_orbitAdjoint hn
    (isSmoothFamily_const (x := (0 : Field Y)) ⟨contMDiff_const, contMDiff_const⟩) hz
  have hfin := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have h2 : ContDiff ℝ ∞ fun t => ∫ z, (w t).1 z ∂frameVolume e.toFun := by
    have h := ParametricManifoldIntegral.contDiffOn_integral (μ := frameVolume e.toFun)
      (w := fun _ => 1) isOpen_univ continuous_const (hξ.contMDiffOn (s := univ ×ˢ univ))
    simpa only [one_smul, contDiffOn_univ] using h
  refine isSmoothFamily_extendedSection_iff.2 ⟨h1.add (h2.contMDiff.comp contMDiff_fst),
    hX.1.1.add hS.1, ?_⟩
  exact ((((contDiff_const.add hr).contMDiff.comp contMDiff_fst).smul hX.1.2).add
    ((((contDiff_const.mul hX.2).add (contDiff_const.mul hr)).contMDiff.comp contMDiff_fst).smul
      hc.1.2)).add hS.2

/-- **The derivative of the vector field on triples** along a path. -/
theorem hasDerivAt_coulombField {k : Extended Y} {t : ℝ}
    (hk : ∀ y, HasDerivAt (fun r => extendedSection (w r) y) (extendedSection k y) t) (y : Y) :
    HasDerivAt (fun r => extendedSection (coulombField e.isFrame u s q (w r)) y)
      (extendedSection (coulombDerivative e.isFrame u s q (w t) k) y) t := by
  obtain ⟨hξ, hz⟩ := isSmoothFamily_extendedSection_iff.1 hw
  obtain ⟨hc, hX⟩ := isSmoothTangentPath_blownGradient_pairPoint hu hu0 hq hw h0
  have hk' (y : Y) : HasDerivAt (fun r => ((w r).1 y, (w r).2.1 y, (w r).2.2 y))
      (k.1 y, k.2.1 y, k.2.2 y) t := by
    have h := extendedValue.symm.hasFDerivAt.comp_hasDerivAt t (hk y)
    simpa [extendedSection_eq, Function.comp_def] using h
  have hk1 : k.1 = fun y => deriv (fun r => (w r).1 y) t := funext fun y =>
    (hasFDerivAt_fst.comp_hasDerivAt t (hk' y)).deriv.symm
  have hk2 : k.2 = timeDeriv 1 (fun r => (w r).2) t := by
    rw [timeDeriv_one]
    have h (y : Y) := hasFDerivAt_snd.comp_hasDerivAt t (hk' y)
    exact Prod.ext (funext fun y => (hasFDerivAt_fst.comp_hasDerivAt t (h y)).deriv.symm)
      (funext fun y => (hasFDerivAt_snd.comp_hasDerivAt t (h y)).deriv.symm)
  -- the point of the blow-up and the vector field there
  have hv : tangentTimeDeriv (coordinates fun t => pairPoint e.toFun (w t).2) t =
      liftTangent e.toFun (blowUp e.toFun (w t).2) k.2 := by
    rw [hk2, ← tangentTimeDeriv_blowUp e.isFrame hz h0]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact deriv_sub_const _
  have hH := tangentTimeDeriv_blownGradient hu hu0 hq hc t
  rw [hv] at hH
  obtain ⟨-, hc1, hc2⟩ := hc.hasDerivAt t y
  obtain ⟨hX1, hX2, hX3⟩ := hX.hasDerivAt t y
  rw [hH] at hX1 hX2 hX3
  rw [hv] at hc1 hc2
  -- the direction of the gauge orbit
  have hS := hasDerivAt_timeDeriv (isSmoothFamily_orbitDirection
    (contMDiff_direction e.isFrame u hu hu0) hz hξ) t y
  rw [timeDeriv_orbitDirection hz hξ, ← hk1, ← hk2] at hS
  -- the function
  have h1 : HasDerivAt (fun r => orbitAdjoint e.isFrame u 0 (w r).2 y)
      (orbitAdjoint e.isFrame u 0 k.2 y) t := by
    refine (hasDerivAt_orbitAdjoint (z := fun _ => (0 : Field Y))
      (isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩) hz t y).congr_deriv ?_
    have h : (timeDeriv 1 (fun _ => (0 : Field Y)) t).2 y = 0 := by
      rw [timeDeriv_one]
      exact deriv_const _ _
    rw [h, hk2]
    simp [spinorSMul]
  have h2 : HasDerivAt (fun r => ∫ z, (w r).1 z ∂frameVolume e.toFun)
      (∫ z, k.1 z ∂frameVolume e.toFun) t := by
    rw [hk1]
    exact hasDerivAt_integral e.isFrame hξ t
  exact extendedValue.hasFDerivAt.comp_hasDerivAt t ((h1.add h2).prodMk
    ((hX1.add hS.1).prodMk ((((hc1.const_add 1).smul hX3).add
      (((hX2.const_mul s).add (hc1.const_mul (1 - s))).smul hc2)).add hS.2)))

omit hu hu0 hq hw h0

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  {x : FrameFields e.isFrame SpinorPair} (hx : (extendedSection.symm ⇑x).2.2 ≠ 0)

include h hx hu hu0

/-- **The derivative of the maps of a flow** at smooth triples. -/
theorem IsCoulombFlow.exists_fderiv (ε : P) (hq : IsTame e.isFrame u (q ε))
    (v : FrameFields e.isFrame SpinorPair) :
    ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection (coulombDerivative e.isFrame u s
        (q ε) (extendedSection.symm ⇑x) (extendedSection.symm ⇑v)) ∧
      ∀ n, fderiv ℝ (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) v) =
        hT.embed (n + 2) (w + freeOperator hn v) := by
  obtain ⟨a, ha, ha0, ha1, hne⟩ := exists_curve_ne_zero (ψ := (extendedSection.symm ⇑v).2.2) hx
  let p : ℝ → FrameFields e.isFrame SpinorPair := fun t => x + a t • v
  have hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) :=
    (x.contMDiff.comp contMDiff_snd).add
      ((ha.contMDiff.comp contMDiff_fst).smul (v.contMDiff.comp contMDiff_snd))
  have hp0 (t : ℝ) : (extendedSection.symm ⇑(p t)).2.2 ≠ 0 := hne t
  have hp1 : p 0 = x := by simp [p, ha0]
  choose W hW hN using fun t => h.exists_value ε (p t) (hp0 t)
  have hp2 : (fun t => extendedSection (extendedSection.symm ⇑(p t))) = fun t => ⇑(p t) :=
    funext fun t => LinearEquiv.apply_symm_apply _ _
  have hWs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(W t) := by
    rw [funext hW]
    exact isSmoothFamily_coulombField hu hu0 hq (by rwa [hp2]) hp0
  have hd := FarTopology.InstantonClosed.contMDiff_timeDeriv hWs
  have h1 (y : Y) : HasDerivAt (fun t => W t y) (extendedSection (coulombDerivative e.isFrame u s
      (q ε) (extendedSection.symm ⇑x) (extendedSection.symm ⇑v)) y) 0 := by
    have h2 := hasDerivAt_coulombField (s := s) hu hu0 hq
      (w := fun t => extendedSection.symm ⇑(p t)) (by rwa [hp2]) hp0 (t := 0)
      (k := extendedSection.symm ⇑v) (fun y => ?_) y
    · rw [hp1] at h2
      simpa only [hW] using h2
    · simp only [LinearEquiv.apply_symm_apply]
      exact ((ha1.smul_const (v y)).const_add (x y)).congr_deriv (one_smul ℝ _)
  obtain ⟨w, hw⟩ : ∃ w : FrameFields e.isFrame SpinorPair, ∀ y,
      HasDerivAt (fun t => W t y) (w y) 0 :=
    ⟨.mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hd 0),
      fun y => (h1 y).differentiableAt.hasDerivAt⟩
  have hL (L : FrameFields e.isFrame SpinorPair →ₗ[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)) : HasDerivAt (fun t => L (p t)) (L v) 0 := by
    simp only [p, map_add, map_smul]
    exact ((ha1.smul_const (L v)).const_add (L x)).congr_deriv (one_smul ℝ _)
  refine ⟨w, funext fun y => (hw y).unique (h1 y), fun n => ?_⟩
  have h2 := (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hWs hw (n + 2)
  have h3 := ((h.contDiffAt n ε (mt (h.apply_embed_eq_zero_iff hu0 (n + 2) x).1
    hx)).differentiableAt (by simp)).hasFDerivAt
  have h4 := h3.comp_hasDerivAt_of_eq 0 (hL (hT.embed (n + 2))) (by rw [hp1])
  have h5 := hL (hT.embed (n + 2) ∘ₗ freeOperator hn)
  have h6 : (fun t => N n ε (hT.embed (n + 2) (p t))) = fun t =>
      hT.embed (n + 2) (W t) + hT.embed (n + 2) (freeOperator hn (p t)) :=
    funext fun t => (hN t n).trans (map_add _ _ _)
  have h7 : HasDerivAt (fun t => N n ε (hT.embed (n + 2) (p t)))
      (hT.embed (n + 2) w + hT.embed (n + 2) (freeOperator hn v)) 0 := by
    rw [h6]
    exact h2.add h5
  rw [map_add]
  exact h4.unique h7

end MonopoleFloer
