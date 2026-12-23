/-
The pairs which record the points of the blow-up, and sums of perturbations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# The pairs of the points of the blow-up

The point `(a, r, φ)` of the blow-up is determined by the pair `(a, (1 + r) φ)`.  A perturbation
moves the vector field on the blow-up, and that in Coulomb gauge, by a term which is additive in the
perturbation.

## Main results

* `MonopoleFloer.pairPoint_toPair`: the point is determined by the pair.
* `MonopoleFloer.toPair_pairPoint`: the pair of the point which a pair records.
* `MonopoleFloer.blownGradient_add`, `MonopoleFloer.coulombField_add`: the vector fields of a sum of
  perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The point of a pair**: the pair determines the point. -/
theorem pairPoint_toPair {c : BlownUp Y} (hc : IsConfiguration e c) : pairPoint e c.toPair = c := by
  have h0 : 0 < 1 + c.radius := by linarith [hc.2.1]
  have h : blowUp e c.toPair = ⟨c.form, 1 + c.radius, c.spinor⟩ :=
    blowUp_blowDown (c := ⟨c.form, 1 + c.radius, c.spinor⟩) ⟨hc.1, h0.le, hc.2.2⟩ h0.ne'
  refine BlownUp.ext rfl ?_ ?_ <;> simp [pairPoint, h]

section Path

variable {o : Manifold.Orientation (𝓡 3) Y} {e : InstantonFloer.Closed.OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
  {v : ℝ → FarTopology.InstantonClosed.FrameFields e.isFrame SpinorPair}
  (hv : IsCoulombPath u γ θ v)

include hv

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The gauge transformations of the triples of a path. -/
theorem IsCoulombPath.mem_gaugeGroup (t : ℝ) :
    (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
  simpa using exp_mem_gaugeGroup
    (hv.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id)) 1

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction e.isFrame u))
  (hu0 : ∀ x, u x ≠ 0) (hγ : ∀ t, IsConfiguration e.toFun (γ t)) (t : ℝ)

include hn hu0 hγ

/-- The triples of a path on the blow-up record its points, up to gauge. -/
theorem IsCoulombPath.pairPoint_eq : pairPoint e.toFun (extendedSection.symm ⇑(v t)).2 =
    (γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I) := by
  rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  exact pairPoint_toPair ((hγ t).gauge hn (hv.mem_gaugeGroup t) hu0)

/-- The spinors of the triples of a path do not vanish. -/
theorem IsCoulombPath.spinor_ne_zero : (extendedSection.symm ⇑(v t)).2.2 ≠ 0 := by
  rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have h := (hγ t).gauge hn (hv.mem_gaugeGroup t) hu0
  exact smul_ne_zero (by linarith [h.2.1]) (FurtherProofs.MonopoleKnot.spinor_ne_zero h)

end Path

/-- The point which a smooth pair records is smooth. -/
theorem isSmoothField_pairPoint {x : Field Y} (hx : IsSmoothField x) :
    IsSmoothField ((pairPoint e x).form, (pairPoint e x).spinor) :=
  ⟨hx.1, ((√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    hx.2⟩

variable [CompactSpace Y]

/-- The pair of the point which a pair records. -/
theorem toPair_pairPoint (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {x : Field Y} (hx : IsSmoothField x) (h0 : x.2 ≠ 0) : (pairPoint e x).toPair = x := by
  have h := blowDown_blowUp he hx h0
  rwa [BlownUp.toPair, pairPoint, BlownUp.radius_mk, add_sub_cancel]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : Field Y → Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The perturbation on the blow-up is additive in the perturbation. -/
theorem blownPerturbation_add (hq : IsSmoothMap q) (hp : IsSmoothMap p) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) :
    blownPerturbation (q + p) c = blownPerturbation q c + blownPerturbation p c := by
  funext y
  by_cases hr : c.radius = 0
  · have h (q : Field Y → Field Y) (hq : IsSmoothMap q) :
        DifferentiableAt ℝ (fun s : ℝ => (q (c.form, s • c.spinor)).2 y) 0 := by
      simpa using (hq.hasDerivAt_line (x := (c.form, 0)) (h := (0, c.spinor))
        ⟨hc.1, contMDiff_const⟩ ⟨contMDiff_const, hc.2⟩ y).2.differentiableAt
    simpa [blownPerturbation, hr] using deriv_fun_add (h q hq) (h p hp)
  · simp [blownPerturbation, hr]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
/-- The perturbation on the blow-up is homogeneous in the perturbation. -/
theorem blownPerturbation_smul (r : ℝ) (p : Field Y → Field Y) (c : BlownUp Y) :
    blownPerturbation (r • p) c = r • blownPerturbation p c := by
  funext y
  by_cases hr : c.radius = 0
  · simpa [blownPerturbation, hr] using deriv_fun_const_smul_field r _
  · simp [blownPerturbation, hr, smul_comm r]

omit [CompactSpace Y] in
/-- The change of the vector field on the blow-up is homogeneous in the perturbation. -/
theorem liftedValue_smul (r : ℝ) (p : Field Y → Field Y) (c : BlownUp Y) :
    liftedValue e (r • p) c = r • liftedValue e p c := by
  have h : liftedRate e (r • p) c = r * liftedRate e p c := by
    simp only [liftedRate, blownPerturbation_smul, Pi.smul_apply, real_inner_smul_right,
      integral_const_mul]
  refine Prod.ext rfl (Prod.ext ?_ (funext fun y => ?_))
  · simp [liftedValue, h, mul_assoc]
  · simp [liftedValue, h, blownPerturbation_smul, smul_sub, mul_smul]

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hp : IsTame he u p)

include hu hu0 hq hp

/-- **The vector field on the blow-up of a sum of perturbations.** -/
theorem blownGradient_add {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    blownGradient he u (q + p) c = blownGradient he u q c + liftedValue e p c := by
  have h1 (y : Y) : spinorGradient he u (q + p) c y =
      spinorGradient he u q c y + blownPerturbation p c y := by
    simp [spinorGradient, blownPerturbation_add hq.smooth hp.smooth hc, add_assoc]
  have h2 : rate he u (q + p) c = rate he u q c + liftedRate e p c := by
    have h3 := contMDiff_spinorGradient_of_isTame hu hu0 hq hc
    have h4 := contMDiff_spinorGradient_of_isTame hu hu0 (isTame_add hu hu0 hq hp) hc
    have h5 : Continuous (blownPerturbation p c) := by
      refine (h4.continuous.sub h3.continuous).congr fun y => ?_
      rw [Pi.sub_apply, h1, add_sub_cancel_left]
    simp only [rate, liftedRate, h1, inner_add_right]
    exact integral_add (integrable_frameVolume he (hc.2.continuous.inner h3.continuous))
      (integrable_frameVolume he (hc.2.continuous.inner h5))
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
  · simp [blownGradient, liftedValue, gradient_eq_add he u (q + p), gradient_eq_add he u q,
      add_assoc]
  · simp [blownGradient, liftedValue, h2, add_mul]
  · simp [blownGradient, liftedValue, h1, h2, add_smul]
    abel

/-- **The vector field in Coulomb gauge of a sum of perturbations.** -/
theorem coulombField_add (s : ℝ) {w : Extended Y} (hw : IsSmoothField w.2) {c : BlownUp Y}
    (hc : c = pairPoint e w.2) : coulombField he u s (q + p) w = coulombField he u s q w +
      (0, (liftedValue e p c).1,
        (1 + c.radius) • (liftedValue e p c).2.2 + (s * (liftedValue e p c).2.1) • c.spinor) := by
  have h := blownGradient_add hu hu0 hq hp (c := c) (hc ▸ isSmoothField_pairPoint hw)
  simp only [coulombField, ← hc, h]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp
    abel
  · simp only [Prod.snd_add, Prod.fst_add, smul_add, mul_add, add_smul]
    abel

end MonopoleFloer
