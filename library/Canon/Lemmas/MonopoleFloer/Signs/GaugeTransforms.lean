/-
Gauge transforms of trajectories and the operators along them.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedFramings

/-!
# Gauge transforms of trajectories and the operators along them

A gauge transform of a trajectory has the same moduli space.  The extended Hessians, their
deformations to complex linear operators and the operators along paths are gauge equivariant, so
gauge transformations carry the framings that orient critical points.

## Main results

* `MonopoleFloer.HasDimensionWithin.gauge`: the dimension of the moduli space.
* `MonopoleFloer.extendedHessian_gauge`, `MonopoleFloer.deformedHessian_gauge`,
  `MonopoleFloer.pathOperator_gauge`: the operators.
* `MonopoleFloer.isFraming_endOperator_gauge`: framings of critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul spinorSMul_add spinorSMul_smul contMDiff_direction
  direction_sq_add_sq_add_sq spinorSMul_spinorSMul norm_spinorSMul)

noncomputable section

namespace MonopoleFloer

/-- The gauge transformation `1` fixes every configuration. -/
theorem BlownUp.gauge_one {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (c : BlownUp Y) :
    c.gauge (e := e) he u (fun _ => 1) = c :=
  have h := gaugeField_one (he := he) (u := u) (c.form, c.spinor)
  BlownUp.ext (congrArg Prod.fst h) rfl (congrArg Prod.snd h)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)

section Trajectories

variable {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)

include hu hu0 hq hγ hg

/-- **The dimension of the moduli space** is the same at gauge transforms of a trajectory. -/
theorem HasDimensionWithin.gauge {T : Set (ℝ → Tangent Y)}
    (hT : ∀ h : Y → ℂ, ∀ v ∈ T, (fun t => turnTangent he u h (v t)) ∈ T) {n : ℕ}
    (h : HasDimensionWithin he u q T γ n) :
    HasDimensionWithin he u q T (fun t => (γ t).gauge (e := e) he u g) n := by
  obtain ⟨v, hv, huniq⟩ := h
  have h0 (g : Y → ℂ) : turnTangent he u g 0 = 0 :=
    Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  let L : Tangent Y →ₗ[ℝ] Tangent Y :=
    { toFun := turnTangent he u g
      map_add' := turnTangent_add
      map_smul' := fun c v => Prod.ext rfl
        (Prod.ext rfl (funext fun y => spinorSMul_smul _ _ _ _)) }
  refine ⟨fun i t => turnTangent he u g (v i t), fun i => ⟨hT g _ (hv i).1, (hv i).2.1.gauge hu hu0
    hg hγ, funext fun t => ?_⟩, fun w hw hw1 hw2 => ?_⟩
  · rw [linearisedFlow_gauge hu hu0 hq hg (hγ.2.1 t).1 ((hv i).2.1.1.2 t).1, (hv i).2.2]
    exact h0 g
  have hγ' := hγ.gauge hu hu0 hq hg
  have hw1' := hw1.gauge hu hu0 (inv_mem_gaugeGroup hg) hγ'
  have hw2' : linearisedFlow he u q γ (fun t => turnTangent he u (fun y => (g y)⁻¹) (w t)) = 0 := by
    funext t
    have h1 := linearisedFlow_gauge (γ := fun t => (γ t).gauge (e := e) he u g) hu hu0 hq
      (inv_mem_gaugeGroup hg) (hγ'.2.1 t).1 (hw1.1.2 t).1
    simp only [gauge_inv_gauge hu0 hg] at h1
    rw [h1, hw2]
    exact h0 _
  simp only [gauge_inv_gauge hu0 hg] at hw1'
  refine (existsUnique_congr fun x => exists_congr fun f => and_congr_right fun _ =>
    forall_congr' fun t => ?_).1 (huniq _ (hT _ _ hw) hw1' hw2')
  have h2 : turnTangent he u g (∑ i, x i • v i t + gaugeDirection (e := e) he u (γ t) f) =
      ∑ i, x i • turnTangent he u g (v i t) +
        gaugeDirection (e := e) he u ((γ t).gauge (e := e) he u g) f := by
    rw [turnTangent_add, turnTangent_gaugeDirection hu0]
    exact congrArg (· + _) ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _))
  rw [← h2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, turnTangent_inv hu0 hg]
  · rw [h]
    simpa only [inv_inv] using turnTangent_inv hu0 (inv_mem_gaugeGroup hg) _

end Trajectories

variable (c : BlownUp Y)

include hu0

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Complex multiplications commute. -/
private theorem spinorSMul_comm (z w : ℂ) (y : Y) (ψ : ℍ[ℝ]) :
    spinorSMul (direction he u y) z (spinorSMul (direction he u y) w ψ) =
      spinorSMul (direction he u y) w (spinorSMul (direction he u y) z ψ) := by
  have h := direction_sq_add_sq_add_sq he u (hu0 y)
  rw [spinorSMul_spinorSMul h, spinorSMul_spinorSMul h, mul_comm]

include hg

omit [T2Space Y] [CompactSpace Y] in
/-- The variation held by a turned pair. -/
theorem toTangent_turn (x : Field Y) :
    toTangent e (c.gauge (e := e) he u g) (turnField he u g x) =
      turnTangent he u g (toTangent e c x) := by
  have h1 : ∫ y, ⟪(c.gauge (e := e) he u g).spinor y, (turnField he u g x).2 y⟫ ∂frameVolume e =
      ∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun y =>
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _ _)
  simp only [toTangent, h1, turnTangent]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp only [sub_eq_add_neg, spinorSMul_add, ← neg_smul, spinorSMul_smul]
  rfl

omit [T2Space Y] [CompactSpace Y] in
/-- The gauge fixing of a turned pair. -/
theorem gaugeFixing_turn (x : Field Y) :
    gaugeFixing he u (c.gauge (e := e) he u g) (turnField he u g x) = gaugeFixing he u c x := by
  have h1 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I ((c.gauge (e := e) he u g).spinor y),
      (turnField he u g x).2 y⟫ =
        ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), x.2 y⟫ :=
    (congrArg (fun ψ => ⟪ψ, (turnField he u g x).2 y⟫) (spinorSMul_comm hu0 _ _ y _)).trans
      (inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _ _)
  have h2 (y : Y) : ‖(c.gauge (e := e) he u g).spinor y‖ = ‖c.spinor y‖ :=
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _
  funext y
  simp only [gaugeFixing, h1, h2]
  rfl

include hu hq

/-- **The extended Hessian is gauge equivariant.** -/
theorem extendedHessian_gauge {c : BlownUp Y} (hc : IsConfiguration e c) {x : Extended Y}
    (hx : IsSmoothField x.2) :
    extendedHessian he u q (c.gauge (e := e) he u g) (x.1, turnField he u g x.2) =
      ((extendedHessian he u q c x).1, turnField he u g (extendedHessian he u q c x).2) := by
  have hv := isTangent_toTangent he hc hx
  simp only [extendedHessian, toTangent_turn hu0 hg, gaugeFixing_turn hu0 hg,
    hessian_gauge hu hu0 hq hg hc.1 hv.1, ← turnTangent_gaugeDirection hu0, ← turnTangent_add,
    blownGradient_gauge hu hu0 hq hg hc.1]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp only [turnTangent, turnField, spinorSMul_add, spinorSMul_smul]
  rfl

/-- The operators deformed to complex linear ones are gauge equivariant. -/
theorem deformedHessian_gauge {c : BlownUp Y} (hc : IsConfiguration e c) {x : Extended Y}
    (hx : IsSmoothExtended x) (s : ℝ) :
    deformedHessian he u q s (c.gauge (e := e) he u g) (x.1, turnField he u g x.2) =
      ((deformedHessian he u q s c x).1, turnField he u g (deformedHessian he u q s c x).2) := by
  have h1 (x : Extended Y) : extendedI he u (x.1, turnField he u g x.2) =
      ((extendedI he u x).1, turnField he u g (extendedI he u x).2) :=
    Prod.ext rfl (Prod.ext rfl (funext fun y => spinorSMul_comm hu0 _ _ y _))
  have h2 : IsSmoothField (extendedI he u x).2 := by
    refine ⟨contMDiff_pi_space.2 fun k => ?_, contMDiff_spinorSMul
      (contMDiff_direction he u hu hu0) contMDiff_const hx.2.2⟩
    have h3 := contMDiff_pi_space.1 hx.2.1
    fin_cases k
    · exact contMDiff_const.mul hx.1
    · exact h3 2
    · exact (h3 1).neg
  let L : Extended Y →ₗ[ℝ] Extended Y :=
    { toFun := fun x => (x.1, turnField he u g x.2)
      map_add' := fun x y => Prod.ext rfl (Prod.ext rfl (funext fun _ => spinorSMul_add _ _ _ _))
      map_smul' := fun c x => Prod.ext rfl
        (Prod.ext rfl (funext fun _ => spinorSMul_smul _ _ _ _)) }
  have key (A B C : Extended Y) : (1 - s / 2) • L A - (s / 2) • L B + s • L C =
      L ((1 - s / 2) • A - (s / 2) • B + s • C) := by
    rw [map_add, map_sub, map_smul, map_smul, map_smul]
  simp only [deformedHessian, h1, extendedHessian_gauge hu hu0 hq hg hc hx.2,
    extendedHessian_gauge hu hu0 hq hg hc h2]
  exact key _ _ _

/-- **The operators along paths are gauge equivariant.** -/
theorem pathOperator_gauge {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e (γ t)) (s : ℝ → ℝ)
    {v : ExtendedPath Y}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (v p.1).1 p.2)
    (hv' : IsSmoothFamily fun t => (v t).2) :
    pathOperator he u q (fun t => (γ t).gauge (e := e) he u g) s (gaugePath (e := e) he u g v) =
      gaugePath (e := e) he u g (pathOperator he u q γ s v) := by
  funext t
  have h1 := deformedHessian_gauge hu hu0 hq hg (hγ t) (x := v t)
    ⟨hv.comp (contMDiff_const.prodMk contMDiff_id), isSmoothField_slice hv' t⟩ (s t)
  have h2 : deformedHessian he u q (s t) ((γ t).gauge (e := e) he u g)
      (gaugePath (e := e) he u g v t) = _ := h1
  rw [pathOperator, h2]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  have h3 : (extendedTimeDeriv (gaugePath (e := e) he u g v) t).2.2 y =
      spinorSMul (direction he u y) (g y) ((extendedTimeDeriv v t).2.2 y) := by
    have h3 := (contDiff_of_isSmoothFamily hv' y).2.differentiable (by simp) t
    simp only [extendedTimeDeriv, gaugePath, spinorSMul]
    exact (h3.hasDerivAt.mul_const _).deriv
  exact (congrArg (· + spinorSMul (direction he u y) (g y)
    ((deformedHessian he u q (s t) (γ t) (v t)).2.2 y)) h3).trans (spinorSMul_add _ _ _ _).symm

/-- **Gauge transformations carry the framings** that orient a critical point to such framings. -/
theorem isFraming_endOperator_gauge {c : BlownUp Y} (hc : IsConfiguration e c)
    {b : SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y)}
    (hb : b.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y)) :
    (b.transport (gaugePath (e := e) he u g) (gaugePath (e := e) he u fun y => (g y)⁻¹)).IsFraming
      (endOperator he u q (c.gauge (e := e) he u g)) (weightedPaths Y) (weightedPaths Y)
        (evalForms Y) := by
  obtain ⟨φ, h1, -⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  refine isFraming_gaugePath_of_iff (contMDiff_direction he u hu hu0) hu0 hg (fun v w => ?_) hb
  rw [endOperator, pathOperator_gauge hu hu0 hq hg (fun _ => hc) _ v.2.1 v.2.2.1, ← h1]
  exact φ.injective.eq_iff

end MonopoleFloer
