/-
Solutions for moving perturbations in another gauge, and read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.MonopoleFloer.Opposite.Trajectory
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Admissible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular
import Canon.Lemmas.SeibergWitten.Conjugate.Pointwise
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Solutions for moving perturbations read backwards

If the time runs backwards and the frame is the opposite one, then a solution of the Seiberg-Witten
equations for a moving perturbation stays a solution, for the perturbation read backwards. The
linearised equations change their sign. So isolated solutions stay isolated, and the clocks show the
same time. The same is true for gauge transformations of the three-manifold.

## Main definitions

* `SeibergWitten.VortexSurface.reverseField`, `SeibergWitten.VortexSurface.reversePair`: paths of
  pairs and variations read backwards, in the opposite frame.

## Main results

* `SeibergWitten.VortexSurface.timeDeriv_reverseField`: solutions.
* `SeibergWitten.VortexSurface.HasMonopoleEnds.reverse`: their perturbations.
* `SeibergWitten.VortexSurface.IsRigidWith.reverse`,
  `SeibergWitten.VortexSurface.IsRigidWith.gaugeField`: isolated solutions.
* `SeibergWitten.VortexSurface.HasColumns.reverse`: columns of the linearised equations.
* `SeibergWitten.VortexSurface.curvatureMean_reverseField`,
  `SeibergWitten.VortexSurface.curvatureMean_gaugeField`: clocks.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The path of pairs read backwards, in the opposite frame. -/
def reverseField {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) : MonopoleFloer.Field Y :=
  oppositeField (z (-t))

/-- The values of variations on the product with the line, read in the opposite frame and at the
opposite time. -/
def flipPair : SpinorPair ≃ₗᵢ[ℝ] SpinorPair :=
  LinearIsometryEquiv.withLpProdCongr 2 (.neg ℝ) (.refl ℝ ℍ[ℝ])

/-- The variation on the product with the line read backwards, in the opposite frame. -/
def reversePair {Y : Type*} (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  flipPair (V (-t) y)

/-- Reading a variation backwards twice changes nothing. -/
theorem reversePair_reversePair {Y : Type*} (V : ℝ → Y → SpinorPair) :
    reversePair (reversePair V) = V := by
  funext t y
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> simp [reversePair, flipPair]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {m : ℕ}
  {W W' : Fin m → ℝ → Y → SpinorPair} {x y : MonopoleFloer.Field Y}
  {z z' : ℝ → MonopoleFloer.Field Y}

/-- Isolated solutions with equivalent linearised equations. -/
private theorem IsRigidWith.of_forall [MeasurableSpace Y] [BorelSpace Y] (hz : IsRigidWith he u W z)
    (h : ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → ∃ V : ℝ → Y → SpinorPair,
      IsTestField univ V ∧ pathMean e' U = pathMean e V ∧ (∀ s,
        pathMean e' (pathHessian he' u' s (fun t y => imQ ((z' t).1 y)) (fun t => (z' t).2) U) =
          pathMean e (pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V)) ∧
      ∀ i, ∫ p : ℝ × Y, ⟪W' i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e')) =
        ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) :
    IsRigidWith he' u' W' z' where
  exists_adjoint_le := by
    obtain ⟨K, hK⟩ := hz.exists_adjoint_le
    refine ⟨K, fun U hU => ?_⟩
    obtain ⟨V, hV, h1, h2, -⟩ := h U hU
    rw [h1, h2]
    exact hK V hV
  exists_le := by
    obtain ⟨K, hK⟩ := hz.exists_le
    refine ⟨K, fun U hU => ?_⟩
    obtain ⟨V, hV, h1, h2, h3⟩ := h U hU
    rw [h1, h2, funext h3]
    exact hK V hV

section Gauge

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)

include hu hu0 hg

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Isolated solutions in another gauge.** -/
theorem IsRigidWith.gaugeField (hW : ∀ i t y, (W i t y).snd = 0) (hz : IsRigidWith he u W z) :
    IsRigidWith he u W fun t => MonopoleFloer.gaugeField he u g (z t) := by
  obtain ⟨T, hT, hT', hT''⟩ := exists_temporalEquiv (he := he) (θ := fun _ _ => 0)
    (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2)
    (z := fun t => MonopoleFloer.gaugeField he u g (z t)) hu hu0 contMDiff_const
    (fun t y => by simp [imQ]) hg fun t => congrArg _ (gaugeField_imPart_imQ (z t)).symm
  have h1 (V : ℝ → Y → SpinorPair) : pathMean e (T V) = pathMean e V := by
    simp only [pathMean, (hT _ _ _).1]
  refine hz.of_forall fun U hU => ?_
  obtain ⟨V, rfl⟩ := T.surjective U
  have hV : IsTestField univ V := by simpa using (hT' univ _ hU).2
  refine ⟨V, hV, h1 V, fun s => (congrArg (pathMean e) (hT'' s univ V hV)).trans (h1 _),
    fun i => integral_congr_ae (.of_forall fun p => ?_)⟩
  have h2 : (W i p.1 p.2).ofLp.2 = 0 := hW i p.1 p.2
  have h3 : (T V p.1 p.2).ofLp.1 = (V p.1 p.2).ofLp.1 := (hT _ _ _).2
  simp only [WithLp.prod_inner_apply, h2, h3, inner_zero_left]

/-- **Clocks in another gauge.** -/
theorem curvatureMean_gaugeField [CompactSpace Y] (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ)
    (hz : IsSmoothFamily z) :
    curvatureMean he u b η (fun t => MonopoleFloer.gaugeField he u g (z t)) =
      curvatureMean he u b η z := by
  have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    rw [dotProduct, Fin.sum_univ_three, ← direction_sq_add_sq_add_sq he u (hu0 y)]
    ring
  simp only [curvatureMean, LargeField.starCurvature_gaugeField
    (contMDiff_direction he u hu hu0) hn hg (isSmoothField_slice hz _)]

end Gauge

variable (h : AreOpposite e e' u u' 0 0)
include h

omit [IsManifold (𝓡 3) ∞ Y] in
/-- One-forms have the same components for opposite perturbations. -/
theorem areOpposite_form (w : Y → Fin 3 → ℝ) :
    AreOpposite e e' u u' (fun _ => (w, 0)) fun _ => (w, 0) :=
  ⟨h.frame, h.field, fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Limits of paths read backwards. -/
theorem tendsToField_reverseField {l l' : Filter ℝ} (hl : Tendsto Neg.neg l' l)
    (hz : TendsToField e l z x) : TendsToField e' l' (reverseField z) (oppositeField x) := by
  refine ⟨fun w ε hε => ?_, h.tendsSmoothly hl hz.2⟩
  filter_upwards [h.tendsSmoothly hl hz.1 w ε hε] with t ht y
  show ‖iteratedFrameDeriv e' w (-(z (-t)).1) y - iteratedFrameDeriv e' w (-x.1) y‖ < ε
  rw [iteratedFrameDeriv_neg, iteratedFrameDeriv_neg, Pi.neg_apply, Pi.neg_apply, ← neg_sub',
    norm_neg]
  exact ht y

omit h in
/-- The flow runs backwards. -/
theorem timeDeriv_reverseField {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : AreOpposite e e' u u' q q') {t : ℝ}
    (ht : timeDeriv 1 z (-t) = -gradient he u q (z (-t))) :
    timeDeriv 1 (reverseField z) t = -gradient he' u' q' (reverseField z t) := by
  have h1 : timeDeriv 1 (reverseField z) t = oppositeField (timeDeriv 1 (fun s => z (-s)) t) :=
    congrFun (timeDeriv_turnPath 1 fun s => z (-s)) t
  rw [h1, timeDeriv_comp_neg, ht, neg_neg, reverseField, h.gradient he he', neg_neg]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of functions read backwards, in the opposite frame. -/
theorem pathDeriv_neg_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → Y → W)
    (t : ℝ) (y : Y) (a : ℍ[ℝ]) :
    pathDeriv e' (fun t y => f (-t) y) t y a = -pathDeriv e f (-t) y a := by
  simp only [pathDeriv, h.frameDeriv, smul_neg, neg_add_rev]
  rw [deriv_comp_neg fun s => f s y]
  module

/-- The terms of order zero in the opposite frame. -/
theorem sliceTerm_flipPair (y : Y) (v : SpinorPair) :
    sliceTerm u' 0 he' y (flipPair v) = -flipPair (sliceTerm u 0 he y v) := by
  have h1 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (v : SpinorPair) : sliceTerm u 0 he y v =
        tripleValue (linearizationSymbol he u y 0 0 (valueTriple v, 0)) := by
    simp [sliceTerm]
    rfl
  have h2 (i j k : Fin 3) := h.structureFunction he he' i j k y
  obtain ⟨φ, b, f, h3, h4⟩ : ∃ φ b f, valueTriple v = (φ, b, f) ∧
      valueTriple (flipPair v) = (φ, -b, -f) := by
    refine ⟨_, _, _, rfl, Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)⟩
    fin_cases k <;> exact mul_neg _ _
  have h5 (ψ : ℍ[ℝ]) : dirac he' u' y 0 ψ 0 = -dirac he u y 0 ψ 0 := by
    have h3 (i : Fin 3) := h.spinorDeriv he he' y 0 ψ 0 i
    simp only [neg_zero] at h3
    simp only [dirac, h3, clifford, mul_neg, Finset.sum_neg_distrib]
  have h6 : linearizationSymbol he' u' y 0 0 ((φ, -b, -f), 0) =
      (-(linearizationSymbol he u y 0 0 ((φ, b, f), 0)).1,
        (linearizationSymbol he u y 0 0 ((φ, b, f), 0)).2) := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · have h7 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (y : Y) → TangentSpace (𝓡 3) y) (b : Fin 3 → ℝ) (f : ℝ) :
          linearizationSpinor he u y 0 0 φ b f 0 = dirac he u y 0 φ 0 := by
        simp [linearizationSpinor, spinorSMul, clifford]
      exact (h7 he' u' _ _).trans ((h5 φ).trans (congrArg Neg.neg (h7 he u b f).symm))
    · simp [linearizationSymbol, linearizationForm, h2, h.direction he he']
    · simp [linearizationSymbol, linearizationFunction, h2, h.direction he he', frameDivergence]
  rw [h1, h1, h3, h4, h6]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · exact (neg_neg _).symm
  · exact smul_neg _ _

/-- **The linearised equations** read backwards, in the opposite frame. -/
theorem pathHessian_reversePair {s : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) (t : ℝ)
    (y : Y) :
    pathHessian he' u' s (fun t y => -A (-t) y) (fun t => φ (-t)) (reversePair V) t y =
      -flipPair (pathHessian he u s A φ V (-t) y) := by
  have h1 (a : ℍ[ℝ]) : pathDeriv e' (reversePair V) t y a = -flipPair (pathDeriv e V (-t) y a) := by
    have h2 := pathDeriv_comp (e := e) (t := -t) (y := y) (hV.mdifferentiableAt (by simp))
      flipPair.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt a
    rw [ContinuousLinearMap.fderiv] at h2
    exact (pathDeriv_neg_time h (fun t y => flipPair (V t y)) t y a).trans (congrArg Neg.neg h2)
  have h2 (c : ℍ[ℝ]) (v : SpinorPair) :
      pathSymbol s c (-flipPair v) = -flipPair (pathSymbol s c v) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp [pathSymbol, flipPair]
    · simp [pathSymbol, flipPair]
  have h3 (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (v : SpinorPair) :
      fieldTerm s n (-a) φ (flipPair v) = -flipPair (fieldTerm s n a φ v) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp [fieldTerm, massTerm_apply, flipPair]
    · have h4 : (-a).im - (s * (-a).re : ℝ) = -(a.im - (s * a.re : ℝ)) := by
        ext <;> simp
      simp only [fieldTerm, massTerm_apply, flipPair, h4]
      generalize a.im - (s * a.re : ℝ) = q
      simp [add_comm]
  simp only [pathHessian, h1, h2, reversePair, sliceTerm_flipPair h (he := he), h3,
    h.direction he he', map_add, map_sum, neg_add, Finset.sum_neg_distrib]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Perturbations that move for a while, read backwards. -/
theorem HasMonopoleEnds.reverse [CompactSpace Y] [T2Space Y] (hw : HasMonopoleEnds he u w x y) :
    HasMonopoleEnds he' u' (fun t => w (-t)) (oppositeField y) (oppositeField x) := by
  obtain ⟨h1, S, w₀, w₁, h2, h3, h4⟩ := hw
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h5 {v : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y} (hv : IsTame he u (fun _ => (v, 0)) ∧
      FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (v, 0)) x ∧
      MonopoleFloer.IsNondegenerate he u (fun _ => (v, 0)) (blowUp e x)) :
      IsTame he' u' (fun _ => (v, 0)) ∧
        FurtherProofs.MonopoleKnot.IsMonopole he' u' (fun _ => (v, 0)) (oppositeField x) ∧
        MonopoleFloer.IsNondegenerate he' u' (fun _ => (v, 0)) (blowUp e' (oppositeField x)) := by
    have h6 := areOpposite_form h v
    refine ⟨h6.isTame he he' hv.1, ⟨⟨⟨hv.2.1.smooth.1.neg, hv.2.1.smooth.2⟩, ?_⟩,
      hv.2.1.spinor_ne_zero⟩, ?_⟩
    · rw [h6.gradient he he', hv.2.1.gradient_eq_zero]
      exact Prod.ext (by simp [oppositeField]) (by simp [oppositeField])
    · have h7 : blowUp e' (oppositeField x) = oppositePoint (blowUp e x) := by
        simp only [blowUp, h.frameVolume he]
        rfl
      rw [h7]
      exact h6.isNondegenerate he he' hv.2.2
  refine ⟨h1.comp h0, S, w₁, w₀, fun t ht => h3 _ (by linarith), fun t ht => h2 _ (by linarith), ?_⟩
  rintro p (rfl | rfl)
  · exact h5 (h4 _ (.inr rfl))
  · exact h5 (h4 _ (.inl rfl))

include he in
/-- Means over the product with the line do not change if the time runs backwards. -/
private theorem integral_neg_time [CompactSpace Y] (f : ℝ × Y → ℝ) :
    ∫ p, f (-p.1, p.2) ∂(volume.prod (frameVolume e')) =
      ∫ p, f p ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : MeasurePreserving ((MeasurableEquiv.neg ℝ).prodCongr (.refl Y))
      (volume.prod (frameVolume e)) (volume.prod (frameVolume e)) :=
    (Measure.measurePreserving_neg volume).prod (.id _)
  rw [h.frameVolume he]
  exact h1.integral_comp' f

omit h [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Test fields read backwards. -/
theorem IsTestField.reversePair {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ (reversePair V) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp (hV.1.comp h0),
    (hV.2.1.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr (.refl Y))).comp_left
      (map_zero flipPair), subset_univ _⟩

include he in
/-- Reading a variation backwards does not change its mean square. -/
theorem pathMean_reversePair [CompactSpace Y] (V : ℝ → Y → SpinorPair) :
    pathMean e' (reversePair V) = pathMean e V := by
  simp only [pathMean, reversePair, flipPair.norm_map]
  exact congrArg _ (integral_neg_time (he := he) h fun p => ‖V p.1 p.2‖ ^ 2)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equations at a path read backwards. -/
theorem pathHessian_reverseField {s : ℝ} {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    pathHessian he' u' s (fun t y => imQ ((reverseField z t).1 y)) (fun t => (reverseField z t).2)
      (reversePair V) = fun t y => -reversePair (pathHessian he u s (fun t y => imQ ((z t).1 y))
        (fun t => (z t).2) V) t y := by
  have h3 : (fun t y => imQ ((reverseField z t).1 y)) = fun t y => -imQ ((z (-t)).1 y) :=
    funext fun t => funext fun y => imQ_neg ((z (-t)).1 y)
  rw [h3]
  exact funext₂ fun t y => pathHessian_reversePair h (he := he) (he' := he') (s := s)
    (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2) hV.1 t y

/-- **Isolated solutions** read backwards. -/
theorem IsRigidWith.reverse [CompactSpace Y] (hz : IsRigidWith he u W z) :
    IsRigidWith he' u' (fun i => reversePair (W i)) (reverseField z) := by
  refine hz.of_forall fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ : ∃ V, IsTestField univ V ∧ reversePair V = U :=
    ⟨_, hU.reversePair, reversePair_reversePair U⟩
  refine ⟨V, hV, pathMean_reversePair (he := he) h V, fun s => ?_, fun i => ?_⟩
  · rw [pathHessian_reverseField (he := he) h hV, ← pathMean_reversePair (he := he) h]
    simp only [pathMean, norm_neg]
  · have h3 (p : ℝ × Y) : ⟪reversePair (W i) p.1 p.2, reversePair V p.1 p.2⟫ =
        ⟪W i (-p.1) p.2, V (-p.1) p.2⟫ := flipPair.inner_map_map _ _
    rw [integral_congr_ae (.of_forall h3)]
    exact integral_neg_time (he := he) h fun p => ⟪W i p.1 p.2, V p.1 p.2⟫

/-- **Columns** read backwards. -/
theorem HasColumns.reverse [CompactSpace Y]
    (hz : HasColumns he u m (fun t y => imQ ((z t).1 y)) fun t => (z t).2) :
    HasColumns he' u' m (fun t y => imQ ((reverseField z t).1 y))
      fun t => (reverseField z t).2 := by
  obtain ⟨G, K, hG, hK⟩ := hz
  have hG' (i) : IsTestField univ (-G i) :=
    have h0 : IsTestField univ (G i) := hG i
    ⟨h0.1.neg, h0.2.1.comp_left (g := fun v => -v) neg_zero, subset_univ _⟩
  have h0 {Z X : ℝ → Y → SpinorPair} (hZ : ∀ t y, ‖Z t y‖ = ‖X (-t) y‖) :
      pathMean e' Z = pathMean e X := by
    rw [← pathMean_reversePair (he := he) h X]
    simp only [pathMean, hZ, reversePair, flipPair.norm_map]
  refine ⟨fun i => reversePair (-G i), K, fun i => IsTestField.reversePair (hG' i),
    fun U hU c => ?_⟩
  have hV := IsTestField.reversePair hU
  obtain ⟨V, rfl⟩ : ∃ V, U = reversePair V := ⟨_, (reversePair_reversePair U).symm⟩
  rw [reversePair_reversePair] at hV
  rw [pathMean_reversePair (he := he) h V]
  refine (hK V hV c).trans_eq (congrArg (K * ·) (h0 fun t y => ?_).symm)
  have h3 : (fun t y => imQ ((reverseField z t).1 y)) = fun t y => -imQ ((z (-t)).1 y) :=
    funext fun t => funext fun y => imQ_neg ((z (-t)).1 y)
  have h4 := pathHessian_reversePair h (he := he) (he' := he') (s := -1)
    (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2) hV.1 t y
  rw [h3]
  refine (congrArg norm (congrArg (· + _) h4)).trans ?_
  simp only [reversePair, Pi.neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib, ← map_smul,
    ← map_sum, ← neg_add, ← map_add, norm_neg, flipPair.norm_map]

/-- **Clocks** read backwards. -/
theorem curvatureMean_reverseField (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) :
    curvatureMean he' u' (fun t => b (-t)) η (reverseField z) = curvatureMean he u b η z := by
  have h1 (t : ℝ) : starCurvature he' u' (reverseField z t).1 = starCurvature he u (z (-t)).1 :=
    h.starCurvature he he' _
  simp only [curvatureMean, h1, h.frameVolume he]
  exact integral_neg_eq_self (fun t => b t * ∫ y, η y ⬝ᵥ starCurvature he u (z t).1 y
    ∂frameVolume e) volume

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivative of a clock read backwards. -/
theorem reversePair_clockField (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) :
    reversePair (clockField he b η) = clockField he' (fun t => b (-t)) η := by
  have h1 (y : Y) : (fun k => frameCurl he' (fun i y => η y i) k y) =
      -fun k => frameCurl he (fun i y => η y i) k y := by
    funext k
    simp only [frameCurl, h.frameDeriv, h.structureFunction he he', Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    ring
  funext t y
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
  simp only [clockField, h1, imQ_neg, smul_neg]
  rfl

end SeibergWitten.VortexSurface
