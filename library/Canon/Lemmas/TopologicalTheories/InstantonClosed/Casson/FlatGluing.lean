/-
Pure gauge forms of unit maps defined on open sets, in families.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.FromPrimitives
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# Local gauge transformations

Gauge transforms and curvatures depend only on germs, and a map to the unit quaternions defined
near a point agrees there with a gauge transformation.  So a unit map on an open set gives a flat
pure gauge form there, smooth in a parameter if the map is.

* `FarTopology.InstantonClosed.Casson.exists_gaugeGroup_eventuallyEq`: global gauge
  transformations from germs.
* `FarTopology.InstantonClosed.Casson.contMDiffOn_gaugeTransform_zero_family`: pure gauge forms in
  families.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative along a field of the frame depends only on the germ of the function. -/
theorem deriv_congr_germ (a : Fin 3) {f f' : M → ℍ[ℝ]} {x : M} (h : f =ᶠ[𝓝 x] f') :
    e.deriv a f x = e.deriv a f' x := by
  simp only [OrientedFrame.deriv, Manifold.frameDeriv]
  rw [h.mfderiv_eq]
  rfl

/-- A gauge transform depends on the germ of the transformation and the value of the form. -/
theorem gaugeTransform_congr_germ {g g' : M → ℍ[ℝ]} {A A' : Form M} {a : Fin 3} {x : M}
    (hg : g =ᶠ[𝓝 x] g') (hA : A a x = A' a x) :
    gaugeTransform e g A a x = gaugeTransform e g' A' a x := by
  simp only [gaugeTransform, deriv_congr_germ e a hg, hg.eq_of_nhds, hA]

/-- The curvature depends only on the germ of the form. -/
theorem starCurvature_congr_germ {A A' : Form M} {x : M} (h : ∀ b, A b =ᶠ[𝓝 x] A' b)
    (a : Fin 3) : starCurvature e A a x = starCurvature e A' a x := by
  simp only [starCurvature, deriv_congr_germ e _ (h _), fun b => (h b).eq_of_nhds]

section Local

variable [T2Space M] {U : Set M} {g : M → ℍ[ℝ]} {x : M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The values near a point of a map to the unit quaternions are not orthogonal to its value
there. -/
theorem eventually_inner_pos (hg : ContinuousAt g x) (hx : ‖g x‖ = 1) :
    ∀ᶠ y in 𝓝 x, 0 < ⟪g y, g x⟫ := by
  refine (hg.inner continuousAt_const).eventually (lt_mem_nhds ?_)
  simp [hx]

/-- A map to the unit quaternions which is smooth on an open set agrees near each of its points
with a gauge transformation. -/
theorem exists_gaugeGroup_eventuallyEq (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U) (hn : ∀ y ∈ U, ‖g y‖ = 1) (hx : x ∈ U) :
    ∃ k ∈ gaugeGroup M, k =ᶠ[𝓝 x] g := by
  have hga : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g y := fun y hy =>
    hg.contMDiffAt (hU.mem_nhds hy)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x).mem_iff.1
    (inter_mem (hU.mem_nhds hx) (eventually_inner_pos (hga x hx).continuousAt (hn x hx)))
  set f : M → ℍ[ℝ] := fun y => g x + χ y • (g y - g x) with hf
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f := fun y => by
    refine contMDiffAt_const.add ?_
    by_cases hy : y ∈ tsupport χ
    · exact χ.contMDiff.contMDiffAt.smul ((hga y (hχ hy).1).sub contMDiffAt_const)
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  have hfi : ∀ y, 0 < ⟪f y, g x⟫ := fun y => by
    have h1 : ⟪g x, g x⟫ = (1 : ℝ) := by simp [hn x hx]
    simp only [hf, inner_add_left, real_inner_smul_left, inner_sub_left, h1]
    by_cases hy : y ∈ tsupport χ
    · have hpos : 0 < ⟪g y, g x⟫ := (hχ hy).2
      rcases (χ.le_one (x := y)).lt_or_eq with h | h
      · nlinarith [mul_nonneg (χ.nonneg (x := y)) hpos.le]
      · rw [h]
        linarith
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hf0 : ∀ y, f y ≠ 0 := fun y h => by simpa [h] using hfi y
  refine ⟨fun y => ‖f y‖⁻¹ • f y, ⟨fun y => ?_, fun y => norm_smul_inv_norm (hf0 y)⟩, ?_⟩
  · exact ((((contDiffAt_norm ℝ (hf0 y)).comp_contMDiffAt (hfs y))).inv₀
      (norm_ne_zero_iff.2 (hf0 y))).smul (hfs y)
  · filter_upwards [χ.eventuallyEq_one, hU.mem_nhds hx] with y hy hyU
    simp [hf, hy, hn y hyU]

/-- The pure gauge form of a unit map defined on an open set is flat there. -/
theorem starCurvature_gaugeTransform_zero_of_mem (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U) (hn : ∀ y ∈ U, ‖g y‖ = 1) (hx : x ∈ U)
    (a : Fin 3) : starCurvature e (gaugeTransform e g 0) a x = 0 := by
  obtain ⟨k, hk, hkg⟩ := exists_gaugeGroup_eventuallyEq hU hg hn hx
  rw [starCurvature_congr_germ e (A' := gaugeTransform e k 0)
    (fun b => hkg.eventuallyEq_nhds.mono fun y hy => gaugeTransform_congr_germ e hy.symm rfl) a,
    starCurvature_gaugeTransform_zero e hk]
  rfl

/-- The pure gauge form of a unit map defined on an open set is imaginary there. -/
theorem re_gaugeTransform_zero_of_mem (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U) (hn : ∀ y ∈ U, ‖g y‖ = 1) (hx : x ∈ U)
    (a : Fin 3) : (gaugeTransform e g 0 a x).re = 0 := by
  obtain ⟨k, hk, hkg⟩ := exists_gaugeGroup_eventuallyEq hU hg hn hx
  rw [gaugeTransform_congr_germ e hkg.symm (rfl : (0 : Form M) a x = (0 : Form M) a x)]
  exact (isConnection_gaugeTransform e hk isConnection_trivial a).2 x

end Local

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [T2Space M]

/-- The pure gauge forms of a smooth family of unit maps are a smooth family. -/
theorem contMDiffOn_gaugeTransform_zero_family {V : Set (W × M)} (hV : IsOpen V)
    {g : W × M → ℍ[ℝ]} (hg : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g V)
    (hn : ∀ p ∈ V, ‖g p‖ = 1) (a : Fin 3) :
    ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : W × M => gaugeTransform e (fun y => g (p.1, y)) 0 a p.2) V := by
  intro p hp
  obtain ⟨G, hG, hGg⟩ := Gauge.exists_contMDiff_eventuallyEq hV
    (fun q hq => hg.contMDiffAt (hV.mem_nhds hq)) hp
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hd := SeibergWitten.contMDiff_frameDeriv_family e.isFrame a (F := fun t y => G (t, y)) hG
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
    ((L.contMDiff.comp hG).prodMk_space hd)) p).congr_of_eventuallyEq ?_
  filter_upwards [hGg.eventuallyEq_nhds, hV.mem_nhds hp] with q hq hqV
  have hsl : (fun y => G (q.1, y)) =ᶠ[𝓝 q.2] fun y => g (q.1, y) :=
    hq.comp_tendsto ((Continuous.prodMk continuous_const continuous_id).tendsto' q.2 q rfl)
  have hinv : (g q)⁻¹ = star (g q) := inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn q hqV]
    simp)
  show gaugeTransform e (fun y => g (q.1, y)) 0 a q.2 =
    L (G q) * Manifold.frameDeriv e.toFun a (fun y => G (q.1, y)) q.2
  simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add, hL, hq.eq_of_nhds]
  rw [show (g (q.1, q.2))⁻¹ = star (g q) from hinv, ← deriv_congr_germ e a hsl]
  rfl

end Family

end FarTopology.InstantonClosed.Casson
