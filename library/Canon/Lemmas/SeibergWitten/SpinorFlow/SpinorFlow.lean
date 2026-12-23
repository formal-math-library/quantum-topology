/-
The spectral flow between the extended Hessians at large spinors without zeros.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorTerm

/-!
# The flow between large spinors

A large spinor without zeros makes the extended Hessian of the Chern-Simons-Dirac functional
invertible.  The spectral flow between the extended Hessians at two of them is the difference of
their degrees.

## Main result

* `SeibergWitten.SpinorFlow.exists_forall_flow_eq`
-/

open Set MeasureTheory Manifold AffineMap MonopoleFloer
open scoped Manifold ContDiff Quaternion
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine (massTerm sliceTerm_eq_add)

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {D : SliceDatum} {c x y : MonopoleFloer.Field D.Slice}

/-- The spinor of a pair as a bounded operator. -/
theorem coeFn_zeroPart_sub_zeroPart (hc : D.perturbation = fun _ => c) (hx : IsSmoothField x)
    (f : Lp SpinorPair 2 (frameVolume D.frame)) :
    ⇑((D.zeroPart x - D.zeroPart (x.1, 0)) f) =ᵐ[frameVolume D.frame] fun p =>
      massTerm (x.2 p * imQ (direction D.isLocalFrameOn D.field p)) (f p) := by
  filter_upwards [SliceDatum.coeFn_zeroPart_sub hc hx (y := (x.1, 0)) ⟨hx.1, contMDiff_const⟩ f]
    with p h
  rw [h, _root_.sub_apply, sliceTerm_eq_add, sliceTerm_eq_add _ _ (x := (x.1, 0))]
  simp

/-- The bounded part at a multiple of the spinor. -/
theorem zeroPart_smul (hc : D.perturbation = fun _ => c) (hx : IsSmoothField x) (t : ℝ) :
    D.zeroPart (x.1, t • x.2) = t • (D.zeroPart x - D.zeroPart (x.1, 0)) + D.zeroPart (x.1, 0) := by
  have h0 : IsSmoothField (x.1, (0 : D.Slice → ℍ[ℝ])) := ⟨hx.1, contMDiff_const⟩
  have h1 : lineMap (x.1, (0 : D.Slice → ℍ[ℝ])) x t = (x.1, t • x.2) := by
    rw [lineMap_apply_module']
    refine Prod.ext ?_ ?_
    · simp
    · simp
  have h2 : IsSmoothField (x.1, t • x.2) :=
    ⟨hx.1, (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  have h3 := SliceDatum.zeroPart_lineMap hc h0 hx (t := t) (by rwa [h1])
  rwa [h1, lineMap_apply_module'] at h3

/-- The direction does not change the differences of the degrees. -/
theorem spinorDegree_mul {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (e : InstantonFloer.Closed.OrientedFrame o) {f n : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hf0 : ∀ y, f y ≠ 0)
    (hn : n ∈ InstantonFloer.Closed.gaugeGroup M) :
    spinorDegree e (fun y => f y * n y) =
      spinorDegree e f + InstantonFloer.Closed.gaugeDegree e n := by
  rw [spinorDegree, spinorDegree,
    ← gaugeDegree_mul e (FurtherTheory.EmptyLink.inv_norm_smul_mem_gaugeGroup hf hf0) hn]
  congr 1
  funext y
  simp [hn.2 y]

/-- The direction of the vector field is a function with values in the unit quaternions. -/
theorem imQ_direction_mem_gaugeGroup (D : SliceDatum) :
    (fun p => imQ (direction D.isLocalFrameOn D.field p)) ∈
      InstantonFloer.Closed.gaugeGroup D.Slice := by
  have hd := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  refine ⟨imQCLM.contMDiff.comp hd, fun p => ?_⟩
  have h := direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (D.field_ne_zero p)
  have h1 : Quaternion.normSq (imQ (direction D.isLocalFrameOn D.field p)) = 1 := by
    simpa [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK] using h
  rwa [Quaternion.normSq_eq_norm_mul_self, ← sq, pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero] at h1

/-- **The flow between the extended Hessians at large spinors** without zeros is the difference of
their degrees. -/
theorem exists_forall_flow_eq (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
    (e : InstantonFloer.Closed.OrientedFrame o) (he : e.toFun = D.frame)
    {c : MonopoleFloer.Field D.Slice} (hq : D.perturbation = fun _ => c)
    {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hx0 : ∀ p, x.2 p ≠ 0) (hy0 : ∀ p, y.2 p ≠ 0) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ t' ≥ t₀, (D.flow (x.1, t • x.2) (y.1, t' • y.2) : ℝ) =
      spinorDegree e x.2 - spinorDegree e y.2 := by
  have hn := imQ_direction_mem_gaugeGroup D
  have h0 (p : D.Slice) : imQ (direction D.isLocalFrameOn D.field p) ≠ 0 := fun h => by
    simpa [h] using hn.2 p
  have hm {f : D.Slice → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => f p * imQ (direction D.isLocalFrameOn D.field p) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hn.1
  rw [← add_sub_add_right_eq_sub _ _ (InstantonFloer.Closed.gaugeDegree e _),
    ← spinorDegree_mul _ hx.2 hx0 hn, ← spinorDegree_mul _ hy.2 hy0 hn]
  obtain ⟨E, hE, hpos⟩ := e
  subst he
  obtain ⟨t₀, h⟩ := exists_forall_boundedFlow_eq_spinorDegree ⟨_, hE, hpos⟩ (hm hx.2) (hm hy.2)
    (fun p => mul_ne_zero (hx0 p) (h0 p)) (fun p => mul_ne_zero (hy0 p) (h0 p))
      (coeFn_zeroPart_sub_zeroPart hq hx) (coeFn_zeroPart_sub_zeroPart hq hy)
        (max ‖D.zeroPart (x.1, 0)‖ ‖D.zeroPart (y.1, 0)‖)
  have hx' : IsSmoothField (x.1, (0 : D.Slice → ℍ[ℝ])) := ⟨hx.1, contMDiff_const⟩
  have hy' : IsSmoothField (y.1, (0 : D.Slice → ℍ[ℝ])) := ⟨hy.1, contMDiff_const⟩
  refine ⟨t₀, fun t ht t' ht' => ?_⟩
  rw [SliceDatum.flow, zeroPart_smul hq hx, zeroPart_smul hq hy]
  exact h t ht t' ht' _ (SliceDatum.zeroPart_mem_symmOps hx') _
    (SliceDatum.zeroPart_mem_symmOps hy') (le_max_left _ _) (le_max_right _ _)

end SeibergWitten.SpinorFlow
