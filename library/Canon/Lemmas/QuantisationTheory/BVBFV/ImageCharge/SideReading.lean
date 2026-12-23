/-
A form of a glued manifold read on one side of its seam.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashPair

/-!
# One side of the seam

In collar coordinates of a piece at the seam a form of the glued manifold is, near the seam on the
side of the piece, the pull-back by the seam point and the height of the collar form of its
pull-back to the piece.

## Main definitions

* `QuantisationTheory.BVBFV.sideCoordinates`: the seam point and the height on one side.

## Main results

* `QuantisationTheory.BVBFV.pullback_collarForm`: the form on this side.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {Q P : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S]

/-- The coordinates of the seam point and the height times `c`. -/
def sideCoordinates (s₀ : S) (p : P.M → S) (t : P.M → ℝ) (c : ℝ) (y : P.M) :
    SeamVector n × (Unit → ℝ) :=
  (extChartAt (𝓡 n) s₀ (p y), fun _ => c * t y)

variable [IsManifold (𝓡 n) ∞ S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S}
  {t : P.M → ℝ} {δ : ℝ} {s₀ : S}

/-- They are smooth in the collar over the chart. -/
theorem contMDiffAt_sideCoordinates (hC : IsSeamCollar (k := n) seam V B p t δ) (c : ℝ) {y : P.M}
    (hy : y ∈ V) (hs : p y ∈ (extChartAt (𝓡 n) s₀).source) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ)) ∞ (sideCoordinates s₀ p t c) y :=
  ((contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)).comp y
    (hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy))).prodMk_space
      (contMDiffAt_pi_space.2 fun _ =>
        ((contDiff_const.mul contDiff_id).contMDiff.comp hC.contMDiff_height) y)

/-- **The form on one side of the seam.** -/
theorem pullback_collarForm (hC : IsSeamCollar (k := n) seam V B p t δ) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {x₀ : Q.M}
    {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hmem : ∀ u ∈ O, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧ 0 < Φ u 0 ∧
      f ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)) =
        B ((extChartAt (𝓡 n) s₀).symm (horizontal u), c * u 0))
    {κ : PointVector n → ℝ}
    {R : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    {χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hχ : ∀ u ∈ O, 0 < u 0 → χ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f R ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)))
    {y : P.M} (hy : y ∈ V) (hs : p y ∈ (extChartAt (𝓡 n) s₀).source) (hty : 0 < c * t y)
    (hyO : collarPointMap (sideCoordinates s₀ p t c y) ∈ O)
    (hκ : κ (collarPointMap (sideCoordinates s₀ p t c y)) = 1) :
    Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (sideCoordinates s₀ p t c)
      (collarForm κ x₀ Φ χ) y = R y := by
  set e := extChartAt (𝓡∂ (n + 1)) x₀
  set σ := sideCoordinates s₀ p t c
  set ψ : SeamVector n × (Unit → ℝ) → Q.M := e.symm ∘ Φ ∘ collarPointMap
  set u := collarPointMap (σ y) with hu
  have hu0 : 0 < u 0 := by simpa [hu, σ, sideCoordinates] using hty
  obtain ⟨hut, hΦ0, -⟩ := hmem u hyO hu0
  -- the derivative of the coordinates of the piece
  have hrange : range (𝓡∂ (n + 1)) ∈ 𝓝 (Φ u) := by
    rw [show range (𝓡∂ (n + 1)) = {z : PointVector n | 0 ≤ z 0} from
      range_modelWithCornersEuclideanHalfSpace (n + 1)]
    exact mem_of_superset ((isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).mem_nhds hΦ0)
        fun z hz => le_of_lt (show (0 : ℝ) < z 0 from hz)
  have he : MDifferentiableAt 𝓘(ℝ, PointVector n) (𝓡∂ (n + 1)) e.symm (Φ u) :=
    (mdifferentiableWithinAt_extChartAt_symm hut).mdifferentiableAt hrange
  have hΦd : DifferentiableAt ℝ (fun z => Φ (collarPointMap z)) (σ y) :=
    ((hΦ.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).comp (σ y)
      collarPointMap.differentiableAt
  have hψ : MDifferentiableAt 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) ψ (σ y) :=
    he.comp (σ y) hΦd.mdifferentiableAt
  have hψd : ∀ w, mfderiv 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) ψ (σ y) w =
      collarTangent x₀ Φ u (collarPointMap w) := fun w => by
    have h1 := (he.hasMFDerivAt.comp (σ y) ((((hΦ.contDiffAt (hO.mem_nhds hyO)).differentiableAt
      (by simp)).hasFDerivAt.comp (σ y) collarPointMap.hasFDerivAt).hasMFDerivAt)).mfderiv
    have h2 : mfderiv 𝓘(ℝ, PointVector n) (𝓡∂ (n + 1)) e.symm (Φ u) =
        tangentCoordChange (𝓡∂ (n + 1)) x₀ (e.symm (Φ u)) (e.symm (Φ u)) := by
      rw [← mfderivWithin_of_mem_nhds hrange,
        ← Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact e.map_target hut), e.right_inv hut]
    exact (DFunLike.congr_fun h1 w).trans
      (DFunLike.congr_fun h2 (fderiv ℝ Φ u (collarPointMap w)))
  have hcollar : collarForm κ x₀ Φ χ (σ y) =
      Manifold.pullback 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) ψ
        (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f R) (σ y) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans ?_ (Manifold.pullback_apply ψ _ (σ y) v).symm
    rw [collarForm, ← hu, hκ, one_smul]
    exact (congrArg (fun ξ : PointVector n [⋀^Fin q]→L[ℝ] ℝ =>
      ξ fun i => collarTangent x₀ Φ u (collarPointMap (v i))) (hχ u hyO hu0)).trans
        (congrArg (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f R (e.symm (Φ u)))
          (funext fun i => (hψd (v i)).symm))
  -- the composite is the identity
  have hσ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ)) σ y :=
    (contMDiffAt_sideCoordinates hC c hy hs).mdifferentiableAt (by simp)
  have hid : (f ∘ ψ) ∘ σ =ᶠ[𝓝 y] id := by
    have hev : ∀ᶠ z in 𝓝 y, 0 < collarPointMap (σ z) 0 ∧ collarPointMap (σ z) ∈ O := by
      exact (hσ.continuousAt.tendsto.eventually ((collarPointMap.continuous.tendsto _).eventually
        (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
          hO).mem_nhds ⟨hu0, hyO⟩))).mono fun _ h => h
    filter_upwards [hev, hC.isOpen.mem_nhds hy,
      (hC.contMDiffOn_retraction.continuousOn.continuousAt
        (hC.isOpen.mem_nhds hy)).preimage_mem_nhds
          ((isOpen_extChartAt_source s₀).mem_nhds hs)] with z hz hzV hzs
    show f (e.symm (Φ (collarPointMap (σ z)))) = z
    rw [(hmem _ hz.2 hz.1).2.2]
    have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    simp only [σ, sideCoordinates, collarPointMap_apply, polarPoint_zero, horizontal_polarPoint,
      ← mul_assoc, hc2, one_mul]
    rw [(extChartAt (𝓡 n) s₀).left_inv hzs]
    exact (hC.param_inverse z hzV).2
  have hfψ : MDifferentiableAt 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) (f ∘ ψ) (σ y) :=
    (hf.mdifferentiableAt (by simp)).comp (σ y) hψ
  rw [Manifold.BoundaryKernel.pullback_congr_apply
    (hcollar.trans (Manifold.BoundaryKernel.pullback_comp_apply
      (hf.mdifferentiableAt (by simp)) hψ R).symm),
    ← Manifold.BoundaryKernel.pullback_comp_apply hfψ hσ R]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, hid.mfderiv_eq, mfderiv_id, hid.self_of_nhds]
  rfl

end QuantisationTheory.BVBFV

end
