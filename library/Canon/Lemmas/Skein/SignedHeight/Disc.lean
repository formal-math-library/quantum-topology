/-
Flat fibre charts over the disc of a move of marked diagrams.
-/
import Canon.Lemmas.Skein.SignedHeight.Basic
import Canon.Lemmas.Skein.SignedHeight.BallChart
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Flat charts over a move disc

The moves of marked diagrams on a surface (`Canon/Diagram/MarkedMoves.lean`) take place in the
closed disc `Diagram.MarkedDiagram.disc e` of a disc chart `e`, a smooth chart of the surface
whose image contains the closed unit disc.  Given a squared height
(`Skein.SignedHeight.IsSqHeight`) over a part of the surface containing the disc, the chart `e`
restricted to a slightly larger round disc and reparametrised radially onto the plane
(`Skein.SignedHeight.ballChart e 0 r`, `r > 1`) is the base of a flat chart.  In this chart the
move disc is a round closed disc, and the chart has the handedness of `e`: at the vertices of a
marked diagram the same branch passes over read in either chart.

## Main results

* `Skein.SignedHeight.overIn_iff_baseSign_mul`, `overIn_iff_of_baseSign_eq_one`: which branch
  passes over at a vertex of a marked diagram, read in a second smooth chart.
* `Skein.SignedHeight.IsSqHeight.exists_isFlatChart_disc`: the flat chart over
  `ballChart e 0 r`.
* `Skein.SignedHeight.IsSqHeight.exists_isFlatChart_round`: the same chart with the properties
  used for the moves: the disc is round, and the handedness is that of `e`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {n : ℕ} {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {o : Manifold.Orientation I M} {p : M → F} {W : Set F} {Q : M → ℝ}

/-! ### Which branch passes over, in two charts -/

/-- The determinant of a linear map of the plane is the determinant of the images of the two
vectors of the standard basis. -/
theorem det_eq_planeDet (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, planeDet]
  ring

/-- The direction of the marked half-branch of a marked diagram at a parameter, read in a second
smooth chart, is its image under the differential of the change of charts. -/
theorem markedDir_eq_fderiv (D : MarkedDiagram J F n) (he : IsSmoothChart J e)
    (he' : IsSmoothChart J e') {i : Fin n} {s : ℝ} (hy : D i s ∈ e.source)
    (hy' : D i s ∈ e'.source) :
    D.markedDir e' i s =
      fderiv ℝ (fun v => e' (e.symm v)) (e (D i s)) (D.markedDir e i s) := by
  have hc : ContinuousAt (D i) s := (D.contMDiff' i).continuous.continuousAt
  have h1 : (fun u => e' (D i u)) =ᶠ[𝓝 s] (fun v => e' (e.symm v)) ∘ fun u => e (D i u) := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hy)] with u hu
    simp only [Function.comp_apply]
    rw [e.left_inv hu]
  have h2 : DifferentiableAt ℝ (fun u => e (D i u)) s := by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun u => e (D i u)) s :=
      (he.1.contMDiffAt (e.open_source.mem_nhds hy)).comp s (D.contMDiff' i).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)
  have h4 : HasFDerivAt (fun v => e' (e.symm v))
      (fderiv ℝ (fun v => e' (e.symm v)) (e (D i s))) (e (D i s)) :=
    ((he.contDiffAt_comp_symm he' hy hy').differentiableAt (by simp)).hasFDerivAt
  have h5 := (h4.comp_hasDerivAt s h2.hasDerivAt).deriv
  rw [MarkedDiagram.markedDir, MarkedDiagram.markedDir, h1.deriv_eq, h5, map_smul]

/-- **Which branch passes over, in a second chart.**  At a vertex of a marked diagram, a branch
passes over the other read in a smooth chart `e'` exactly if the sign of the change of charts
from a smooth chart `e` times the determinant of the directions of the two marked half-branches
read in `e` is positive. -/
theorem overIn_iff_baseSign_mul (D : MarkedDiagram J F n) (he : IsSmoothChart J e)
    (he' : IsSmoothChart J e') {i j : Fin n} {s t : ℝ} (hst : D i s = D j t)
    (hy : D i s ∈ e.source) (hy' : D i s ∈ e'.source) :
    D.OverIn e' i s j t ↔
      0 < baseSign e e' (D i s) * planeDet (D.markedDir e i s) (D.markedDir e j t) := by
  rw [MarkedDiagram.OverIn, markedDir_eq_fderiv D he he' hy hy',
    markedDir_eq_fderiv D he he' (hst ▸ hy) (hst ▸ hy'), ← hst, planeDet_map, ← det_eq_planeDet,
    baseSign]
  set d := (fderiv ℝ (fun v => e' (e.symm v)) (e (D i s))).det
  set P := planeDet (D.markedDir e i s) (D.markedDir e j t)
  have hd : d ≠ 0 := det_fderiv_comp_symm_ne_zero he he' hy hy'
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    constructor <;> intro h <;> nlinarith
  · rw [Real.sign_of_pos hpos, one_mul]
    exact ⟨fun h => (pos_iff_pos_of_mul_pos h).1 hpos, fun h => mul_pos hpos h⟩

/-- At a vertex of a marked diagram, the same branch passes over read in two smooth charts whose
change preserves the orientation of the plane. -/
theorem overIn_iff_of_baseSign_eq_one (D : MarkedDiagram J F n) (he : IsSmoothChart J e)
    (he' : IsSmoothChart J e') {i j : Fin n} {s t : ℝ} (hst : D i s = D j t)
    (hy : D i s ∈ e.source) (hy' : D i s ∈ e'.source) (hsign : baseSign e e' (D i s) = 1) :
    D.OverIn e' i s j t ↔ D.OverIn e i s j t := by
  rw [overIn_iff_baseSign_mul D he he' hst hy hy', hsign, one_mul, MarkedDiagram.OverIn]

/-! ### The flat chart over a move disc -/

omit [ChartedSpace H' F] in
/-- A point of the surface lies in the closed disc of a chart whose image contains the closed
unit disc exactly if it lies in the domain and the chart maps it into the closed unit disc. -/
theorem mem_disc_iff (hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ e.target) {y : F} :
    y ∈ MarkedDiagram.disc e ↔ y ∈ e.source ∧ ‖e y‖ ≤ 1 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨e.map_target (hsub hv), ?_⟩
    rw [e.right_inv (hsub hv)]
    exact mem_closedBall_zero_iff.1 hv
  · rintro ⟨hy, hn⟩
    exact ⟨e y, mem_closedBall_zero_iff.2 hn, e.left_inv hy⟩

/-- **A flat chart over a move disc.**  Let `Q` be a squared height over an open part `W` of the
surface which contains the closed disc of a disc chart `e`.  Then for some `r > 1` the chart
`e` restricted to the preimage of the ball of radius `r` and reparametrised radially onto the
plane is the base of a flat chart of `Q`. -/
theorem IsSqHeight.exists_isFlatChart_disc (hQ : IsSqHeight J o p W Q)
    (he : MarkedDiagram.IsDiscChart J e) (hsub : MarkedDiagram.disc e ⊆ W) :
    ∃ (r : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M), 1 < r ∧ closedBall 0 r ⊆ e.target ∧
      IsFlatChart J o p Q (ballChart e 0 r) ψ := by
  have hS : IsOpen (e.symm.source ∩ e.symm ⁻¹' W) := e.symm.isOpen_inter_preimage hQ.isOpen
  have hKS : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ e.symm.source ∩ e.symm ⁻¹' W :=
    fun v hv => ⟨he.2.2 hv, hsub ⟨v, hv, rfl⟩⟩
  obtain ⟨δ, hδ, hδS⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_cthickening_subset_open hS hKS
  rw [cthickening_closedBall hδ.le zero_le_one] at hδS
  have hr0 : 0 < δ + 1 := by linarith
  have hsm : IsSmoothChart J (ballChart e 0 (δ + 1)) :=
    IsSmoothChart.ballChart ⟨he.1, he.2.1⟩ 0 hr0
  have htar : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (δ + 1) ⊆ e.target :=
    fun v hv => (hδS hv).1
  have hsrc : (ballChart e 0 (δ + 1)).source ⊆ W := by
    intro z hz
    rw [ballChart_source e 0 hr0] at hz
    have h1 := (hδS (ball_subset_closedBall hz.2)).2
    rw [mem_preimage, e.left_inv hz.1] at h1
    exact h1
  obtain ⟨ψ, hψ⟩ := hQ.exists_chart _ hsm.1 hsm.2
    (ballChart_target hr0 (ball_subset_closedBall.trans htar)) hsrc
  exact ⟨δ + 1, ψ, by linarith, htar, hψ⟩

/-- **A fibre chart over a move disc in which the disc is round.**  Let `Q` be a squared height
over an open part `W` of the surface which contains the closed disc of a disc chart `e`.  Then
there is a flat chart `(e₁, χ)` of `Q` such that the closed disc of `e` is the preimage under
`e₁` of a round closed disc of the plane, and such that at the vertices of marked diagrams in
the domain of `e₁` the same branch passes over read in `e₁` and read in `e`. -/
theorem IsSqHeight.exists_isFlatChart_round (hQ : IsSqHeight J o p W Q)
    (he : MarkedDiagram.IsDiscChart J e) (hsub : MarkedDiagram.disc e ⊆ W) :
    ∃ (e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (χ : EuclideanSpace ℝ (Fin 3) → M) (ρ : ℝ), IsFlatChart J o p Q e₁ χ ∧ 0 < ρ ∧
      e₁.source ⊆ e.source ∧
      (∀ y, y ∈ MarkedDiagram.disc e ↔ y ∈ e₁.source ∧ ‖e₁ y‖ ≤ ρ) ∧
      ∀ (n : ℕ) (D : MarkedDiagram J F n) (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ),
        D i s ∈ e₁.source → D i s = D j t → (D.OverIn e₁ i s j t ↔ D.OverIn e i s j t) := by
  obtain ⟨r, χ, hr, htar, hχ⟩ := hQ.exists_isFlatChart_disc he hsub
  have hr0 : 0 < r := by linarith
  have hpos : 0 < r ^ 2 - 1 := by nlinarith
  have hsrc : (ballChart e 0 r).source = e.source ∩ e ⁻¹' ball 0 r := ballChart_source e 0 hr0
  refine ⟨ballChart e 0 r, χ, (√(r ^ 2 - 1))⁻¹, hχ, inv_pos.2 (Real.sqrt_pos.2 hpos),
    fun y hy => (hsrc ▸ hy).1, fun y => ?_, fun n D i s j t hy hst => ?_⟩
  · rw [mem_disc_iff he.2.2, hsrc]
    constructor
    · rintro ⟨hy, hn⟩
      have hlt : ‖e y‖ < r := lt_of_le_of_lt hn hr
      exact ⟨⟨hy, mem_ball_zero_iff.2 hlt⟩, (norm_ballChart_zero_le_iff hr hlt).2 hn⟩
    · rintro ⟨⟨hy, hb⟩, hn⟩
      exact ⟨hy, (norm_ballChart_zero_le_iff hr (mem_ball_zero_iff.1 hb)).1 hn⟩
  · exact overIn_iff_of_baseSign_eq_one D ⟨he.1, he.2.1⟩ hχ.isSmoothChart hst
      ((hsrc ▸ hy).1) hy (baseSign_ballChart hr0 hy)

end Skein.SignedHeight
