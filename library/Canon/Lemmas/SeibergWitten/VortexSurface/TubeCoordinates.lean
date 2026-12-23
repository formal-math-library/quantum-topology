/-
Coordinates near graphs over the core of a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeGraph

/-!
# Coordinates near graphs over the core of a tube

The product of the line with the core of a tube has a complex coordinate, and a graph over it is a
surface in the product of the line with the tube. Let the moving field be the first field of the
frame near the graph. We use coordinates in which the graph is a part of the first complex line.

## Main definitions

* `SeibergWitten.VortexSurface.pairQuaternion`: pairs of complex numbers as quaternions.
* `SeibergWitten.VortexSurface.graphCoordinates`: the coordinates.

## Main results

* `SeibergWitten.VortexSurface.exists_isComplexChart_graph`: the almost complex structure.
* `SeibergWitten.VortexSurface.curveTerm_graphStructure`: the coefficients of the linearised
  equation.
-/

open Complex Filter Manifold Set SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A pair of complex numbers as a quaternion. -/
def pairQuaternion : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun x := ⟨x.1.re, x.1.im, x.2.re, x.2.im⟩
      map_add' _ _ := rfl
      map_smul' c x := by ext <;> simp <;> rfl }

theorem pairQuaternion_apply (x : ℂ × ℂ) : (pairQuaternion x).re = x.1.re ∧
    (pairQuaternion x).imI = x.1.im ∧ (pairQuaternion x).imJ = x.2.re ∧
      (pairQuaternion x).imK = x.2.im := ⟨rfl, rfl, rfl, rfl⟩

theorem imQ_mul_pairQuaternion (x : ℂ × ℂ) :
    imQ ![1, 0, 0] * pairQuaternion x = pairQuaternion (I * x.1, I * x.2) := by
  ext <;> simp [pairQuaternion_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

theorem norm_pairQuaternion_sq (x : ℂ × ℂ) :
    ‖pairQuaternion x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [pairQuaternion_apply]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) (a B : ℂ → ℂ)

/-- The coordinates `B` of the graph of `a` over the core of a tube, with the second coordinate
across it. -/
def graphCoordinates (x : ℂ × ℂ) : ℝ × Y :=
  ((B x.1).re, T ((B x.1).im, a (B x.1) + x.2))

/-- The almost complex structure in these coordinates. -/
def graphStructure (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  let L : ℂ →L[ℝ] ℂ := .mul ℝ ℂ (deriv B x.1)
  let D : ℂ →L[ℝ] ℂ := fderiv ℝ a (B x.1)
  (I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) + (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
    ((I • D.comp L - D.comp (I • L) + flow (T.rotation (B x.1).im) (T.shear (B x.1).im)
      (a (B x.1) + x.2) • (conjCLE : ℂ →L[ℝ] ℂ).comp L).comp (.fst ℝ ℂ ℂ))

theorem graphStructure_apply (x c : ℂ × ℂ) : graphStructure T a B x c = (I * c.1, I * c.2 +
    (I * fderiv ℝ a (B x.1) (deriv B x.1 * c.1) - fderiv ℝ a (B x.1) (I * (deriv B x.1 * c.1)) +
      flow (T.rotation (B x.1).im) (T.shear (B x.1).im) (a (B x.1) + x.2) *
        conj (deriv B x.1 * c.1))) := by
  refine Prod.ext ?_ ?_ <;> simp [graphStructure]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : ℝ → Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Tangent vectors in these coordinates. -/
theorem mfderiv_graphCoordinates {x : ℂ × ℂ} (hB : DifferentiableAt ℂ B x.1)
    (ha : DifferentiableAt ℝ a (B x.1)) (hx : ‖a (B x.1) + x.2‖ < T.radius) (c : ℂ × ℂ) :
    let γ := deriv B x.1 * c.1
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (graphCoordinates T a B) x c =
      tangentVector e (graphCoordinates T a B x) (pairQuaternion (γ, fderiv ℝ a (B x.1) γ + c.2 -
        γ.im * flow (T.rotation (B x.1).im) (T.shear (B x.1).im) (a (B x.1) + x.2))) := by
  intro γ
  have h1 : HasFDerivAt B (ContinuousLinearMap.mul ℝ ℂ (deriv B x.1)) x.1 :=
    (hB.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  have h2 : HasFDerivAt (fun x : ℂ × ℂ => B x.1) _ x := h1.comp x hasFDerivAt_fst
  have h3 : HasFDerivAt (fun x : ℂ × ℂ => a (B x.1) + x.2) _ x :=
    (ha.hasFDerivAt.comp x h2).add hasFDerivAt_snd
  have h4 := (reCLM.hasFDerivAt.comp x h2).prodMk ((imCLM.hasFDerivAt.comp x h2).prodMk h3)
  have h5 := ((contMDiffAt_tube T (q := ((B x.1).re, (B x.1).im, a (B x.1) + x.2))
    hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp x h4.hasMFDerivAt
  refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L c) h5.mfderiv).trans ?_
  exact mfderiv_tube T (q := ((B x.1).re, (B x.1).im, a (B x.1) + x.2)) hx _ _ _

variable {T a B}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The coefficients of the linearised equation in these coordinates. -/
theorem curveTerm_graphStructure {z : ℂ}
    (hJ : DifferentiableAt ℝ (graphStructure T a B) (z, 0)) :
    curveLead (graphStructure T a B) z = I • .id ℝ ℂ ∧
    curveTurn (graphStructure T a B) z = -.id ℝ ℂ ∧
    ∀ b, curveTerm (graphStructure T a B) z b =
      flow (T.rotation (B z).im) (T.shear (B z).im) b * conj (deriv B z) := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · refine ContinuousLinearMap.ext fun b => ?_
    simp [curveLead, graphStructure_apply]
  · refine ContinuousLinearMap.ext fun b => ?_
    simp [curveTurn, graphStructure_apply]
  · have h1 : HasDerivAt (fun s : ℝ => (z, s • b)) (0, b) 0 :=
      (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b)
    have h2 := (hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) ((1, 0) : ℂ × ℂ))
    have h3 : (fun s : ℝ => graphStructure T a B (z, s • b) (1, 0)) = fun s : ℝ =>
        graphStructure T a B (z, 0) (1, 0) + s •
          ((0, flow (T.rotation (B z).im) (T.shear (B z).im) b * conj (deriv B z)) : ℂ × ℂ) := by
      funext s
      simp only [graphStructure_apply, flow]
      refine Prod.ext (by simp) ?_
      simp
      ring
    have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0, flow (T.rotation (B z).im) (T.shear (B z).im) b * conj (deriv B z)) : ℂ × ℂ)).const_add
        (graphStructure T a B (z, 0) (1, 0))
    have h5 := h2.unique (h3 ▸ h4)
    simpa [curveTerm] using congrArg Prod.snd h5

/-- **Coordinates near a graph** over the core of a tube. -/
theorem exists_isComplexChart_graph {J : Set ℝ} (hJ : IsOpen J)
    (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J)) (haT : ∀ z, z.re ∈ J → ‖a z‖ < T.radius ∧
      ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) {U : Set ℂ}
    (hU : IsOpen U) (hB : DifferentiableOn ℂ B U) (hBU : ∀ z ∈ U, (B z).re ∈ J) :
    ∃ N, IsComplexChart he v N (graphCoordinates T a B) (graphStructure T a B) ∧
      (∀ z ∈ U, (z, 0) ∈ N) ∧ ∀ x ∈ N, x.1 ∈ U := by
  have hO : IsOpen (re ⁻¹' J) := hJ.preimage continuous_re
  set N : Set (ℂ × ℂ) := {x | x.1 ∈ U} ∩ (fun x => a (B x.1) + x.2) ⁻¹' Metric.ball 0 T.radius
  have hB1 : ContDiffOn ℝ ∞ B U := ((hB.contDiffOn hU).of_le le_top).restrict_scalars ℝ
  have hB2 : ContDiffOn ℝ ∞ (deriv B) U :=
    (((hB.deriv hU).contDiffOn hU).of_le le_top).restrict_scalars ℝ
  have h1 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => B x.1) {x | x.1 ∈ U} :=
    hB1.comp contDiff_fst.contDiffOn fun x hx => hx
  have h2 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => a (B x.1) + x.2) {x | x.1 ∈ U} :=
    (ha.comp h1 fun x hx => hBU x.1 hx).add contDiff_snd.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => deriv B x.1) {x | x.1 ∈ U} :=
    hB2.comp contDiff_fst.contDiffOn fun x hx => hx
  have h4 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => fderiv ℝ a (B x.1)) {x | x.1 ∈ U} :=
    (ha.fderiv_of_isOpen hO (by simp)).comp h1 fun x hx => hBU x.1 hx
  have h5 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => (B x.1).im) {x | x.1 ∈ U} :=
    imCLM.contDiff.comp_contDiffOn h1
  have h6 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => flow (T.rotation (B x.1).im) (T.shear (B x.1).im)
      (a (B x.1) + x.2)) {x | x.1 ∈ U} :=
    ((contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (T.contDiff_rotation.comp_contDiffOn h5))).mul h2).add
      ((T.contDiff_shear.comp_contDiffOn h5).mul (conjCLE.contDiff.comp_contDiffOn h2))
  have h7 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => ContinuousLinearMap.mul ℝ ℂ (deriv B x.1))
      {x | x.1 ∈ U} := (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn h3
  have h8 : ContDiffOn ℝ ∞ (graphStructure T a B) {x | x.1 ∈ U} :=
    contDiffOn_const.add (contDiffOn_const.clm_comp (((((h4.clm_comp h7).const_smul I).sub
      (h4.clm_comp (h7.const_smul I))).add (h6.smul (contDiffOn_const.clm_comp h7))).clm_comp
        contDiffOn_const))
  have h9 : IsOpen N :=
    h2.continuousOn.isOpen_inter_preimage (hU.preimage continuous_fst) Metric.isOpen_ball
  have h10 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (graphCoordinates T a B) N := by
    intro x hx
    have h11 := ((reCLM.contDiff.comp_contDiffOn h1).prodMk (h5.prodMk h2)).contMDiffOn x hx.1
    exact (contMDiffAt_tube T (q := ((B x.1).re, (B x.1).im, a (B x.1) + x.2))
      (mem_ball_zero_iff.1 hx.2)).comp_contMDiffWithinAt x (h11.mono inter_subset_left)
  set V : Set (ℝ × Y) := interior {p | v p.1 p.2 = ![1, 0, 0]}
  refine ⟨N ∩ graphCoordinates T a B ⁻¹' V, ⟨h10.continuousOn.isOpen_inter_preimage h9
    isOpen_interior, h10.mono inter_subset_left, h8.mono fun x hx => hx.1.1, fun x hx c => ?_⟩,
    fun z hz => ?_, fun x hx => hx.1.1⟩
  · have hv : v (graphCoordinates T a B x).1 (graphCoordinates T a B x).2 = ![1, 0, 0] :=
      interior_subset (s := {p : ℝ × Y | v p.1 p.2 = ![1, 0, 0]}) hx.2
    have h11 := mfderiv_graphCoordinates T a B (hB.differentiableAt (hU.mem_nhds hx.1.1))
      ((ha.contDiffAt (hO.mem_nhds (hBU _ hx.1.1))).differentiableAt (by simp))
      (mem_ball_zero_iff.1 hx.1.2)
    rw [h11, h11, leftMul_tangentVector (v := v (graphCoordinates T a B x).1), hv,
      imQ_mul_pairQuaternion, graphStructure_apply]
    refine congrArg (fun b => tangentVector e _ (pairQuaternion b)) (Prod.ext ?_ ?_)
    · simp only
      ring
    · obtain ⟨γ, hγ⟩ : ∃ γ, γ = deriv B x.1 * c.1 := ⟨_, rfl⟩
      have h12 : conj γ = γ.re - γ.im * I := Complex.ext (by simp) (by simp)
      have h13 : (I * γ).im = γ.re := by simp
      simp only [mul_left_comm (deriv B x.1) I, ← hγ, h12, h13]
      ring
  · obtain ⟨h11, h12⟩ := haT _ (hBU z hz)
    refine ⟨⟨hz, by simpa using h11⟩, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [graphCoordinates, add_zero]
    exact h12

end SeibergWitten.VortexSurface
