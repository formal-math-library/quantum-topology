/-
Vacua of the Seiberg-Witten equations after a dilation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm

/-!
# Vacua after a dilation

Let `j` be a map between open sets of a three-manifold that multiplies all lengths by `s`.  If the
field `v` grows in the same way, then `j` carries vacua to vacua, and their curvature is multiplied
by `s²`.

## Main result

* `SeibergWitten.LargeField.IsVacuumAt.exists_dilation`: the vacuum in the source.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold MonopoleFloer Set SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {s : ℝ} {j : OpenPartialHomeomorph Y Y} {y : Y}
  (hs : 0 < s) (hj : IsFrameIdentification (scaledFrame s⁻¹ e) e j)

include hs hj in
/-- Derivatives along the frame after a dilation. -/
private theorem frameDeriv_dilation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hy : y ∈ j.source) (i : Fin 3) {f g : Y → V} {c : ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (j y)) (hg : g =ᶠ[𝓝 y] fun z => c • f (j z)) :
    frameDeriv e i g y = (c * s) • frameDeriv e i f (j y) := by
  have h1 : frameDeriv e i (f ∘ j) y = s • frameDeriv e i f (j y) := by
    rw [← hj.frameDeriv_comp hy i hf, frameDeriv_scaledFrame, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul]
  rw [mul_smul, ← h1]
  refine (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] V => L (e i y)) hg.mfderiv_eq).trans ?_
  exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] V => L (e i y))
    (const_smul_mfderiv (hf.comp y (hj.mdifferentiableAt hy)) c)

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v v' : Y → Fin 3 → ℝ}

include hs hj in
variable (he) in
/-- The structure functions after a dilation. -/
private theorem structureFunction_dilation (hy : y ∈ j.source) (i k l : Fin 3) :
    structureFunction he i k l y = s * structureFunction he i k l (j y) := by
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  rw [← hj.structureFunction_eq (he := he) (he' := isLocalFrameOn_scaledFrame he hs') hy,
    structureFunction_scaledFrame (he := he) hs', mul_inv_cancel_left₀ hs.ne']

include hs hj in
/-- Covariant derivatives after a dilation. -/
private theorem spinorDeriv_dilation
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hy : y ∈ j.source)
    (hd : direction he u' =ᶠ[𝓝 y] direction he u ∘ j) {x x' : MonopoleFloer.Field Y} {c : ℝ}
    (hx : IsSmoothField x) (h1 : x'.1 y = s • x.1 (j y))
    (h2 : x'.2 =ᶠ[𝓝 y] fun z => c • x.2 (j z)) (i : Fin 3) :
    spinorDeriv he u' y (x'.1 y) (x'.2 y) (fun i => frameDeriv e i x'.2 y) i =
      (c * s) • spinorDeriv he u (j y) (x.1 (j y)) (x.2 (j y))
        (fun i => frameDeriv e i x.2 (j y)) i := by
  have h3 : spinCoeff he i y = s • spinCoeff he i (j y) := by
    simp only [spinCoeff, frameLeviCivitaCoeff, structureFunction_dilation hs hj he hy, ← mul_sub,
      ← mul_add, mul_div_assoc]
    exact QuaternionAlgebra.ext (mul_zero s).symm rfl rfl rfl
  have h4 : frameDeriv e i (fun z => imQ (direction he u' z)) y =
      s • frameDeriv e i (fun z => imQ (direction he u z)) (j y) := by
    refine (frameDeriv_dilation (f := fun z => imQ (direction he u z)) (c := 1) hs hj hy i
      ((imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)) ?_).trans (by rw [one_mul])
    filter_upwards [hd] with z hz
    rw [hz, one_smul, Function.comp_apply]
  have h5 : frameDeriv e i x'.2 y = (c * s) • frameDeriv e i x.2 (j y) :=
    frameDeriv_dilation hs hj hy i (hx.2.mdifferentiableAt (by simp)) h2
  simp only [spinorDeriv, h1, h2.eq_of_nhds, h3, h4, h5, hd.eq_of_nhds, Function.comp_apply,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add, Pi.smul_apply, smul_eq_mul]
  module

include hs hj in
/-- Curvatures after a dilation. -/
private theorem starCurvature_dilation
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hy : y ∈ j.source)
    (hd : direction he u' =ᶠ[𝓝 y] direction he u ∘ j) {a a' : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (h1 : a' =ᶠ[𝓝 y] fun z => s • a (j z)) :
    starCurvature he u' a' y = s ^ 2 • starCurvature he u a (j y) := by
  have h2 (i : Fin 3) : frameDeriv e i (direction he u') y =
      s • frameDeriv e i (direction he u) (j y) := by
    rw [frameDeriv_dilation (c := 1) hs hj hy i (hdir.mdifferentiableAt (by simp)), one_mul]
    filter_upwards [hd] with z hz
    rw [hz, one_smul, Function.comp_apply]
  have h3 (i l : Fin 3) : frameDeriv e i (fun z => a' z l) y =
      (s * s) • frameDeriv e i (fun z => a z l) (j y) := by
    refine frameDeriv_dilation hs hj hy i
      ((contMDiff_pi_space.1 ha l).mdifferentiableAt (by simp)) ?_
    filter_upwards [h1] with z hz
    rw [hz]
    rfl
  funext k
  simp only [starCurvature, curvature, h2, h3, hd.eq_of_nhds, h1.eq_of_nhds,
    structureFunction_dilation hs hj he hy, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    map_smul, LinearMap.smul_apply, dotProduct_smul, Fin.sum_univ_three]
  ring

include hs hj in
/-- **Vacua after a dilation** `j` that multiplies lengths by `s`: a vacuum near `j y` gives one
near `y`. -/
theorem IsVacuumAt.exists_dilation [CompactSpace Y] [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hy : y ∈ j.source)
    (hd : direction he u' =ᶠ[𝓝 y] direction he u ∘ j) (hv : ∀ᶠ z in 𝓝 y, v (j z) = s • v' z)
    {x : MonopoleFloer.Field Y} (hx : IsVacuumAt he u v x (j y)) : ∃ x', IsVacuumAt he u' v' x' y ∧
      starCurvature he u' x'.1 y = s ^ 2 • starCurvature he u x.1 (j y) := by
  obtain ⟨x', hx', h1, h2⟩ := exists_isSmoothField_eventuallyEq (y := y) j.open_source
    (x := (fun z => s • x.1 (j z), fun z => (√s)⁻¹ • x.2 (j z)))
    ((contDiff_const_smul s).contMDiff.comp_contMDiffOn
      (hx.isSmoothField.1.comp_contMDiffOn hj.contMDiffOn))
    ((contDiff_const_smul (√s)⁻¹).contMDiff.comp_contMDiffOn
      (hx.isSmoothField.2.comp_contMDiffOn hj.contMDiffOn)) hy
  have h3 : (√s)⁻¹ ^ 2 * s = 1 := by
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  refine ⟨x', ⟨hx', ?_, ?_⟩, starCurvature_dilation hs hj hdir hy hd hx.isSmoothField.1 h1⟩
  · filter_upwards [(j.continuousAt hy).eventually hx.spinorVector_eq, h2, hd, hv]
      with z h4 h5 h6 h7
    rw [h6, h5, Function.comp_apply]
    funext k
    rw [spinorVector_smul, congrFun h4 k, h7, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h3, one_mul]
  · filter_upwards [(j.continuousAt hy).eventually hx.dirac_eq_zero, h1, h2.eventuallyEq_nhds,
      hd.eventuallyEq_nhds, j.open_source.mem_nhds hy] with z h4 h5 h6 h7 h8
    simp only [dirac, clifford, spinorDeriv_dilation hs hj hdir h8 h7 hx.isSmoothField h5 h6,
      mul_smul_comm, ← Finset.smul_sum] at h4 ⊢
    rw [h4, smul_zero]

end SeibergWitten.LargeField
