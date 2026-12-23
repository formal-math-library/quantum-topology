/-
Two-forms with given components in a frame, and reducible Seiberg-Witten configurations.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.SeibergWitten.FrameForm.Core
import Canon.SeibergWitten.Monopole

/-!
# Two-forms with given components in a frame, and reducible configurations

Tools for the perturbations of the Seiberg-Witten equations in the frame model.

* `Manifold.frameSobolevJetsMap he L`: a continuous linear map of the values induces a linear map of
  the Sobolev spaces `L²_1` of jets.
* `Manifold.frameTwoForm he c`: the two-form with components `c` in the frame, the sum of
  `c i • θ (i + 1) ∧ θ (i + 2)` for the coframe `θ` dual to the frame.
* `SeibergWitten.reducibleConfiguration he a`: the configuration `(0, A₀ + i a)` of a one-form
  of class `L²_1`; `SeibergWitten.oneFormOfConfiguration he c`: the one-form of a configuration;
  `SeibergWitten.seibergWittenAt_reducible`: the Seiberg-Witten map on a reducible jet.
* `SeibergWitten.curvature_frame`: for the spin-c structure of a field of the frame the base
  gauge field is flat.
* On the flat cube `Manifold.cubeFrame`: forms with continuously differentiable divergence free
  components are closed (`Manifold.integral_cubeFrame_sum_frameDeriv_mul`), the form
  `θ • θ¹ ∧ θ²` is not (`Manifold.exists_integral_cubeFrame_frameDeriv_mul_arctan_ne_zero`),
  and bounded continuously differentiable functions with bounded derivatives along the frame
  are elements of `L²_1` (`Manifold.cubeJet`).
* Still on the flat cube: integration by parts against a flat coordinate
  (`Manifold.integral_cubeFrame_frameDeriv_mul_arctan`), the derivatives along the frame commute
  on smooth functions (`Manifold.frameDeriv_cubeFrame_comm`), and the exterior derivative of a
  one-form of class `L²_1` is closed in the weak sense, the Bianchi identity
  (`Manifold.integral_cubeFrame_sum_frameDeriv_mul_jet`).
* `SeibergWitten.not_isMonopole_of_apply_eq_const`: on a frame of commuting fields and infinite
  volume there are no monopoles of class `L²_1` for a perturbation with a non-zero constant
  component; `SeibergWitten.not_isMonopole_stdFrame_of_apply_eq_const` is the case of flat space.
* On a compact manifold the constant `1` is a test function, which gives the divergence theorem
  for weak derivatives (`Manifold.IsWeakFrameDeriv.integral_eq_neg_integral_frameDivergence_smul`).
  On the flat torus: weak derivatives of functions of class `L²_1` have integral zero
  (`Manifold.FlatTorus.integral_frameSobolevJets_snd_torusFrame`), constant forms are closed
  (`Manifold.FlatTorus.integral_torusFrame_sum_frameDeriv_mul_const`) and, on the three-torus,
  not exact unless zero (`SeibergWitten.not_exists_curvature_add_const_torus`).
-/

open scoped Manifold ContDiff
open Set Quaternion MeasureTheory Manifold

noncomputable section

namespace Manifold

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']

/-- The values of the image of a jet under `Manifold.frameSobolevJetsMap`. -/
theorem frameSobolevJetsMap_ae (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] V')
    (J : ↥(frameSobolevJets V he)) :
    ∀ᵐ x ∂frameVolume e,
      (frameSobolevJetsMap he L J).1 x = (L (J.1 x).1, fun i => L ((J.1 x).2 i)) :=
  ContinuousLinearMap.coeFn_compLp
    (L.prodMap (ContinuousLinearMap.pi fun i : ι => L ∘L ContinuousLinearMap.proj i)) J.1

end Sobolev

section FrameForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The form `Manifold.frameTwoForm he c` vanishes on twice the same frame field. -/
theorem frameTwoForm_apply_self (he : IsLocalFrameOn I E ∞ e univ) (c : M → Fin 3 → ℝ) (x : M)
    (j : Fin 3) : frameTwoForm he c x ![e j x, e j x] = 0 := by
  rw [frameTwoForm_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm (if j = i + 1 then (1 : ℝ) else 0), sub_self, mul_zero]

/-- The form `Manifold.frameTwoForm he c` on the frame fields `e (i + 1), e i` is minus the
component `c (i + 2)`. -/
theorem frameTwoForm_apply_succ_self (he : IsLocalFrameOn I E ∞ e univ) (c : M → Fin 3 → ℝ)
    (x : M) (i : Fin 3) : frameTwoForm he c x ![e (i + 1) x, e i x] = -c x (i + 2) := by
  rw [frameTwoForm_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The form `Manifold.frameTwoForm he c` is additive in the components. -/
theorem frameTwoForm_add (he : IsLocalFrameOn I E ∞ e univ) (c c' : M → Fin 3 → ℝ) :
    frameTwoForm he (fun x => c x + c' x) = frameTwoForm he c + frameTwoForm he c' := by
  funext x
  change (∑ i : Fin 3, (c x + c' x) i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))) =
    (∑ i : Fin 3, c x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))) +
    ∑ i : Fin 3, c' x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul _ _ _

/-- The form `Manifold.frameTwoForm he c` is homogeneous in the components. -/
theorem frameTwoForm_smul (he : IsLocalFrameOn I E ∞ e univ) (t : ℝ) (c : M → Fin 3 → ℝ) :
    frameTwoForm he (fun x => t • c x) = t • frameTwoForm he c := by
  funext x
  change (∑ i : Fin 3, (t • c x) i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))) =
    t • ∑ i : Fin 3, c x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

/-- The form with components zero is zero. -/
theorem frameTwoForm_zero (he : IsLocalFrameOn I E ∞ e univ) :
    frameTwoForm he (fun _ => 0) = 0 := by
  funext x
  change (∑ i : Fin 3, (0 : Fin 3 → ℝ) i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))) = 0
  exact Finset.sum_eq_zero fun i _ => zero_smul _ _

end FrameForm

section FrameFormSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

end FrameFormSobolev

end Manifold

namespace SeibergWitten

section Reducible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
omit [BoundarylessManifold I M] in
/-- For the spin-c structure of a field of the frame the base gauge field is flat: the
curvature of `A₀ + i a` is the exterior derivative of `a`. -/
theorem curvature_frame (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (x : M) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i l : Fin 3) :
    curvature he (e j) x a da i l =
      da i l - da l i - ∑ m, structureFunction he i l m x * a m := by
  have h0 : ∀ i, frameDeriv e i (direction he (e j)) x = 0 := by
    intro i
    rw [direction_frame_eq]
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  unfold curvature
  rw [h0, h0]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
omit [BoundarylessManifold I M] in
/-- The curvature of the gauge field `A₀ + i a` is affine in the one-form `a`: on the line through
two jets it is the affine combination of the two curvatures. -/
theorem curvature_add_smul_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (c : ℝ)
    (J₁ J₂ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i j : Fin 3) :
    curvature he u x (J₁ + c • (J₂ - J₁)).1 (J₁ + c • (J₂ - J₁)).2 i j =
      curvature he u x J₁.1 J₁.2 i j +
        c * (curvature he u x J₂.1 J₂.2 i j - curvature he u x J₁.1 J₁.2 i j) := by
  unfold curvature
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
omit [BoundarylessManifold I M] in
/-- The Dirac operator vanishes on the zero spinor with zero derivatives. -/
theorem dirac_zero (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) : dirac he u x a 0 (fun _ => 0) = 0 := by
  simp [dirac, spinorDeriv, clifford]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
omit [BoundarylessManifold I M] in
/-- The perturbed Seiberg-Witten map on the jet of a reducible configuration `(0, A₀ + i a)`:
the spinor component vanishes and the other is minus the components of `F_A / i + η`. -/
theorem seibergWittenAt_reducible (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he u η x ((0, a), fun i => (0, da i)) =
      (0, fun k => -(curvature he u x a da (k + 1) (k + 2)
        + η x ![e (k + 1) x, e (k + 2) x])) := by
  unfold seibergWittenAt
  refine Prod.ext (dirac_zero he u x a) ?_
  funext k
  simp [quadratic, spinorInner, clifford]

/-- The reducible configuration `(0, A₀ + i a)` of a real one-form `a` of class `L²_1`, given
with its weak derivatives: the spinor and its derivatives are zero. -/
def reducibleConfiguration (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets (Fin 3 → ℝ) he) →ₗ[ℝ] Configuration he :=
  frameSobolevJetsMap he (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ))

/-- The values of a reducible configuration. -/
theorem reducibleConfiguration_ae (he : IsLocalFrameOn I E ∞ e univ)
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    ∀ᵐ x ∂frameVolume e, (reducibleConfiguration he a).1 x =
      ((0, (a.1 x).1), fun i => (0, (a.1 x).2 i)) :=
  frameSobolevJetsMap_ae he (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)) a

/-- The real one-form `a` of a configuration `(ψ, A₀ + i a)`, of class `L²_1`, with its weak
derivatives. -/
def oneFormOfConfiguration (he : IsLocalFrameOn I E ∞ e univ) :
    Configuration he →ₗ[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he) :=
  frameSobolevJetsMap he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))

/-- The values of the one-form of a configuration. -/
theorem oneFormOfConfiguration_ae (he : IsLocalFrameOn I E ∞ e univ) (c : Configuration he) :
    ∀ᵐ x ∂frameVolume e, (oneFormOfConfiguration he c).1 x =
      ((c.1 x).1.2, fun i => ((c.1 x).2 i).2) :=
  frameSobolevJetsMap_ae he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) c

end Reducible

end SeibergWitten

namespace Manifold

section Cube

/-- **Closed forms of the flat cube.**  If the components `c i` of a two-form in the frame of the
flat cube are continuously differentiable with vanishing divergence `∑ i, e i (c i)`, then the
form is closed in the weak sense: the integral of `∑ i, (e i w) * c i` vanishes for every smooth
function `w` with compact support. -/
theorem integral_cubeFrame_sum_frameDeriv_mul {c : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hc : ContDiff ℝ 1 c)
    (hdiv : ∀ x, ∑ i, frameDeriv cubeFrame i (fun y => c y i) x = 0)
    {w : (Fin 3 → ℝ) → ℝ} (hw : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w)
    (hcs : HasCompactSupport w) :
    Integrable (fun x => ∑ i : Fin 3, frameDeriv cubeFrame i w x * c x i)
        (frameVolume cubeFrame) ∧
      ∫ x, ∑ i : Fin 3, frameDeriv cubeFrame i w x * c x i ∂frameVolume cubeFrame = 0 := by
  have hci : ∀ i : Fin 3, ContDiff ℝ 1 fun y => c y i := fun i => (contDiff_apply ℝ ℝ i).comp hc
  have key : ∀ i : Fin 3,
      Integrable (fun x => w x * frameDeriv cubeFrame i (fun y => c y i) x)
        (frameVolume cubeFrame) ∧
      Integrable (fun x => frameDeriv cubeFrame i w x * c x i) (frameVolume cubeFrame) ∧
      ∫ x, frameDeriv cubeFrame i w x * c x i ∂frameVolume cubeFrame =
        -∫ x, w x * frameDeriv cubeFrame i (fun y => c y i) x ∂frameVolume cubeFrame := by
    intro i
    obtain ⟨h1, h2, h3⟩ := isWeakFrameDeriv_cubeFrame (hci i) i w hw hcs
    simp only [frameDivergence_cubeFrame, zero_mul, add_zero, smul_eq_mul] at h1 h2 h3
    exact ⟨h1, h2, by rw [h3, neg_neg]⟩
  refine ⟨integrable_finsetSum _ fun i _ => (key i).2.1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (key i).2.1]
  simp only [fun i => (key i).2.2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => (key i).1, neg_eq_zero]
  have h0 : (fun x => ∑ i : Fin 3, w x * frameDeriv cubeFrame i (fun y => c y i) x) =
      fun _ => 0 := by
    funext x
    rw [← Finset.mul_sum, hdiv, mul_zero]
  rw [h0, integral_zero]

/-- The derivatives along the frame of the flat cube of the flat coordinate `θ = arctan (x m)`:
`e i θ` is `1` for `i = m` and `0` otherwise. -/
theorem frameDeriv_cubeFrame_arctan (i m : Fin 3) (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame i (fun x : Fin 3 → ℝ => Real.arctan (x m)) x =
      if i = m then 1 else 0 := by
  rw [frameDeriv_cubeFrame]
  have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.arctan (y m))
      ((1 / (1 + x m ^ 2)) • (ContinuousLinearMap.proj m : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) (f := fun y : Fin 3 → ℝ => y m) x
      (Real.hasDerivAt_arctan (x m)) (hasFDerivAt_apply m x)
  rw [h4.fderiv]
  by_cases hi : i = m
  · subst hi
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, if_true]
    have : (1 : ℝ) + x i ^ 2 ≠ 0 := by positivity
    field_simp
  · have hi' : m ≠ i := fun h => hi h.symm
    simp [hi, hi']

/-- Integration by parts on the flat cube against a flat coordinate `θ = arctan (x m)`: the
function `(e i w) * θ` is integrable for every smooth function `w` with compact support, with
integral minus that of `w` for `i = m` and zero otherwise. -/
theorem integral_cubeFrame_frameDeriv_mul_arctan (i m : Fin 3) {w : (Fin 3 → ℝ) → ℝ}
    (hw : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    Integrable (fun x => frameDeriv cubeFrame i w x * Real.arctan (x m))
        (frameVolume cubeFrame) ∧
      ∫ x, frameDeriv cubeFrame i w x * Real.arctan (x m) ∂frameVolume cubeFrame =
        if i = m then -∫ x, w x ∂frameVolume cubeFrame else 0 := by
  have hf : ContDiff ℝ 1 fun x : Fin 3 → ℝ => Real.arctan (x m) :=
    (Real.contDiff_arctan).comp (contDiff_apply ℝ ℝ m)
  obtain ⟨h1, h2, h3⟩ := isWeakFrameDeriv_cubeFrame hf i w hw hcs
  simp only [frameDivergence_cubeFrame, zero_mul, add_zero, smul_eq_mul,
    frameDeriv_cubeFrame_arctan] at h1 h2 h3
  refine ⟨h2, ?_⟩
  rw [← neg_eq_iff_eq_neg] at h3
  rw [← h3]
  by_cases hi : i = m
  · simp [hi]
  · simp [hi]

/-- On the flat cube there is a smooth function with compact support and non-zero integral. -/
theorem exists_integral_cubeFrame_ne_zero :
    ∃ w : (Fin 3 → ℝ) → ℝ, ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w ∧ HasCompactSupport w ∧
      ∫ x, w x ∂frameVolume cubeFrame ≠ 0 := by
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : Fin 3 → ℝ)) := inferInstance
  have hb : ContDiff ℝ ∞ (b : (Fin 3 → ℝ) → ℝ) := b.contDiff
  refine ⟨b, contMDiff_iff_contDiff.mpr hb, b.hasCompactSupport, ?_⟩
  rw [integral_cubeFrame]
  refine ne_of_gt ?_
  have hcont : Continuous fun x : Fin 3 → ℝ => cubeDensity x • (b : (Fin 3 → ℝ) → ℝ) x :=
    continuous_cubeDensity.smul hb.continuous
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (b.hasCompactSupport.smul_left (f := cubeDensity)) (fun x => ?_) (x := 0) ?_
  · exact smul_nonneg (cubeDensity_pos x).le b.nonneg
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), smul_eq_mul, mul_one]
    exact (cubeDensity_pos 0).ne'

/-- **A form of the flat cube which is not closed.**  For the angle `θ = arctan (x 0)` of the
flat cube there is a smooth function `w` with compact support for which the integral of
`(e 0 w) * θ` does not vanish: the two-form `θ 0 • θ¹ ∧ θ²` is not closed. -/
theorem exists_integral_cubeFrame_frameDeriv_mul_arctan_ne_zero :
    ∃ w : (Fin 3 → ℝ) → ℝ, ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w ∧ HasCompactSupport w ∧
      ∫ x, frameDeriv cubeFrame 0 w x * Real.arctan (x 0) ∂frameVolume cubeFrame ≠ 0 := by
  obtain ⟨w, hw, hcs, hne⟩ := exists_integral_cubeFrame_ne_zero
  refine ⟨w, hw, hcs, ?_⟩
  rw [(integral_cubeFrame_frameDeriv_mul_arctan 0 0 hw hcs).2, if_pos rfl]
  exact neg_ne_zero.2 hne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- A continuously differentiable function on the flat cube which is bounded together with its
derivatives along the frame is square integrable together with these derivatives. -/
theorem memLp_cubeFrame_jet {A : (Fin 3 → ℝ) → V} (hA : ContDiff ℝ 1 A) {C : ℝ}
    (hC : ∀ x, ‖A x‖ ≤ C) (hC' : ∀ i x, ‖frameDeriv cubeFrame i A x‖ ≤ C) :
    MemLp (fun x => (A x, fun i => frameDeriv cubeFrame i A x)) 2 (frameVolume cubeFrame) := by
  have hcont : Continuous fun x => (A x, fun i => frameDeriv cubeFrame i A x) := by
    refine hA.continuous.prodMk (continuous_pi fun i => ?_)
    simp only [frameDeriv_cubeFrame]
    exact (continuous_const.add ((continuous_apply i).pow 2)).smul
      ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun x =>
    max_le (hC x) ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hC x))).2
      fun i => hC' i x))

/-- A continuously differentiable function on the flat cube which is bounded together with its
derivatives along the frame, as an element of the Sobolev space `L²_1` of jets: the class of the
function with its derivatives along the frame. -/
def cubeJet (A : (Fin 3 → ℝ) → V) (hA : ContDiff ℝ 1 A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (hC' : ∀ i x, ‖frameDeriv cubeFrame i A x‖ ≤ C) :
    ↥(frameSobolevJets V isLocalFrameOn_cubeFrame) :=
  ⟨(memLp_cubeFrame_jet hA hC hC').toLp _, fun i => by
    refine (isWeakFrameDeriv_cubeFrame hA i).congr ?_ ?_
    · filter_upwards [(memLp_cubeFrame_jet hA hC hC').coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [(memLp_cubeFrame_jet hA hC hC').coeFn_toLp] with x hx
      rw [hx]⟩

/-- The values of `Manifold.cubeJet`. -/
theorem cubeJet_ae (A : (Fin 3 → ℝ) → V) (hA : ContDiff ℝ 1 A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (hC' : ∀ i x, ‖frameDeriv cubeFrame i A x‖ ≤ C) :
    ∀ᵐ x ∂frameVolume cubeFrame,
      (cubeJet A hA C hC hC').1 x = (A x, fun i => frameDeriv cubeFrame i A x) :=
  (memLp_cubeFrame_jet hA hC hC').coeFn_toLp

/-- On the flat cube, which has finite volume, a bounded continuous function is square
integrable. -/
theorem memFrameL2Sobolev_zero_cubeFrame_of_bound {f : (Fin 3 → ℝ) → V} (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : MemFrameL2Sobolev isLocalFrameOn_cubeFrame 0 f :=
  MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- The components of the two-form `θ • θ¹ ∧ θ²` of the flat cube, with `θ = arctan (x m)` one of
the flat coordinates, are square integrable. -/
theorem memFrameL2Sobolev_zero_single_arctan (m i : Fin 3) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame 0
      fun x : Fin 3 → ℝ => (Pi.single 0 (Real.arctan (x m)) : Fin 3 → ℝ) i := by
  by_cases hi : i = 0
  · subst hi
    simp only [Pi.single_eq_same]
    refine memFrameL2Sobolev_zero_cubeFrame_of_bound
      (Real.continuous_arctan.comp (continuous_apply m)) 2 fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (x m), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (x m), Real.pi_le_four]
  · simp only [Pi.single_eq_of_ne hi]
    exact memFrameL2Sobolev_cubeFrame_const 0 0

omit [CompleteSpace V] in
/-- On the flat cube the two-forms with constant components in the frame are closed in the weak
sense. -/
theorem integral_cubeFrame_sum_frameDeriv_mul_const (c₀ : Fin 3 → ℝ) {w : (Fin 3 → ℝ) → ℝ}
    (hw : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    Integrable (fun x => ∑ i : Fin 3, frameDeriv cubeFrame i w x * c₀ i)
        (frameVolume cubeFrame) ∧
      ∫ x, ∑ i : Fin 3, frameDeriv cubeFrame i w x * c₀ i ∂frameVolume cubeFrame = 0 := by
  refine integral_cubeFrame_sum_frameDeriv_mul (c := fun _ => c₀) contDiff_const (fun x => ?_)
    hw hcs
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [frameDeriv_cubeFrame]
  simp

/-- The derivative of a smooth function along a field of the flat cube is smooth. -/
theorem contDiff_frameDeriv_cubeFrame (i : Fin 3) {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (frameDeriv cubeFrame i w) := by
  have h0 : frameDeriv cubeFrame i w =
      fun x => (1 + x i ^ 2) • fderiv ℝ w x (Pi.single i 1) :=
    funext fun x => frameDeriv_cubeFrame i w x
  rw [h0]
  exact (contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)).smul
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- The derivative of a function with compact support along a field of the flat cube has compact
support. -/
theorem hasCompactSupport_frameDeriv_cubeFrame (i : Fin 3) {w : (Fin 3 → ℝ) → ℝ}
    (hcs : HasCompactSupport w) : HasCompactSupport (frameDeriv cubeFrame i w) := by
  have h0 : frameDeriv cubeFrame i w =
      fun x => (1 + x i ^ 2) • fderiv ℝ w x (Pi.single i 1) :=
    funext fun x => frameDeriv_cubeFrame i w x
  rw [h0]
  refine (hcs.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  exact fun h => hx (by rw [h, smul_zero])

/-- The derivatives along the fields of the flat cube commute on smooth functions. -/
theorem frameDeriv_cubeFrame_comm (i j : Fin 3) {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w)
    (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame i (frameDeriv cubeFrame j w) x =
      frameDeriv cubeFrame j (frameDeriv cubeFrame i w) x := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have key : ∀ i j : Fin 3, i ≠ j → frameDeriv cubeFrame i (frameDeriv cubeFrame j w) x =
      (1 + x i ^ 2) * ((1 + x j ^ 2) *
        fderiv ℝ (fderiv ℝ w) x (Pi.single i 1) (Pi.single j 1)) := by
    intro i j hij
    have h0 : frameDeriv cubeFrame j w =
        fun y => (1 + y j ^ 2) * fderiv ℝ w y (Pi.single j 1) :=
      funext fun y => frameDeriv_cubeFrame j w y
    have hd1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => 1 + y j ^ 2) x :=
      ((contDiff_const.add ((contDiff_apply ℝ ℝ j).pow 2)).differentiable
        one_ne_zero : Differentiable ℝ fun y : Fin 3 → ℝ => 1 + y j ^ 2) x
    have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
      ((hw.fderiv_right (m := 1) (by norm_num; decide)).differentiable one_ne_zero) x
    have hd3 : DifferentiableAt ℝ (fun y => fderiv ℝ w y (Pi.single j 1)) x :=
      hd2.clm_apply (differentiableAt_const _)
    rw [frameDeriv_cubeFrame, h0, fderiv_fun_mul hd1 hd3, smul_eq_mul]
    congr 1
    rw [add_apply, smul_apply, smul_apply, fderiv_one_add_sq, Pi.single_eq_of_ne hij.symm, mul_zero,
      smul_zero, add_zero, smul_eq_mul, fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  rw [key i j hij, key j i hij.symm]
  have hs : IsSymmSndFDerivAt ℝ w x :=
    (hw.contDiffAt).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  rw [hs (Pi.single i 1) (Pi.single j 1)]
  ring

/-- **The Bianchi identity on the flat cube.**  The exterior derivative of a one-form of class
`L²_1` is closed in the weak sense: for a jet `a` with components `a l` and weak derivatives
`d i (a l)`, the integral of `∑ i, (e i w) * (d (i+1) (a (i+2)) - d (i+2) (a (i+1)))` vanishes
for every smooth function `w` with compact support. -/
theorem integral_cubeFrame_sum_frameDeriv_mul_jet
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) isLocalFrameOn_cubeFrame)) {w : (Fin 3 → ℝ) → ℝ}
    (hw : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 3, frameDeriv cubeFrame i w x *
      ((a.1 x).2 (i + 1) (i + 2) - (a.1 x).2 (i + 2) (i + 1)) ∂frameVolume cubeFrame = 0 := by
  have hw' : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp hw
  have key : ∀ j i l : Fin 3,
      Integrable (fun x => frameDeriv cubeFrame j w x * (a.1 x).2 i l) (frameVolume cubeFrame) ∧
      ∫ x, frameDeriv cubeFrame j w x * (a.1 x).2 i l ∂frameVolume cubeFrame =
        -∫ x, frameDeriv cubeFrame i (frameDeriv cubeFrame j w) x * (a.1 x).1 l
          ∂frameVolume cubeFrame := by
    intro j i l
    obtain ⟨h1, h2, h3⟩ :=
      ((a.2 i).clm_comp (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ))
        (frameDeriv cubeFrame j w)
        (contMDiff_iff_contDiff.mpr (contDiff_frameDeriv_cubeFrame j hw'))
        (hasCompactSupport_frameDeriv_cubeFrame j hcs)
    simp only [frameDivergence_cubeFrame, zero_mul, add_zero, smul_eq_mul,
      ContinuousLinearMap.proj_apply] at h1 h2 h3
    exact ⟨h1, h3⟩
  have comm : ∀ i j : Fin 3, frameDeriv cubeFrame i (frameDeriv cubeFrame j w) =
      frameDeriv cubeFrame j (frameDeriv cubeFrame i w) :=
    fun i j => funext fun x => frameDeriv_cubeFrame_comm i j hw' x
  have hsum : (fun x => ∑ i : Fin 3, frameDeriv cubeFrame i w x *
      ((a.1 x).2 (i + 1) (i + 2) - (a.1 x).2 (i + 2) (i + 1))) = fun x =>
      ∑ i : Fin 3, (frameDeriv cubeFrame i w x * (a.1 x).2 (i + 1) (i + 2)
        - frameDeriv cubeFrame i w x * (a.1 x).2 (i + 2) (i + 1)) := by
    funext x
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  have hI : ∀ i : Fin 3, Integrable (fun x =>
      frameDeriv cubeFrame i w x * (a.1 x).2 (i + 1) (i + 2)
        - frameDeriv cubeFrame i w x * (a.1 x).2 (i + 2) (i + 1)) (frameVolume cubeFrame) :=
    fun i => (key i (i + 1) (i + 2)).1.sub (key i (i + 2) (i + 1)).1
  rw [hsum, integral_finsetSum _ fun i _ => hI i]
  have h2 : ∀ i : Fin 3,
      ∫ x, (frameDeriv cubeFrame i w x * (a.1 x).2 (i + 1) (i + 2)
        - frameDeriv cubeFrame i w x * (a.1 x).2 (i + 2) (i + 1)) ∂frameVolume cubeFrame =
      -∫ x, frameDeriv cubeFrame (i + 1) (frameDeriv cubeFrame i w) x * (a.1 x).1 (i + 2)
          ∂frameVolume cubeFrame
        + ∫ x, frameDeriv cubeFrame (i + 2) (frameDeriv cubeFrame i w) x * (a.1 x).1 (i + 1)
          ∂frameVolume cubeFrame := by
    intro i
    rw [integral_sub (key i (i + 1) (i + 2)).1 (key i (i + 2) (i + 1)).1,
      (key i (i + 1) (i + 2)).2, (key i (i + 2) (i + 1)).2, sub_neg_eq_add]
  simp only [h2]
  rw [Fin.sum_univ_three]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e01, e02, e11, e12, e21, e22, comm 1 0, comm 2 0, comm 2 1]
  ring

end Cube

end Manifold

namespace SeibergWitten

section NoMonopole

/-- The quadratic map is bounded by the square of the norm of the spinor: for the complex
structure and the vector of two vectors of the standard basis, `|q(ψ)(v) / i| ≤ |ψ|² / 2`. -/
theorem abs_quadratic_im_single_le (j k : Fin 3) (ψ : ℍ[ℝ]) :
    |(quadratic (Pi.single j 1) ψ (Pi.single k 1)).im| ≤ 1 / 2 * ‖ψ‖ ^ 2 := by
  have h1 : (quadratic (Pi.single j 1) ψ (Pi.single k 1)).im =
      -(1 / 2) * inner ℝ (imQ (Pi.single k 1) * ψ) (ψ * -imQ (Pi.single j 1)) := by
    rw [Quaternion.inner_def]
    simp [quadratic, spinorInner, clifford, spinorSMul]
  rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
  rw [norm_mul, norm_mul, norm_neg, norm_imQ_single, norm_imQ_single, one_mul, mul_one, sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **No monopoles for a constant perturbation on a flat frame of infinite volume.**  Let the
fields of the frame commute and let the volume of the frame be infinite.  If a component
`η (e (k + 1), e (k + 2))` of the perturbation is a non-zero constant `t`, then no configuration
of class `L²_1` is a monopole for the spin-c structure of a field of the frame: the curvature
equation gives `t = (1/2) q(ψ) (e k) / i - F_A (e (k + 1), e (k + 2)) / i` almost everywhere, so
the jet of the configuration is bounded below almost everywhere, which is impossible for a square
integrable function on a space of infinite volume. -/
theorem not_isMonopole_of_apply_eq_const (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3)
    (hs : ∀ i l m x, structureFunction he i l m x = 0) (hvol : frameVolume e univ = ⊤)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {k : Fin 3} {t : ℝ} (ht : t ≠ 0)
    (hη : ∀ x, η x ![e (k + 1) x, e (k + 2) x] = t) (c : Configuration he) :
    ¬ IsMonopole he (e j) η c := by
  intro hc
  obtain ⟨δ, hδ, hδ1, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4 * δ ≤ |t| :=
    ⟨min 1 (|t| / 4), lt_min one_pos (by positivity), min_le_left _ _, by
      linarith [min_le_right 1 (|t| / 4)]⟩
  have h1 : ∀ᵐ x ∂frameVolume e, δ ≤ ‖c.1 x‖ := by
    filter_upwards [hc] with x hx
    by_contra hlt
    rw [not_le] at hlt
    have h2 := congrFun (congrArg Prod.snd hx) k
    simp only [seibergWittenAt, Prod.snd_zero, Pi.zero_apply] at h2
    rw [curvature_frame, direction_frame_eq, hη] at h2
    simp only [hs, zero_mul, Finset.sum_const_zero, sub_zero] at h2
    have hq := abs_quadratic_im_single_le j k (c.1 x).1.1
    have n1 : ‖(c.1 x).1.1‖ ≤ ‖c.1 x‖ := (norm_fst_le _).trans (norm_fst_le _)
    have n2 : ∀ i l, |((c.1 x).2 i).2 l| ≤ ‖c.1 x‖ := fun i l => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm ((c.1 x).2 i).2 l).trans ((norm_snd_le ((c.1 x).2 i)).trans
        ((norm_le_pi_norm (c.1 x).2 i).trans (norm_snd_le (c.1 x))))
    have n3 := n2 (k + 1) (k + 2)
    have n4 := n2 (k + 2) (k + 1)
    have n5 : ‖(c.1 x).1.1‖ ^ 2 ≤ δ := by
      have := norm_nonneg (c.1 x).1.1
      nlinarith
    rw [abs_le] at hq n3 n4
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hδt <;> linarith
  have h3 : frameVolume e {x | (⟨δ, hδ.le⟩ : NNReal) ≤ ‖c.1 x‖₊} < ⊤ :=
    (Lp.memLp c.1).meas_ge_lt_top (by norm_num) (by norm_num)
      (fun h => hδ.ne' (congrArg NNReal.toReal h))
  have h4 : frameVolume e univ ≤ frameVolume e {x | (⟨δ, hδ.le⟩ : NNReal) ≤ ‖c.1 x‖₊} := by
    refine measure_mono_ae ?_
    filter_upwards [h1] with x hx _
    exact hx
  rw [hvol] at h4
  exact absurd h4 (not_le.2 h3)

/-- **No monopoles on flat space for a constant perturbation.**  On the space of triples of real
numbers with the frame of the coordinate fields, no configuration of class `L²_1` is a monopole,
for the spin-c structure of a coordinate field, of a perturbation one of whose components in the
frame is a non-zero constant. -/
theorem not_isMonopole_stdFrame_of_apply_eq_const (j : Fin 3)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} {k : Fin 3} {t : ℝ}
    (ht : t ≠ 0) (hη : ∀ x, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = t)
    (c : Configuration isLocalFrameOn_stdFrame) :
    ¬ IsMonopole isLocalFrameOn_stdFrame (stdFrame j) η c := by
  refine not_isMonopole_of_apply_eq_const isLocalFrameOn_stdFrame j (fun i l m x => ?_) ?_ ht hη c
  · unfold structureFunction
    rw [mlieBracket_stdFrame]
    simp
  · rw [frameVolume_stdFrame]
    exact measure_univ_of_isAddLeftInvariant _

end NoMonopole

end SeibergWitten

namespace Manifold

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

end Compact

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Stokes' theorem on the flat torus, for functions of class `L²_1`.**  The weak derivatives
along the coordinate fields of a function of class `L²_1` on the flat torus are integrable with
integral zero. -/
theorem integral_frameSobolevJets_snd_torusFrame
    (a : ↥(frameSobolevJets V (isLocalFrameOn_torusFrame (d := d)))) (i : Fin d) :
    Integrable (fun q => (a.1 q).2 i) (frameVolume (torusFrame (d := d))) ∧
      ∫ q, (a.1 q).2 i ∂frameVolume (torusFrame (d := d)) = 0 := by
  obtain ⟨h1, -, h3⟩ := (a.2 i).integral_eq_neg_integral_frameDivergence_smul
  simp only [frameDivergence_torusFrame, zero_smul, integral_zero, neg_zero] at h3
  exact ⟨h1, h3⟩

/-- On the flat torus the forms with constant components in the coordinate frame are closed in
the weak sense: for every smooth function `w` the function `∑ i, (e i w) * c i` is integrable
with integral zero. -/
theorem integral_torusFrame_sum_frameDeriv_mul_const (c₀ : Fin d → ℝ) {w : FlatTorus d → ℝ}
    (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w) :
    Integrable (fun q => ∑ i : Fin d, frameDeriv torusFrame i w q * c₀ i)
        (frameVolume (torusFrame (d := d))) ∧
      ∫ q, ∑ i : Fin d, frameDeriv torusFrame i w q * c₀ i
        ∂frameVolume (torusFrame (d := d)) = 0 := by
  have hw1 : ContDiff ℝ 1 (w ∘ proj) :=
    ((contMDiff_iff_contDiff_comp_proj w).1 hw).of_le (by simp)
  have hi : ∀ i : Fin d, Integrable (fun q => frameDeriv torusFrame i w q * c₀ i) (haar d) :=
    fun i => ((memLp_haar_of_continuous (continuous_frameDeriv_torusFrame hw1 i) 1).integrable
      le_rfl).mul_const _
  rw [frameVolume_torusFrame_eq_haar]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_mul_const, integral_frameDeriv_torusFrame hw1 i, zero_mul]

end FlatTorus

end Manifold

namespace SeibergWitten

open Manifold.FlatTorus

/-- **Constant forms on the flat three-torus are not exact.**  For the spin-c structure of a
coordinate field of the flat three-torus, no gauge field `A₀ + i a` with `a` of class `L²_1` has
a constant form with components `c₀`, not all zero, as minus its curvature: the integral of the
curvature `d a` over the torus vanishes, that of the constant form does not. -/
theorem not_exists_curvature_add_const_torus (j : Fin 3) {c₀ : Fin 3 → ℝ} (hc₀ : c₀ ≠ 0) :
    ¬ ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i : Fin 3,
        curvature isLocalFrameOn_torusFrame (torusFrame j) x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
          + c₀ i = 0 := by
  rintro ⟨a, ha⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc₀
  refine hi ?_
  have : IsProbabilityMeasure (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    infer_instance
  have key : ∀ m l : Fin 3,
      Integrable (fun q => (a.1 q).2 m l) (frameVolume (torusFrame (d := 3))) ∧
      ∫ q, (a.1 q).2 m l ∂frameVolume (torusFrame (d := 3)) = 0 := by
    intro m l
    obtain ⟨h1, h2⟩ := integral_frameSobolevJets_snd_torusFrame
      (frameSobolevJetsMap isLocalFrameOn_torusFrame
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a) m
    have hcongr : (fun q => ((frameSobolevJetsMap isLocalFrameOn_torusFrame
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a).1 q).2 m)
        =ᵐ[frameVolume (torusFrame (d := 3))] fun q => (a.1 q).2 m l := by
      filter_upwards [frameSobolevJetsMap_ae isLocalFrameOn_torusFrame
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a] with q hq
      rw [hq]
      rfl
    exact ⟨h1.congr hcongr, by rw [← integral_congr_ae hcongr]; exact h2⟩
  have h0 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
      (a.1 q).2 (i + 1) (i + 2) - (a.1 q).2 (i + 2) (i + 1) = -c₀ i := by
    filter_upwards [ha] with q hq
    have h1 := hq i
    rw [curvature_frame] at h1
    simp only [structureFunction_torusFrame, zero_mul, Finset.sum_const_zero, sub_zero] at h1
    linarith
  have h2 := integral_congr_ae h0
  rw [integral_sub (key _ _).1 (key _ _).1, (key _ _).2, (key _ _).2, sub_zero,
    integral_const, probReal_univ, one_smul] at h2
  rw [Pi.zero_apply]
  linarith

end SeibergWitten
