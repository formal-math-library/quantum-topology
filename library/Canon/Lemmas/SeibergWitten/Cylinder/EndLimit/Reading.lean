/-
Gauge transformations and equations read in a turned frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.ChangeField
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.Reference
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.TailBound
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.UnitaryConjugation
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb
import Canon.Lemmas.Analysis.PeriodicPhase

/-!
# Readings of gauge transformations

Along coordinates of a region flat up to rotation a gauge transformation of configurations is read
as the gauge transformation by the composed map, the value of the equations as the turned value,
and a configuration with a zero-free part `α` as the image of the constant solution plus its field
in the unitary gauge under the inverse of its phase.  The energy density of a reading is bounded
by the configuration and its derivatives.

## Main definitions

* `SeibergWitten.gaugeField`: the image of a configuration under a map to the circle.
* `SeibergWitten.Cylinder.gaugedFlat`: the same on flat space.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.flatReading_gaugeField`: the reading of an image.
* `SeibergWitten.Cylinder.eq_gaugedFlat_unitaryField`: readings from their unitary fields.
* `SeibergWitten.Cylinder.seibergWittenAt_gaugedFlat_const`: gauge images of the constant solution.
* `SeibergWitten.Cylinder.exists_energyDensity_flatReading_le`: the bound of a reading.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The image of a configuration under a map to the circle. -/
def gaugeField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (g : M → ℂ)
    (c : M → C₇) (x : M) : C₇ :=
  (spinorSMul (direction he u x) (g x)⁻¹ (c x).1,
    fun i => (c x).2 i + 2 * ((g x)⁻¹ * frameDeriv e i g x).im)

end

namespace Cylinder

/-- The image of a configuration of flat space under a map to the circle. -/
def gaugedFlat (z : (Fin 3 → ℝ) → ℂ) (f : (Fin 3 → ℝ) → C₇) (y : Fin 3 → ℝ) : C₇ :=
  (spinorSMul (Pi.single 0 1) (z y)⁻¹ (f y).1,
    fun i => (f y).2 i + 2 * ((z y)⁻¹ * fderiv ℝ z y (Pi.single i 1)).im)

/-- The constant solution plus a field. -/
def addReference (r : ℝ) (W : (Fin 3 → ℝ) → C₇) (y : Fin 3 → ℝ) : C₇ :=
  (((2 * √r : ℝ) : ℍ[ℝ]) + (W y).1, (W y).2)

/-- It only sees the germ of the map and the value of the configuration. -/
theorem gaugedFlat_congr {z z' : (Fin 3 → ℝ) → ℂ} {f f' : (Fin 3 → ℝ) → C₇} {y : Fin 3 → ℝ}
    (hz : z =ᶠ[𝓝 y] z') (hf : f y = f' y) : gaugedFlat z f y = gaugedFlat z' f' y := by
  simp only [gaugedFlat, hz.eq_of_nhds, hz.fderiv_eq, hf]

/-- **Composition**: the image of an image is the image by the product. -/
theorem gaugedFlat_gaugedFlat {z w : (Fin 3 → ℝ) → ℂ} (f : (Fin 3 → ℝ) → C₇) {y : Fin 3 → ℝ}
    (hz : DifferentiableAt ℝ z y) (hw : DifferentiableAt ℝ w y) (hz0 : z y ≠ 0) (hw0 : w y ≠ 0) :
    gaugedFlat w (gaugedFlat z f) y = gaugedFlat (fun x => z x * w x) f y := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugedFlat]
    rw [spinorSMul_spinorSMul (by simp), mul_inv]
  · simp only [gaugedFlat]
    rw [(hz.hasFDerivAt.fun_mul hw.hasFDerivAt).fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (z y * w y)⁻¹ * (z y * fderiv ℝ w y (Pi.single i 1) +
        w y * fderiv ℝ z y (Pi.single i 1)) =
      (z y)⁻¹ * fderiv ℝ z y (Pi.single i 1) + (w y)⁻¹ * fderiv ℝ w y (Pi.single i 1) by
        field_simp; ring, Complex.add_im]
    ring

/-- The image under a constant one. -/
theorem gaugedFlat_one (f : (Fin 3 → ℝ) → C₇) (y : Fin 3 → ℝ) :
    gaugedFlat (fun _ => 1) f y = f y := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [gaugedFlat, spinorSMul]
  · simp [gaugedFlat]

/-- **A configuration from its field in the unitary gauge**: it is the image of the constant
solution plus that field under the inverse of its phase. -/
theorem eq_gaugedFlat_unitaryField (r : ℝ) {f : (Fin 3 → ℝ) → C₇} {y : Fin 3 → ℝ}
    (hf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun x => (f x).1) z)
    (hy : ∀ᶠ z in 𝓝 y, alphaSq (f z).1 ≠ 0) :
    f y = gaugedFlat (fun z => (unitaryPhase (f z).1)⁻¹)
      (addReference r (unitaryField r (fun z => (f z).1) fun z => (f z).2)) y := by
  set P : (Fin 3 → ℝ) → ℂ := fun z => unitaryPhase (f z).1
  have hP0 : ∀ᶠ z in 𝓝 y, P z ≠ 0 := hy.mono fun z hz h0 => by
    have := norm_unitaryPhase hz
    simp [P] at h0
    simp [h0] at this
  obtain ⟨h1, h2⟩ := unitaryField_eq_gauge r (fun z => (f z).2) hf.self_of_nhds hy.self_of_nhds
  have hPd : DifferentiableAt ℝ P y :=
    (((contDiffAt_unitaryPhase hy.self_of_nhds).differentiableAt (by simp)).comp y
      hf.self_of_nhds :)
  have hval : addReference r (unitaryField r (fun z => (f z).1) fun z => (f z).2) y =
      gaugedFlat P f y := Prod.ext h1 (funext h2)
  have hid : (fun z => P z * (P z)⁻¹) =ᶠ[𝓝 y] fun _ => 1 :=
    hP0.mono fun z hz => mul_inv_cancel₀ hz
  rw [gaugedFlat_congr (z := fun z => (P z)⁻¹) (f' := gaugedFlat P f) EventuallyEq.rfl hval,
    gaugedFlat_gaugedFlat f hPd (hPd.fun_inv hP0.self_of_nhds) hP0.self_of_nhds
      (inv_ne_zero hP0.self_of_nhds), gaugedFlat_congr hid rfl, gaugedFlat_one]

/-- The image by a phase. -/
theorem gaugedFlat_exp {θ : (Fin 3 → ℝ) → ℝ} (f : (Fin 3 → ℝ) → C₇) {y : Fin 3 → ℝ}
    (hθ : DifferentiableAt ℝ θ y) :
    gaugedFlat (fun x => Complex.exp (θ x * Complex.I)) f y =
      (phaseRotate (Real.cos (θ y)) (Real.sin (θ y)) (f y).1,
        fun i => (f y).2 i + 2 * fderiv ℝ θ y (Pi.single i 1)) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugedFlat]
    rw [← Complex.exp_neg, spinorSMul_single]
    simp [Complex.exp_re, Complex.exp_im]
  · simp only [gaugedFlat]
    have hd : HasFDerivAt (fun x => Complex.exp (θ x * Complex.I)) _ y :=
      ((Complex.ofRealCLM.hasFDerivAt.comp y hθ.hasFDerivAt).mul_const Complex.I).cexp
    rw [hd.fderiv, ← Complex.exp_neg]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    simp

/-- **Gauge images of the constant solution solve the equations.** -/
theorem seibergWittenAt_gaugedFlat_const {r : ℝ} (hr : 0 ≤ r)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} {y : Fin 3 → ℝ}
    (hη : ∀ k, η y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {O : Set (Fin 3 → ℝ)} (hO : IsOpen O) (hy : y ∈ O) {z : (Fin 3 → ℝ) → ℂ}
    (hz : ContDiffOn ℝ ∞ z O) (hz1 : ∀ x ∈ O, ‖z x‖ = 1) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
      (gaugedFlat z (addReference r 0) y,
        fun i => fderiv ℝ (gaugedFlat z (addReference r 0)) y (Pi.single i 1)) = 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO y hy
  obtain ⟨θ, hθ, hexp, -⟩ := PeriodicPhase.exists_phase Metric.isOpen_ball
    (convex_ball y ρ) (hz.mono hball) fun x hx => hz1 x (hball hx)
  have hb : Metric.ball y ρ ∈ 𝓝 y := Metric.ball_mem_nhds y hρ
  set c : ℍ[ℝ] := ((2 * √r : ℝ) : ℍ[ℝ])
  set F : (Fin 3 → ℝ) → C₇ := fun x => (phaseRotate (Real.cos (θ x)) (Real.sin (θ x)) c,
    fun i => 2 * fderiv ℝ θ x (Pi.single i 1))
  have hev : gaugedFlat z (addReference r 0) =ᶠ[𝓝 y] F := by
    filter_upwards [eventually_eventually_nhds.2 hb] with x hx
    rw [gaugedFlat_congr (eventually_of_mem hx hexp) rfl,
      gaugedFlat_exp _ ((hθ.differentiableOn (by simp)).differentiableAt hx)]
    simp [F, addReference, c]
  rw [hev.eq_of_nhds, hev.fderiv_eq]
  have hat := hθ.contDiffAt hb
  have hθd := (hat.differentiableAt (by simp)).hasFDerivAt
  have hθ2 := ((hat.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
    one_ne_zero).hasFDerivAt
  set d := fun k => fderiv ℝ θ y (Pi.single k 1)
  set dp : Fin 3 → ℝ := fun k => -Real.sin (θ y) * d k
  set dq : Fin 3 → ℝ := fun k => Real.cos (θ y) * d k
  have h1 : HasFDerivAt (fun x => phaseRotate (Real.cos (θ x)) (Real.sin (θ x)) c)
      ((-Real.sin (θ y) • fderiv ℝ θ y).smulRight c +
        (Real.cos (θ y) • fderiv ℝ θ y).smulRight (phaseRotate 0 1 c)) y := by
    have e : (fun x => phaseRotate (Real.cos (θ x)) (Real.sin (θ x)) c) =
        fun x => Real.cos (θ x) • c + Real.sin (θ x) • phaseRotate 0 1 c := funext fun x => by
      ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul] <;> simp [phaseRotate, c]
    rw [e]
    exact (hθd.cos.smul_const c).add (hθd.sin.smul_const (phaseRotate 0 1 c))
  have h2 : HasFDerivAt (fun (x : Fin 3 → ℝ) (i : Fin 3) => 2 * fderiv ℝ θ x (Pi.single i 1))
      (ContinuousLinearMap.pi fun i =>
        (2 : ℝ) • (fderiv ℝ (fderiv ℝ θ) y).flip (Pi.single i 1)) y :=
    hasFDerivAt_pi.2 fun i => by
      simpa using ((hθ2.clm_apply (hasFDerivAt_const (Pi.single i 1 : Fin 3 → ℝ) y)).const_mul 2)
  have hsol := seibergWittenAt_phaseRotate (r := r) y hη
    (p := Real.cos (θ y)) (q := Real.sin (θ y)) (dp := dp) (dq := dq)
    (Real.cos_sq_add_sin_sq _) (fun k => by simp [dp, dq]; ring) (ψ := c) (a := 0) (d := fun _ => 0)
    (b := 0) (b' := fun k l => 2 * fderiv ℝ (fderiv ℝ θ) y (Pi.single k 1) (Pi.single l 1))
    (fun k l => by
      have hs := hat.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      simp [hs.eq (Pi.single l 1) (Pi.single k 1)])
    ((seibergWittenAt_flat_eq_zero_iff y hη _ _ _ _).2 (by
      simp [covDeriv, c, mul_pow, Real.sq_sqrt hr]
      norm_num))
  have hF : HasFDerivAt F _ y := h1.prodMk h2
  rw [hF.fderiv]
  convert hsol using 2
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_))
    (funext fun i => Prod.ext ?_ (funext fun l => ?_))
  · have hu : Real.cos (θ y) * dq i - Real.sin (θ y) * dp i = d i := by
      simp only [dp, dq]
      linear_combination d i * Real.cos_sq_add_sin_sq (θ y)
    simp [F, hu, d]
  · show (-Real.sin (θ y) * d i) • c + (Real.cos (θ y) * d i) • phaseRotate 0 1 c =
      phaseRotate (Real.cos (θ y)) (Real.sin (θ y)) 0 + phaseRotate (dp i) (dq i) c
    ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul] <;> simp [phaseRotate, c, dp, dq, d]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- **The reading of a gauge image** is the gauge image of the reading. -/
theorem IsRotatedFlatRegion.flatReading_gaugeField (h : IsRotatedFlatRegion he u U)
    {Φ : (Fin 3 → ℝ) → M} {y : Fin 3 → ℝ} (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I Φ y)
    (hΦU : Φ y ∈ U)
    (hΦd : ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {g : M → ℂ} (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (Φ y)) (c : M → C₇) :
    flatReading he u (gaugeField he u g c) (Φ y) =
      gaugedFlat (fun z => g (Φ z)) (fun z => flatReading he u c (Φ z)) y := by
  obtain ⟨hA, hdet⟩ := axisTurn_orthogonal (h.direction_two _ hΦU) (h.sum_direction_sq _ hΦU)
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugeField, gaugedFlat, flatReading]
    rw [rotQ_spinorSMul hA hdet, axisTurn_mulVec (h.direction_two _ hΦU) (h.sum_direction_sq _ hΦU)]
  have hD : fderiv ℝ (fun z => g (Φ z)) y (Pi.single i 1) =
      ∑ k, axisTurn (direction he u (Φ y)) i k • frameDeriv e k g (Φ y) := by
    rw [← mfderiv_eq_fderiv, show (fun z => g (Φ z)) = g ∘ Φ from rfl, mfderiv_comp y hg hΦ]
    refine (congrArg (mfderiv I 𝓘(ℝ, ℂ) g (Φ y)) (hΦd i)).trans ?_
    simp only [flatField, map_sum, map_smul]
    rfl
  simp only [gaugedFlat, hD]
  simp only [gaugeField, flatReading, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- A configuration whose reading solves the equations of flat space solves the equations. -/
theorem IsRotatedFlatRegion.seibergWittenAt_eq_zero [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (h : IsRotatedFlatRegion he u U)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    {w : M → C₇} (hw : ContMDiffOn I 𝓘(ℝ, C₇) ∞ w U) {y : Fin 3 → ℝ} (hy : y ∈ O)
    (hη₀ : ∀ k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      η (Φ y) ![flatField he u (k + 1) (Φ y), flatField he u (k + 2) (Φ y)])
    (h0 : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y (flatReading he u w (Φ y),
      fun i => fderiv ℝ (fun z => flatReading he u w (Φ z)) y (Pi.single i 1)) = 0) :
    seibergWittenAt he u η (Φ y) (w (Φ y), fun i => frameDeriv e i w (Φ y)) = 0 := by
  rw [h.seibergWittenAt_flatReading hu hu0 hO hΦ hΦU hΦd hw hy hη₀] at h0
  obtain ⟨hA, -⟩ := axisTurn_orthogonal (h.direction_two _ (hΦU hy))
    (h.sum_direction_sq _ (hΦU hy))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  refine Prod.ext (rotQ_injective hA (h1.trans (rotQ_zero _).symm)) ?_
  have h3 := congrArg ((axisTurn (direction he u (Φ y)))ᵀ *ᵥ ·) h2
  simpa [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hA] using h3

/-- The reading of the constant solution. -/
theorem flatReading_const (c : ℝ) (x : M) :
    flatReading he u (fun _ => (((c : ℝ) : ℍ[ℝ]), 0)) x = ((c : ℍ[ℝ]), 0) :=
  Prod.ext (rotQ_coe _ c) (by simp [flatReading])

/-- The reading is affine. -/
theorem flatReading_combination (a b : ℝ) (p q : M → C₇) (x : M) :
    flatReading he u (fun z => a • p z + b • q z) x =
      a • flatReading he u p x + b • flatReading he u q x := by
  refine Prod.ext ?_ ?_
  · simp only [flatReading, Prod.fst_add, Prod.smul_fst, rotQ_add, rotQ_smul]
  · simp only [flatReading, Prod.snd_add, Prod.smul_snd, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- The square is at most four times the norm's. -/
theorem pairing_le_norm_sq (u : C₇) : pairing u u ≤ 4 * ‖u‖ ^ 2 := by
  have h1 : u.1.re * u.1.re + u.1.imI * u.1.imI + u.1.imJ * u.1.imJ + u.1.imK * u.1.imK =
      ‖u.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    simp
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le u) 2
  have h3 : ∀ k, u.2 k * u.2 k ≤ ‖u‖ ^ 2 := fun k => by
    rw [← pow_two, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u.2 k).trans (norm_snd_le u)) 2
  simp only [pairing, Fin.sum_univ_three, h1]
  linarith [h3 0, h3 1, h3 2]

/-- The turn of a configuration is linear in the direction. -/
private theorem exists_turn : ∃ L₀ L₁ L₂ : C₇ →L[ℝ] C₇, ∀ (n : Fin 3 → ℝ) (w : C₇),
    (rotQ (axisTurn n) w.1, axisTurn n *ᵥ w.2) = n 0 • L₀ w + n 1 • L₁ w + L₂ w := by
  refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun w => (imQ ![w.1.imI, w.1.imJ, 0], ![w.2 0, w.2 1, 0])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ },
    LinearMap.toContinuousLinearMap
      { toFun := fun w => (imQ ![w.1.imJ, -w.1.imI, 0], ![w.2 1, -w.2 0, 0])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ },
    LinearMap.toContinuousLinearMap
      { toFun := fun w => ((w.1.re : ℍ[ℝ]) + imQ ![0, 0, w.1.imK], ![0, 0, w.2 2])
        map_add' := fun v w => ?_, map_smul' := fun c w => ?_ }, fun n w => ?_⟩
  case refine_7 =>
    refine Prod.ext ?_ (funext fun i => ?_)
    · ext <;> simp [rotQ, axisTurn, imVec, Matrix.mulVec, dotProduct, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK, Fin.sum_univ_three]
      all_goals ring
    · fin_cases i <;> simp [axisTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      all_goals ring
  all_goals
    refine Prod.ext ?_ (funext fun i => ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      all_goals ring
    · fin_cases i <;> simp
      all_goals ring

/-- **The bound of a reading** by the configuration and its derivatives. -/
theorem exists_energyDensity_flatReading_le (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Fin 3 → (x : M) → TangentSpace I x)
      (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (U : Set M),
      IsRotatedFlatRegion he u U → ∀ (Φ : (Fin 3 → ℝ) → M) (y : Fin 3 → ℝ), Φ y ∈ U →
      MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I Φ y →
      (∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) →
      ∀ (K : ℝ), 0 ≤ K → (∀ k, ‖fderiv ℝ (fun z => direction he u (Φ z)) y (Pi.single k 1)‖ ≤ K) →
      ∀ p : M → C₇, MDifferentiableAt I 𝓘(ℝ, C₇) p (Φ y) →
        energyDensity (fun z => flatReading he u p (Φ z)) y ≤ C * (1 + K) ^ 2 *
          ‖((p (Φ y), fun i => frameDeriv e i p (Φ y)) : C₇ × (Fin 3 → C₇))‖ ^ 2 := by
  obtain ⟨L₀, L₁, L₂, hL⟩ := exists_turn
  set S := ‖L₀‖ + ‖L₁‖ + ‖L₂‖
  refine ⟨4 + 3 * (4 * (3 * S) ^ 2), by positivity,
    fun e he u U h Φ y hx hΦ hΦd K hK hn p hp => ?_⟩
  set J := ‖((p (Φ y), fun i => frameDeriv e i p (Φ y)) : C₇ × (Fin 3 → C₇))‖
  set x := Φ y
  set n := fun z => direction he u (Φ z)
  have hnd : DifferentiableAt ℝ n y := mdifferentiableAt_iff_differentiableAt.1
    (((h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt
      (by simp)).comp y hΦ)
  have hpd : DifferentiableAt ℝ (fun z => p (Φ z)) y :=
    mdifferentiableAt_iff_differentiableAt.1 (hp.comp y hΦ)
  have hn1 : ∀ j, |n y j| ≤ 1 := fun j => (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (f := fun i => n y i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (h.sum_direction_sq x hx).le)
  have hA1 : ∀ k i, |axisTurn (n y) k i| ≤ 1 := fun k i => by
    fin_cases k <;> fin_cases i <;> simp [axisTurn, abs_neg] <;> exact hn1 _
  have hpJ : ‖p x‖ ≤ J := norm_fst_le ((p x, fun i => frameDeriv e i p x) : C₇ × (Fin 3 → C₇))
  have hdJ : ∀ i, ‖frameDeriv e i p x‖ ≤ J := fun i =>
    (norm_le_pi_norm (fun j => frameDeriv e j p x) i).trans
      (norm_snd_le ((p x, fun j => frameDeriv e j p x) : C₇ × (Fin 3 → C₇)))
  have hS : 0 ≤ S := by positivity
  have hJ : 0 ≤ J := norm_nonneg _
  have hW : (fun z => flatReading he u p (Φ z)) =
      fun z => n z 0 • L₀ (p (Φ z)) + n z 1 • L₁ (p (Φ z)) + L₂ (p (Φ z)) :=
    funext fun z => hL _ _
  have hd : ∀ k, ‖fderiv ℝ (fun z => flatReading he u p (Φ z)) y (Pi.single k 1)‖ ≤
      (1 + K) * (3 * S * J) := fun k => by
    have hfd : ‖fderiv ℝ (fun z => p (Φ z)) y (Pi.single k 1)‖ ≤ 3 * J := by
      rw [← mfderiv_eq_fderiv, show (fun z => p (Φ z)) = p ∘ Φ from rfl, mfderiv_comp y hp hΦ]
      refine le_of_eq_of_le (congrArg (‖·‖) ((congrArg (mfderiv I 𝓘(ℝ, C₇) p x) (hΦd k)).trans
        (show _ = ∑ i, axisTurn (n y) k i • frameDeriv e i p x by
          simp only [flatField, map_sum, map_smul]; rfl))) ?_
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
        (show ∑ _i : Fin 3, J = 3 * J by simp))
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hA1 k i)).trans (hdJ i)
    have hnj : ∀ j, HasFDerivAt (fun z => n z j)
        ((ContinuousLinearMap.proj j).comp (fderiv ℝ n y)) y := fun j =>
      (hasFDerivAt_pi'.1 hnd.hasFDerivAt) j
    have hD : HasFDerivAt (fun z => n z 0 • L₀ (p (Φ z)) + n z 1 • L₁ (p (Φ z)) + L₂ (p (Φ z)))
        _ y :=
      (((hnj 0).smul (L₀.hasFDerivAt.comp y hpd.hasFDerivAt)).fun_add
        ((hnj 1).smul (L₁.hasFDerivAt.comp y hpd.hasFDerivAt))).fun_add
          (L₂.hasFDerivAt.comp y hpd.hasFDerivAt)
    rw [hW, hD.fderiv]
    set v := fderiv ℝ (fun z => p (Φ z)) y (Pi.single k 1)
    set c := fderiv ℝ n y (Pi.single k 1)
    have hc : ∀ j, |c j| ≤ K := fun j =>
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm c j)).trans (hn k)
    have hb : ∀ (a : ℝ) (L : C₇ →L[ℝ] C₇) (q : C₇) (A Q : ℝ), |a| ≤ A → ‖q‖ ≤ Q →
        ‖a • L q‖ ≤ A * (‖L‖ * Q) := fun a L q A Q ha hq => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ha ((L.le_opNorm q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg L)))
        (norm_nonneg _) ((abs_nonneg a).trans ha)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Function.comp_apply]
    refine (norm_add₃_le).trans ?_
    have t0 := (norm_add_le _ _).trans (add_le_add (hb _ L₀ v _ _ (hn1 0) hfd)
      (hb (c 0) L₀ (p x) _ _ (hc 0) hpJ))
    have t1 := (norm_add_le _ _).trans (add_le_add (hb _ L₁ v _ _ (hn1 1) hfd)
      (hb (c 1) L₁ (p x) _ _ (hc 1) hpJ))
    have t2 := (L₂.le_opNorm v).trans (mul_le_mul_of_nonneg_left hfd (norm_nonneg L₂))
    refine (add_le_add_three t0 t1 t2).trans ?_
    nlinarith [mul_nonneg (norm_nonneg L₂) hJ, mul_nonneg (mul_nonneg hK (norm_nonneg L₂)) hJ,
      mul_nonneg (mul_nonneg hK (norm_nonneg L₀)) hJ,
      mul_nonneg (mul_nonneg hK (norm_nonneg L₁)) hJ]
  have h0 : pairing (flatReading he u p x) (flatReading he u p x) ≤ 4 * J ^ 2 :=
    (h.pairing_flatReading p hx).trans_le ((pairing_le_norm_sq _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpJ 2) (by norm_num)))
  have hk := fun k => (pairing_le_norm_sq _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd k) 2)
      (by norm_num : (0 : ℝ) ≤ 4))
  simp only [energyDensity, Fin.sum_univ_three]
  nlinarith [hk 0, hk 1, hk 2, mul_nonneg hK (sq_nonneg J), mul_nonneg (sq_nonneg K) (sq_nonneg J)]

end Cylinder

end SeibergWitten

end
