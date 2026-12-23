/-
The energy of the connection zero along a path of metrics and one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorChange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth
import Canon.Lemmas.SeibergWitten.LargeField.VacuumPath

/-!
# The energy of the connection zero along a path

The metric of a three-manifold and a one-form depend on the time; near the zeros of the curl of the
one-form they change by constant factors only.  Off the zeros, the connections of the vacua at
different times differ by a smooth family of one-forms, and the change of these one-forms along the
curl is given by the change of the metric, up to a divergence.  So the energy of the connection zero
is differentiable in the time, and its derivative is an integral over the vacua at this time.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_isVacuumData_change`: the curvatures of the vacua at
  different times.
* `FurtherProofs.MonopoleKnot.DataPath.contDiff_integral_sub_starCurvature_zero`: the energy of
  the connection zero and its derivative.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.LargeField Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (P : DataPath Y) {l : ℝ → Y → Fin 3 → ℝ}
  (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2)
  (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k)
  (h0 : ∀ t y, P.form t y = 0 → ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      l s z = μ s • l 0 z ∧ ∀ i, P.frame s i z = μ s • P.frame 0 i z)

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hl hdl h0 in
/-- Near the zeros the frames and the perturbations change by constant factors. -/
theorem exists_form_eq_sq_smul (t : ℝ) {y : Y} (hy : P.form t y = 0) : ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y,
    ∀ s, 0 < μ s ∧ frameMatrix (P.isLocalFrameOn t) (P.frame s) z =
      μ s • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ P.form s z = μ s ^ 2 • P.form t z := by
  obtain ⟨μ, hμ⟩ := h0 t y hy
  have hμt : μ t ≠ 0 := fun h => by
    have h1 := (hμ.self_of_nhds t).2 0
    rw [h, zero_smul] at h1
    exact ((P.isLocalFrameOn t).linearIndependent (mem_univ y)).ne_zero 0 h1
  have h1 : ∀ᶠ z in 𝓝 y, ∀ s, frameMatrix (P.isLocalFrameOn t) (P.frame s) z =
      (μ s / μ t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ l s z = (μ s / μ t) • l t z := by
    filter_upwards [hμ] with z hz s
    have h2 {V : Type} [AddCommGroup V] [Module ℝ V] {a b c : V} (ha : a = μ s • c)
        (hb : b = μ t • c) : a = (μ s / μ t) • b := by
      rw [ha, hb, smul_smul, div_mul_cancel₀ _ hμt]
    refine ⟨Matrix.ext fun i j => ?_, h2 (hz s).1 (hz t).1⟩
    rw [← frameMatrix_self (P.isLocalFrameOn t) z]
    exact (congrArg ((P.isLocalFrameOn t).coeff j z) (h2 ((hz s).2 i) ((hz t).2 i))).trans
      (map_smul ..)
  refine ⟨fun s => μ s / μ t, ?_⟩
  filter_upwards [h1.eventually_nhds] with z hz s
  refine ⟨?_, (hz.self_of_nhds s).1, funext fun k => ?_⟩
  · have h2 := P.det_frameMatrix_pos s t z
    rw [(hz.self_of_nhds s).1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h2
    exact (Odd.pow_pos_iff (by decide)).1 h2
  · rw [← hdl, frameCurl_of_frameMatrix (he := P.isLocalFrameOn t)
      (IsSmoothFunctionFamily.contMDiff hl t) (hz.mono fun z hz => (hz s).1)
        (hz.mono fun z hz => (hz s).2), hdl, sq]
    rfl

variable {A : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
  (hA : ∀ t, IsVacuumData (P.isLocalFrameOn t) (P.datum t).field (P.form t) (A t) (τ t))

include hl hdl h0 hA in
/-- **The curvatures of the vacua at different times** differ by the curls of one-forms `c s`, whose
change is given by the change of the metric, up to a divergence. -/
theorem exists_isVacuumData_change (t : ℝ) : ∃ (c : ℝ → Y → Fin 3 → ℝ) (X : Fin 3 → Y → ℝ),
    IsSmoothFunctionFamily c ∧ (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (X k)) ∧ ∀ y, P.form t y ≠ 0 →
      (∀ s η, frameRatio (P.isLocalFrameOn t) (P.frame s) y *
        ((frameMatrix (P.isLocalFrameOn t) (P.frame s) y *ᵥ η) ⬝ᵥ
          (A s y - starCurvature (P.isLocalFrameOn s) (P.datum s).field 0 y)) =
        η ⬝ᵥ (A t y - starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) +
          frameRatio (P.isLocalFrameOn t) (P.frame s) y *
            ((frameMatrix (P.isLocalFrameOn t) (P.frame s) y *ᵥ η) ⬝ᵥ
              fun k => frameCurl (P.isLocalFrameOn s) (fun i y => c s y i) k y)) ∧
      HasDerivAt (fun s => frameRatio (P.isLocalFrameOn t) (P.frame s) y *
        (P.form s y ⬝ᵥ c s y)) (4 * (-(1 / 2) * ∑ j, ∑ k, P.strain t y j k * τ t y j k +
          ∑ k, (frameDeriv (P.frame t) k (X k) y +
            frameDivergence (P.isLocalFrameOn t) k y * X k y))) t := by
  have hf := P.isLocalFrameOn
  have hB (i j : Fin 3) : IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (P.frame s) y i j :=
    P.contMDiff_frameMatrix t i j
  have hdir := SeibergWitten.contMDiff_direction (hf t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn (y : Y) := dotProduct_direction_self (hf t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  have hu (s : ℝ) : SeibergWitten.direction (hf s) (P.datum s).field =
      SeibergWitten.direction (hf t) (P.datum t).field :=
    funext fun y => (direction_datum s y).trans (direction_datum t y).symm
  have hdiv (s : ℝ) (y : Y) : FrameHodge.codifferential (hf s) (fun i y => P.form s y i) y = 0 := by
    simp only [← hdl]
    exact FrameHodge.codifferential_frameCurl (hf s) (IsSmoothFunctionFamily.contMDiff hl s) y
  have hz (t : ℝ) {y : Y} (hy : P.form t y = 0) (s : ℝ) : P.form s y = 0 := by
    obtain ⟨μ, hμ⟩ := exists_form_eq_sq_smul P hl hdl h0 t hy
    rw [(hμ.self_of_nhds s).2.2, hy, smul_zero]
  obtain ⟨g, c, hg, hc, hgt, hgc, hvac⟩ := exists_isVacuumAt_mul (hf := hf) (t := t) hB
    P.contMDiff_form (u := fun s => (P.datum s).field) hdir hn hu hdiv
      (fun s y hy hs => hy (hz s hs t)) fun y hy => exists_form_eq_sq_smul P hl hdl h0 t hy
  have hex (y : Y) (hy : P.form t y ≠ 0) :
      ∃ x, IsVacuumAt (hf t) (P.datum t).field (P.form t) x y := by
    obtain ⟨a, φ, -, -, h⟩ := exists_isVacuumAt (W := ℝ) (w := 0)
      (isFrameFamily_const (hf t)) (isSmoothFunctionFamily_const hdir) (fun _ => hn)
      (isSmoothFunctionFamily_const (IsSmoothFunctionFamily.contMDiff P.contMDiff_form t))
      (fun _ => hdiv t) hy
    exact ⟨_, h.self_of_nhds⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → Y → ℝ, ∀ k y, X k y = (1 / 8 * frameTurn hf t k y -
      1 / 2 * (imQ (Pi.single k 1) * deriv (fun s => g s y) t).re) * ‖imQ (P.form t y)‖ :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨c, X, hc, fun k y => ?_, fun y hy => ?_⟩
  · by_cases hy : P.form t y = 0
    · obtain ⟨μ, hμ⟩ := exists_form_eq_sq_smul P hl hdl h0 t hy
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hμ, hgc y hy] with z h1 h2
      have h3 {i j : Fin 3} (hij : i ≠ j) : frameSpeed hf t i j z = 0 := by
        simp [frameSpeed, (h1 _).2.1, Matrix.one_apply_ne hij]
      have h5 (c : ℝ) : (c : ℍ[ℝ]) = c • 1 := Algebra.algebraMap_eq_smul_one c
      have h4 : HasDerivAt (fun s => g s z)
          (deriv (fun s => frameMatrix (hf t) (P.frame s) z 0 0) t • (1 : ℍ[ℝ])) t :=
        (((hB 0 0).differentiableAt z t).hasDerivAt.smul_const
          (1 : ℍ[ℝ])).congr_of_eventuallyEq (.of_forall fun s => (h2 s).2.trans (h5 _))
      rw [hX, h4.deriv, frameTurn, h3 (by simp), h3 (by simp)]
      simp [imQ_re]
    · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => ‖imQ (P.form t y)‖) y :=
        ContDiffAt.comp_contMDiffAt (f := fun y => imQ (P.form t y))
          (contDiffAt_norm ℝ (imQ_eq_zero.not.2 hy)) (imQCLM.contMDiff.comp
            (IsSmoothFunctionFamily.contMDiff P.contMDiff_form t)).contMDiffAt
      have h2 (q : ℍ[ℝ]) : q.re = innerSL ℝ 1 q := by simp [Quaternion.inner_def]
      have h2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
          fun y => (imQ (Pi.single k 1) * deriv (fun s => g s y) t).re :=
        ((innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          contMDiff_const (hg.deriv.contMDiff t))).congr fun y => h2 _
      exact ((((contMDiff_const.mul (contMDiff_frameTurn hB k)).sub
        (contMDiff_const.mul h2)).contMDiffAt).mul h1).congr_of_eventuallyEq
          (.of_forall fun y => hX k y)
  obtain ⟨x, hx⟩ := hex y hy
  have h1 (s : ℝ) := hvac y hy x hx s
  have hs (s : ℝ) : P.form s y ≠ 0 := fun hs => hy (hz s hs t)
  constructor
  · intro s η
    rw [← (hA s).starCurvature_eq (hs s) (h1 s), ← (hA t).starCurvature_eq hy hx]
    exact frameRatio_mul_dotProduct_starCurvature (hf t) (hf s) hx.isSmoothField.1
      (hc.contMDiff s) (P.det_frameMatrix_pos s t y) η
  have hψ : IsSmoothFunctionFamily fun s z => g s z * x.2 z := isSmoothFunctionFamily_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg (isSmoothFunctionFamily_const hx.isSmoothField.2)
  have h2 : ∀ᶠ z in 𝓝 y, ∀ k, X k z = 1 / 8 * (frameTurn hf t k z * ‖g t z * x.2 z‖ ^ 2) -
      1 / 2 * ⟪g t z * x.2 z, imQ (Pi.single k 1) * deriv (fun s => g s z * x.2 z) t⟫ := by
    filter_upwards [hx.spinorVector_eq] with z h3 k
    rw [hX, ← h3, norm_imQ_spinorVector (hn z), hgt, one_mul,
      ((hg.differentiableAt z t).hasDerivAt.mul_const (x.2 z)).deriv, ← mul_assoc (imQ _),
      inner_mul_self_left]
    ring
  have h3 := hasDerivAt_functionalChange_spinor hf hB (P.det_frameMatrix_pos · t) hdir hn
    hx.isSmoothField.1 hψ (by simpa only [hgt, one_mul] using hx.dirac_eq_zero.self_of_nhds) h2
  simp only [hgt, one_mul] at h3
  refine ((h3.const_mul 4).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · have h4 := four_mul_functionalChange (hf t) (hf s) (hu s) (z := (x.1, fun z => g s z * x.2 z))
      ⟨hx.isSmoothField.1, hψ.contMDiff s⟩ (P.det_frameMatrix_pos s t y)
        (h1 s).dirac_eq_zero.self_of_nhds
    have h5 := (h1 s).spinorVector_eq.self_of_nhds
    dsimp only at h4 h5
    rw [hu s] at h5
    rw [h5] at h4
    exact h4.symm
  · simp only [(hA t).inner_eq hy hx]
    rfl

/-- The curvature of the connection zero is integrable. -/
theorem integrable_starCurvature_zero (t : ℝ) : Integrable
    (starCurvature (P.isLocalFrameOn t) (P.datum t).field 0) (frameVolume (P.frame t)) :=
  Integrable.of_eval fun k => integrable_frameVolume (P.isLocalFrameOn t)
    ((isSmoothFunctionFamily_starCurvature (a := fun _ => 0) (SeibergWitten.contMDiff_direction
      (P.isLocalFrameOn t) (P.datum t).field (P.datum t).contMDiff_field (P.datum t).field_ne_zero)
        contMDiff_const k).contMDiff 0).continuous

include hl hdl h0 hA in
/-- **The energy of the connection zero**, in the frame at the time `t`. -/
theorem exists_integral_sub_starCurvature_eq {t : ℝ}
    (hAt : Integrable (A t) (frameVolume (P.frame t)))
    (hz : ∀ᵐ y ∂frameVolume (P.frame t), P.form t y ≠ 0) : ∃ D : ℝ → Y → ℝ,
    IsSmoothFunctionFamily D ∧ (∀ s, Integrable (A s) (frameVolume (P.frame s))) ∧
    (∀ s, ∫ y, l s y ⬝ᵥ (A s y - starCurvature (P.isLocalFrameOn s) (P.datum s).field 0 y)
        ∂frameVolume (P.frame s) =
      ∫ y, (frameMatrix (P.isLocalFrameOn s) (P.frame t) y *ᵥ l s y) ⬝ᵥ
          (A t y - starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y)
            ∂frameVolume (P.frame t) +
        ∫ y, D s y ∂frameVolume (P.frame t)) ∧
    ∫ y, deriv (fun s => D s y) t ∂frameVolume (P.frame t) =
      -2 * ∫ y, ∑ j, ∑ k, P.strain t y j k * τ t y j k ∂frameVolume (P.frame t) := by
  obtain ⟨c, X, hc, hX, h⟩ := exists_isVacuumData_change P hl hdl h0 hA t
  have hf := P.isLocalFrameOn
  have hB (i j : Fin 3) : IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (P.frame s) y i j :=
    P.contMDiff_frameMatrix t i j
  have hr : IsSmoothFunctionFamily fun s y => frameRatio (hf t) (P.frame s) y :=
    contMDiff_frameRatio_family (hf t) (P.det_frameMatrix_pos · t) hB
  set W : ℝ → Y → Fin 3 → ℝ := fun s y => A s y - starCurvature (hf s) (P.datum s).field 0 y
  have hWt : Integrable (W t) (frameVolume (P.frame t)) :=
    hAt.sub (integrable_starCurvature_zero P t)
  -- one-forms in the frame at the time `t`
  have h1 {η : ℝ → Y → Fin 3 → ℝ} (hη : IsSmoothFunctionFamily η) (s : ℝ) :
      (fun y => frameRatio (hf t) (P.frame s) y • (η s y ⬝ᵥ W s y)) =ᵐ[frameVolume (P.frame t)]
        fun y => (frameMatrix (hf s) (P.frame t) y *ᵥ η s y) ⬝ᵥ W t y +
          frameRatio (hf t) (P.frame s) y •
            (η s y ⬝ᵥ fun k => frameCurl (hf s) (fun i y => c s y i) k y) := by
    filter_upwards [hz] with y hy
    have h2 := (h y hy).1 s (frameMatrix (hf s) (P.frame t) y *ᵥ η s y)
    rwa [Matrix.mulVec_mulVec, P.frameMatrix_mul, frameMatrix_self, Matrix.one_mulVec] at h2
  have h2 {η : ℝ → Y → Fin 3 → ℝ} (hη : IsSmoothFunctionFamily η) (s : ℝ) :
      Integrable (fun y => (frameMatrix (hf s) (P.frame t) y *ᵥ η s y) ⬝ᵥ W t y)
        (frameVolume (P.frame t)) :=
    integrable_dotProduct ((isSmoothFunctionFamily_mulVec P hη t).contMDiff s).continuous hWt
  have h3 {η : ℝ → Y → Fin 3 → ℝ} (hη : IsSmoothFunctionFamily η) (s : ℝ) :
      Integrable (fun y => η s y ⬝ᵥ fun k => frameCurl (hf s) (fun i y => c s y i) k y)
        (frameVolume (P.frame s)) :=
    integrable_frameVolume (hf s) ((hη.contMDiff s).continuous.dotProduct
      (FrameHodge.contMDiff_frameCurl_pi (hf s) (hc.contMDiff s)).continuous)
  have h4 {η : ℝ → Y → Fin 3 → ℝ} (hη : IsSmoothFunctionFamily η) (s : ℝ) :
      Integrable (fun y => η s y ⬝ᵥ W s y) (frameVolume (P.frame s)) :=
    (integrable_frameVolume_iff_frameRatio_smul (hf t) (hf s)).2 (((h2 hη s).add
      ((integrable_frameVolume_iff_frameRatio_smul (hf t) (hf s)).1 (h3 hη s))).congr
        (h1 hη s).symm)
  have h5 : IsSmoothFunctionFamily fun s y =>
      frameRatio (hf t) (P.frame s) y * (P.form s y ⬝ᵥ c s y) :=
    ContMDiff.mul hr (.sum fun k _ => (contMDiff_pi_space.1 P.contMDiff_form k).mul
      (contMDiff_pi_space.1 hc k))
  refine ⟨_, h5, fun s => ?_, fun s => ?_, ?_⟩
  · have h6 (k : Fin 3) := h4 (η := fun _ _ => Pi.single k 1) contMDiff_const s
    have h7 : Integrable (W s) (frameVolume (P.frame s)) :=
      Integrable.of_eval fun k => by simpa only [single_one_dotProduct] using h6 k
    exact (h7.add (integrable_starCurvature_zero P s)).congr
      (.of_forall fun y => sub_add_cancel _ _)
  · rw [integral_frameVolume_eq_integral_frameRatio_smul (hf t) (hf s), integral_congr_ae (h1 hl s),
      integral_add (h2 hl s) ((integrable_frameVolume_iff_frameRatio_smul (hf t) (hf s)).1
        (h3 hl s)), ← integral_frameVolume_eq_integral_frameRatio_smul (hf t) (hf s)]
    refine congrArg _ ((FrameHodge.integral_sum_mul_frameCurl_comm (hf s)
      (IsSmoothFunctionFamily.contMDiff hl s) (hc.contMDiff s)).trans ?_)
    rw [integral_frameVolume_eq_integral_frameRatio_smul (hf t) (hf s)]
    simp only [hdl, smul_eq_mul, dotProduct, mul_comm (P.form s _ _)]
  · have h6 (k : Fin 3) : HasCompactSupport (X k) := .of_compactSpace _
    have h7 (k : Fin 3) : Integrable (fun y => frameDeriv (P.frame t) k (X k) y +
        frameDivergence (hf t) k y * X k y) (frameVolume (P.frame t)) :=
      integrable_frameDeriv_add_frameDivergence_smul (hf t) k ((hX k).of_le (by simp)) (h6 k)
    have h8 : ∫ y, ∑ k, (frameDeriv (P.frame t) k (X k) y + frameDivergence (hf t) k y * X k y)
        ∂frameVolume (P.frame t) = 0 :=
      (integral_finsetSum _ fun k _ => h7 k).trans (Finset.sum_eq_zero fun k _ =>
        integral_frameDeriv_add_frameDivergence_smul (hf t) k ((hX k).of_le (by simp)) (h6 k))
    have h9 : (fun y => ∑ j, ∑ k, P.strain t y j k * τ t y j k) =ᵐ[frameVolume (P.frame t)]
        fun y => 2 * ∑ k, (frameDeriv (P.frame t) k (X k) y + frameDivergence (hf t) k y * X k y) -
          1 / 2 * deriv (fun s => frameRatio (hf t) (P.frame s) y * (P.form s y ⬝ᵥ c s y)) t := by
      filter_upwards [hz] with y hy
      rw [(h y hy).2.deriv]
      ring
    rw [integral_congr_ae h9, integral_sub ((integrable_finsetSum _ fun k _ => h7 k).const_mul 2)
      ((integrable_frameVolume (hf t) (h5.deriv.contMDiff t).continuous).const_mul _),
      integral_const_mul, integral_const_mul, h8]
    ring

include hl hdl in
/-- **The energy of the connection zero** along a path of metrics and one-forms that is constant
near the zeros, up to constant factors. -/
theorem contDiff_integral_sub_starCurvature_zero {A : ℝ → Y → Fin 3 → ℝ}
    {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ t, IsVacuumData (P.isLocalFrameOn t) (P.datum t).field (P.form t) (A t) (τ t))
    (hA0 : Integrable (A 0) (frameVolume (P.frame 0)))
    (hz : frameVolume (P.frame 0) {y | P.form 0 y = 0} = 0)
    (h0 : ∀ t y, P.form t y = 0 → ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      l s z = μ s • l 0 z ∧ ∀ i, P.frame s i z = μ s • P.frame 0 i z) :
    let E (t : ℝ) := ∫ y, l t y ⬝ᵥ (A t y -
      starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t)
    (∀ t, Integrable (A t) (frameVolume (P.frame t))) ∧ ContDiff ℝ 1 E ∧ ∀ t, deriv E t =
      ∫ y, P.formSpeed l t y ⬝ᵥ (A t y -
          starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) -
        2 * ∫ y, ∑ j, ∑ k, P.strain t y j k * τ t y j k ∂frameVolume (P.frame t) := by
  have hf := P.isLocalFrameOn
  have hz' (t : ℝ) : ∀ᵐ y ∂frameVolume (P.frame t), P.form t y ≠ 0 := by
    refine frameVolume_absolutelyContinuous_of_frames (hf 0) (hf t)
      (measure_mono_null (fun y hy => ?_) hz)
    obtain ⟨μ, hμ⟩ := exists_form_eq_sq_smul P hl hdl h0 t (not_not.1 hy)
    have h1 := (hμ.self_of_nhds 0).2.2
    rwa [not_not.1 hy, smul_zero] at h1
  obtain ⟨D, hD, hAi, hE, -⟩ := exists_integral_sub_starCurvature_eq P hl hdl h0 hA hA0 (hz' 0)
  have hW (t : ℝ) : Integrable
      (fun y => A t y - starCurvature (hf t) (P.datum t).field 0 y) (frameVolume (P.frame t)) :=
    (hAi t).sub (integrable_starCurvature_zero P t)
  let m (t s : ℝ) (y : Y) : Fin 3 → ℝ := frameMatrix (hf s) (P.frame t) y *ᵥ l s y
  have hm (t : ℝ) : IsSmoothFunctionFamily (m t) := isSmoothFunctionFamily_mulVec P hl t
  refine ⟨hAi, ?_, fun t => ?_⟩
  · simp only [hE]
    exact ((contDiff_integral_dotProduct (I := 𝓡 3) (c := m 0) (hm 0) (hW 0)).add
      (IsSmoothFunctionFamily.contDiff_integral (hf 0) hD)).of_le (by simp)
  obtain ⟨D, hD, -, hE, hD'⟩ := exists_integral_sub_starCurvature_eq P hl hdl h0 hA (hAi t) (hz' t)
  have := isFiniteMeasure_frameVolume (hf t)
  simp only [hE]
  refine ((hasDerivAt_integral_dotProduct (I := 𝓡 3) (c := m t) (hm t) (hW t) t).add
    (hasDerivAt_integral_of_contMDiff (I := 𝓡 3) hD t)).deriv.trans ?_
  rw [hD', neg_mul, ← sub_eq_add_neg]
  refine congrArg (· - _) (integral_congr_ae (.of_forall fun y => congrArg (· ⬝ᵥ _) ?_))
  exact deriv_pi fun k => differentiableAt_pi.1 ((hm t).differentiableAt y t) k

end FurtherProofs.MonopoleKnot.DataPath
