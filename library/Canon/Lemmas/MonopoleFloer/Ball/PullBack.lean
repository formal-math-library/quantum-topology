/-
The pull-back to paths on the blow-up of a section over a ball in the cylinder.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.Manifold.FrameVolumePositive
import Canon.Lemmas.MonopoleFloer.Ball.Basic
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.PathSections.ChainRule
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Pull-backs of sections over a ball

The sections of the line bundle of a basepoint over a compact ball in the cylinder pull back to
sections over the paths on the blow-up whose spinors do not vanish on the ball: a gauge
transformation constant in time multiplies the pull-back by its value at the basepoint, and the
pull-back is smooth along smooth families of paths.

## Main results

* `MonopoleFloer.IsPiece.normOver_pathField_ne_zero_iff`: the norm over the ball.
* `MonopoleFloer.IsPiece.isPathSection`: **pull-backs of sections**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul spinorSMul_smul norm_spinorSMul
  direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {f : Option (Fin 3) → (x : X) → TangentSpace I x} {j : X → ℝ × Y}

omit [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace X] in
/-- In a smooth family the paths whose spinors do not vanish on the piece form an open set. -/
theorem IsSmoothPathFamily.isOpen_pathsOver {k : ℕ} {Γ : (Fin k → ℝ) → ℝ → BlownUp Y}
    (hΓ : IsSmoothPathFamily Γ) : IsOpen {v | Γ v ∈ pathsOver j} := by
  change IsOpen {v | ∃ x, (Γ v (j x).1).spinor (j x).2 ≠ 0}
  rw [ofPred_exists]
  exact isOpen_iUnion fun x => isOpen_ne_fun (hΓ.1.2.continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)) continuous_const

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives along the frame of a function on the cylinder which is constant in time. -/
theorem IsPiece.frameDeriv_comp_snd (hj : IsPiece e f j) {g : Y → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (i : Option (Fin 3)) (x : X) :
    frameDeriv f i (fun x => g (j x).2) x = i.elim 0 fun k => frameDeriv e k g (j x).2 := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g (j x).2 := hg.mdifferentiable (by simp) _
  have h2 := (hj.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
  have h3 := (h1.hasMFDerivAt.comp x
    ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3) (j x)).comp x h2)).mfderiv
  have h4 := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L (f i x)) h3
  refine h4.trans ?_
  refine (congrArg (fun w : TangentSpace (𝓘(ℝ).prod (𝓡 3)) (j x) =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (j x).2 w.2) (hj.mfderiv_apply i x)).trans ?_
  cases i with
  | none => exact map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (j x).2)
  | some k => rfl

/-- The solution of the radial equation depends smoothly on parameters. -/
theorem contDiff_radialSolution_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Λ : P → ℝ → ℝ} (hΛ : ContDiff ℝ ∞ (Function.uncurry Λ)) :
    ContDiff ℝ ∞ fun z : P × ℝ => radialSolution (Λ z.1) z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : P × ℝ => ∫ s in (0 : ℝ)..1, Λ z.1 (z.2 * s) :=
    contDiff_intervalIntegral_of_contDiff (ψ := fun (z : P × ℝ) s => Λ z.1 (z.2 * s))
      (hΛ.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)))
  refine (congrArg (ContDiff ℝ ∞) (funext fun z => ?_)).mpr (contDiff_snd.mul h1).neg.exp
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f := Λ z.1) z.2
  rw [mul_zero, mul_one] at h2
  rw [radialSolution, ← h2, smul_eq_mul]

/-- **Integrals over a compact piece of the cylinder** depend smoothly on parameters. -/
theorem contDiff_integral_piece [CompactSpace Y] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (hj : Continuous j) (μ : Measure X) [IsFiniteMeasure μ] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : P × (ℝ × Y) → ℝ}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞ F) :
    ContDiff ℝ ∞ fun p => ∫ x, F (p, j x) ∂μ := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_fst.comp hj).continuousOn
  have hR' (x : X) : (j x).1 ∈ Icc (-(|R| + 1)) (|R| + 1) := by
    have h1 : |(j x).1| ≤ |R| := (hR x (mem_univ x)).trans (le_abs_self R)
    exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  have : Fact (-(|R| + 1) < |R| + 1) := ⟨by linarith [abs_nonneg R]⟩
  let _ : MeasurableSpace (Icc (-(|R| + 1)) (|R| + 1) × Y) := borel _
  have : BorelSpace (Icc (-(|R| + 1)) (|R| + 1) × Y) := ⟨rfl⟩
  let k (x : X) : Icc (-(|R| + 1)) (|R| + 1) × Y := (⟨(j x).1, hR' x⟩, (j x).2)
  have hk : Continuous k := ((continuous_fst.comp hj).subtype_mk _).prodMk (continuous_snd.comp hj)
  have h1 : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : P × (Icc (-(|R| + 1)) (|R| + 1) × Y) => F (z.1, (z.2.1.1, z.2.2)) :=
    hF.comp (contMDiff_fst.prodMk ((contMDiff_subtypeVal_Icc.comp
      (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)))
  have h2 := ParametricManifoldIntegral.contDiffOn_integral (μ := μ.map k) (w := fun _ => 1)
    isOpen_univ continuous_const h1.contMDiffOn
  rw [contDiffOn_univ] at h2
  refine (congrArg (ContDiff ℝ ∞) (funext fun p => ?_)).mpr h2
  simp only [one_smul]
  rw [integral_map hk.measurable.aemeasurable]
  exact (h1.continuous.comp (Continuous.prodMk_right p)).aestronglyMeasurable

section Norm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The norm over a compact piece vanishes only if the spinor vanishes there. -/
theorem IsPiece.normOver_ne_zero_iff (hj : IsPiece e f j) {P : CylinderField Y}
    (hP : Continuous fun p : ℝ × Y => (P.fields p.1).2 p.2) :
    P.normOver f j ≠ 0 ↔ ∃ x, (P.fields (j x).1).2 (j x).2 ≠ 0 := by
  have := isLocallyFiniteMeasure_frameVolume hj.isLocalFrameOn
  have := isOpenPosMeasure_frameVolume_of_corners hj.isLocalFrameOn
  have hc : Continuous fun x => ‖(P.fields (j x).1).2 (j x).2‖ ^ 2 :=
    (hP.comp hj.contMDiff.continuous).norm.pow 2
  rw [CylinderField.normOver, Ne, Real.sqrt_eq_zero (integral_nonneg fun x => by positivity)]
  constructor
  · intro h
    by_contra! h0
    exact h (by simp [h0])
  · rintro ⟨x, hx⟩
    exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun x => by positivity) (by simpa using hx)).ne'

variable [CompactSpace Y]

/-- The norm over the piece is smooth along smooth families of configurations whose spinors do not
vanish there. -/
theorem IsPiece.contDiff_normOver (hj : IsPiece e f j) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {W : P → CylinderField Y}
    (hW : IsSmoothFamily fun p : P × ℝ => (W p.1).fields p.2) (h0 : ∀ v, (W v).normOver f j ≠ 0) :
    ContDiff ℝ ∞ fun v => (W v).normOver f j := by
  have := isLocallyFiniteMeasure_frameVolume hj.isLocalFrameOn
  have h1 : ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : P × (ℝ × Y) => ‖((W z.1).fields z.2.1).2 z.2.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ (E := ℍ[ℝ])).comp_contMDiff (hW.2.comp
      ((contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  refine (contDiff_integral_piece hj.contMDiff.continuous (frameVolume f) h1).sqrt fun v h => ?_
  exact h0 v (by rw [CylinderField.normOver, h, Real.sqrt_zero])

/-- **A section over the piece is smooth** along smooth families of configurations on the cylinder
whose spinors do not vanish there. -/
theorem IsPiece.contDiff_restrict (hj : IsPiece e f j) {n : X → Fin 3 → ℝ} {x₀ : X}
    {s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ} (hs : IsBasepointSection f n x₀ s)
    {k : ℕ} {W : (Fin k → ℝ) → CylinderField Y}
    (ht : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : (Fin k → ℝ) × (ℝ × Y) => (W z.1).time z.2.1 z.2.2)
    (hW : IsSmoothFamily fun p : (Fin k → ℝ) × ℝ => (W p.1).fields p.2)
    (hr : ContDiff ℝ ∞ fun v => (W v).scale) (h0 : ∀ v, (W v).normOver f j ≠ 0) :
    ContDiff ℝ ∞ fun v => s ((W v).restrict f j) := by
  have hn := hj.contDiff_normOver hW h0
  have hc : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I) (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) ∞
      fun z : (Fin k → ℝ) × X => ((z.1, (j z.2).1), (j z.2).2) :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp (hj.contMDiff.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp (hj.contMDiff.comp contMDiff_snd))
  refine hs.2 k (fun v => (W v).restrict f j) ⟨⟨contMDiff_pi_space.2 fun i => ?_, ?_⟩, hr.mul hn⟩
  · cases i with
    | none => exact ht.comp (contMDiff_fst.prodMk (hj.contMDiff.comp contMDiff_snd))
    | some i => exact (contMDiff_pi_space.1 hW.1 i).comp hc
  · exact ((hn.inv h0).contMDiff.comp contMDiff_fst).smul (hW.2.comp hc)

end Norm

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The rate is smooth along smooth families of points. -/
theorem contDiff_rate_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {c : P → BlownUp Y}
    (hc : IsSmoothFamily fun p => ((c p).form, (c p).spinor))
    (hr : ContDiff ℝ ∞ fun p => (c p).radius) : ContDiff ℝ ∞ fun p => rate he u q (c p) := by
  have h := contDiff_fieldInner he (z := fun p => ((0, (c p).spinor) : Field Y))
    (w := fun p => (0, spinorGradient he u q (c p))) ⟨contMDiff_const, hc.2⟩
    ⟨contMDiff_const, contMDiff_spinorGradient_family hu hu0 hq hc hr⟩
  simpa [fieldInner, rate] using h

/-- The configurations on the cylinder of a smooth family of paths. -/
theorem isSmoothFamily_pathField {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {G : P → ℝ → BlownUp Y}
    (hG : IsSmoothFamily fun p : P × ℝ => ((G p.1 p.2).form, (G p.1 p.2).spinor))
    (hr : ContDiff ℝ ∞ fun p : P × ℝ => (G p.1 p.2).radius) :
    IsSmoothFamily fun p : P × ℝ => (pathField he u q (G p.1)).fields p.2 := by
  have h1 := contDiff_radialSolution_family (Λ := fun p t => rate he u q (G p t))
    (contDiff_rate_family hu hu0 hq (c := fun p : P × ℝ => G p.1 p.2) hG hr)
  exact ⟨hG.1, (h1.contMDiff.comp contMDiff_fst).smul hG.2⟩

/-- The configuration on the cylinder of a gauge transform. -/
theorem pathField_gauge {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    pathField he u q (fun t => (γ t).gauge (e := e) he u g) =
      ⟨0, fun t => gaugeField he u g ((pathField he u q γ).fields t), (γ 0).radius⟩ := by
  refine CylinderField.ext rfl (funext fun t => ?_) rfl
  simp only [pathField, rate_gauge hu hu0 hq hg (hγ _)]
  exact (CylinderField.gaugeField_smul g _ ((γ t).form, (γ t).spinor)).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] (hj : IsPiece e f j) {x₀ : X}
  {s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ}
  (hs : IsBasepointSection f (fun x => direction he u (j x).2) x₀ s)

include hj hs

/-- **A gauge transformation constant in time** multiplies the pull-back of a section by its value
at the basepoint. -/
theorem IsPiece.restrict_pathField_gauge {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    s ((pathField he u q fun t => (γ t).gauge (e := e) he u g).restrict f j) =
      g (j x₀).2 * s ((pathField he u q γ).restrict f j) := by
  have hw : IsSmoothFamily (pathField he u q γ).fields :=
    ⟨hγ.1.1, ((contDiff_radialSolution (contDiff_rate_family hu hu0 hq hγ.1 hγ.2)).contMDiff.comp
      contMDiff_fst).smul hγ.1.2⟩
  have hn : CylinderField.normOver f j (pathField he u q fun t => (γ t).gauge (e := e) he u g) =
      (pathField he u q γ).normOver f j := by
    simp only [CylinderField.normOver, pathField_gauge hu hu0 hq (isSmoothField_slice hγ.1) hg,
      gaugeField, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)) (hg.2 _)]
  have hgj : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => g (j x).2 :=
    hg.1.comp (contMDiff_snd.comp hj.contMDiff)
  refine Eq.trans (congrArg s ?_) (hs.1 ((pathField he u q γ).restrict f j) (fun x => g (j x).2)
    ⟨hgj, fun x => hg.2 _⟩ ⟨contMDiff_pi_space.2 fun i => ?_, ?_⟩)
  · refine PProd.ext (funext₂ fun x i => ?_) (PProd.ext ?_ (funext fun x => ?_))
    · simp only [CylinderField.restrict, hj.frameDeriv_comp_snd hg.1]
      cases i with
      | none => simp [pathField]
      | some k => rfl
    · exact congrArg ((γ 0).radius * ·) hn
    · simp only [CylinderField.restrict, hn]
      rw [pathField_gauge hu hu0 hq (isSmoothField_slice hγ.1) hg]
      exact (spinorSMul_smul _ _ _ _).symm
  · cases i with
    | none => exact contMDiff_const
    | some k => exact (contMDiff_pi_space.1 hw.1 k).comp hj.contMDiff
  · have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ((pathField he u q γ).fields (j x).1).2 (j x).2 :=
      hw.2.comp hj.contMDiff
    exact (((pathField he u q γ).normOver f j)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1

omit hs in
/-- The norm over a compact piece of the spinor of a path vanishes only if the spinor vanishes on
the piece. -/
theorem IsPiece.normOver_pathField_ne_zero_iff [CompactSpace X] {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) :
    (pathField he u q γ).normOver f j ≠ 0 ↔ ∃ x, (γ (j x).1).spinor (j x).2 ≠ 0 := by
  have h1 := contDiff_radialSolution (contDiff_rate_family hu hu0 hq hγ.1 hγ.2)
  refine (hj.normOver_ne_zero_iff ((h1.continuous.comp continuous_fst).smul
    hγ.1.2.continuous)).trans (exists_congr fun x => ?_)
  exact smul_ne_zero_iff_right (Real.exp_pos _).ne'

omit hs in
/-- The norm over a compact piece is a smooth function of the paths whose spinors do not vanish on
the piece. -/
theorem IsPiece.isPathFunction_normOver [CompactSpace X] : IsPathFunction (pathsOver j)
    fun γ => ((pathField he u q γ).normOver f j : ℂ) where
  isOpen := IsSmoothPathFamily.isOpen_pathsOver
  contDiff hΓ h0 := Complex.ofRealCLM.contDiff.comp (hj.contDiff_normOver
    (isSmoothFamily_pathField hu hu0 hq hΓ.1 hΓ.2) fun v =>
      (hj.normOver_pathField_ne_zero_iff hu hu0 hq (hΓ.isSmoothTangentPath v)).2 (h0 v))

/-- **The pull-back of a section over a compact piece** is a section over the paths whose spinors do
not vanish on the piece. -/
theorem IsPiece.isPathSection [CompactSpace X] : IsPathSection he u (pathsOver j) (j x₀).2
    fun γ => s ((pathField he u q γ).restrict f j) where
  isOpen := IsSmoothPathFamily.isOpen_pathsOver
  contDiff hΓ h0 := hj.contDiff_restrict hs contMDiff_const
    (isSmoothFamily_pathField hu hu0 hq hΓ.1 hΓ.2) (hΓ.2.comp (contDiff_prodMk_left 0)) fun v =>
      (hj.normOver_pathField_ne_zero_iff hu hu0 hq (hΓ.isSmoothTangentPath v)).2 (h0 v)
  apply_gauge hγ hg := hj.restrict_pathField_gauge hu hu0 hq hs hγ hg

end MonopoleFloer
