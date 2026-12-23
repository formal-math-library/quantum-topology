import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Stereographic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.PartitionOfUnity

/-!
# The invariant of a pure gauge connection for `SU(2)` is a degree

By Sard's theorem a left translate of a map `g` to `SU(2)` has `-1` as a regular value. Collapsing
the sphere outside a small cap at `-1` does not change the invariant of `g⁻¹ dg`, and leaves the
sum of the signs of the preimages.

## Main statements

* `Canon.IsGaugeTransformation.exists_int_chernSimons_two`
-/

noncomputable section

open Set Filter MeasureTheory Module Matrix
open scoped Manifold Topology ContDiff

namespace Canon

/-- The first column of a matrix of size two, as a vector of `ℝ⁴`. -/
def firstColumnVector (A : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(A 0 0).re, (A 0 0).im, (A 1 0).re, (A 1 0).im]

theorem firstColumnVector_mem {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    firstColumnVector A ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (suTwoHomeomorphSphere ⟨A, hA⟩).2

theorem suTwoOfVector_firstColumnVector {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) : suTwoOfVector (firstColumnVector A) = A :=
  congrArg Subtype.val (suTwoHomeomorphSphere.symm_apply_apply ⟨A, hA⟩)

theorem contDiff_suTwoOfVector (i j : Fin 2) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) ↦ suTwoOfVector q i j := by
  have h : ∀ l, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) ↦ (q l : ℂ) := fun l ↦
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  fin_cases i <;> fin_cases j <;> simp [suTwoOfVector] <;> fun_prop

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {o : ManifoldOrientation I M}

/-- The invariant may be computed with parametrisations indexed by any finite type. -/
theorem IsChernSimonsInvariant.eq_sum_fintype [T2Space M] {n : ℕ} {A : MatrixOneForm I M n}
    {S : ℝ} (h : IsChernSimonsInvariant o A S) {ι : Type} [Fintype ι]
    {U : ι → Set (Fin 3 → ℝ)} {p : ι → (Fin 3 → ℝ) → M} {ρ : ι → C(M, ℝ)}
    (hU : ∀ i, IsPositiveParametrisation o (U i) (p i))
    (hρ : ∀ i, HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ p i '' U i)
    (h1 : ∀ x, ∑ i, ρ i x = 1) :
    S = ∑ i, chernSimonsIntegral A (U i) (p i) (ρ i) := by
  set e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  exact h.eq_sum (fun i ↦ hU (e i)) (fun i ↦ hρ (e i)) fun x ↦
    (e.sum_comp fun i ↦ ρ i x).trans (h1 x)

namespace IsGaugeTransformation

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- Left translation does not change the pure gauge connection. -/
theorem gaugeTransform_const_mul {n : ℕ} {g : M → Matrix (Fin n) (Fin n) ℂ}
    {c : Matrix (Fin n) (Fin n) ℂ} (hg : IsGaugeTransformation I g)
    (hc : c ∈ specialUnitaryGroup (Fin n) ℂ) :
    gaugeTransform (fun x ↦ c * g x) (0 : MatrixOneForm I M n) =
      gaugeTransform g (0 : MatrixOneForm I M n) := by
  have hK : IsGaugeTransformation I fun _ : M ↦ c := ⟨fun _ ↦ hc, fun _ _ ↦ contMDiff_const⟩
  rw [gaugeTransform_mul hK hg]
  congr 1
  funext x
  ext v : 1
  simp [gaugeTransform_apply]

omit [BoundarylessManifold I M] in
/-- In coordinates the density of `g⁻¹ dg` is that of the form on three-space. -/
theorem density_pullback_eq {n : ℕ} {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsGaugeTransformation I g) {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M}
    (hp : IsPositiveParametrisation o U p) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M n)).pullback p) t =
      chernSimonsDensity (pureGauge (g ∘ p)) t :=
  chernSimonsDensity_congr (eventually_of_mem (hp.isOpen.mem_nhds ht) fun z hz ↦ funext fun v ↦ by
    rw [IsGaugeTransformation.pullback_gaugeTransform hg hp _ hz, gaugeTransformed]
    simp [MatrixOneForm.pullback])

variable {g : M → Matrix (Fin 2) (Fin 2) ℂ}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem contMDiff_firstColumnVector (hg : IsGaugeTransformation I g) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x ↦ firstColumnVector (g x) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contMDiff.comp
    (contMDiff_pi_space.2 fun i ↦ ?_)
  fin_cases i
  exacts [Complex.reCLM.contMDiff.comp (hg.smooth 0 0),
    Complex.imCLM.contMDiff.comp (hg.smooth 0 0),
    Complex.reCLM.contMDiff.comp (hg.smooth 1 0), Complex.imCLM.contMDiff.comp (hg.smooth 1 0)]

omit [BoundarylessManifold I M] in
/-- Away from `1` the density of `g⁻¹ dg` is the Jacobian of the stereographic coordinate times
that of the stereographic parametrisation. -/
theorem density_eq_det_mul (hg : IsGaugeTransformation I g) {U : Set (Fin 3 → ℝ)}
    {p : (Fin 3 → ℝ) → M} (hp : IsPositiveParametrisation o U p) {t : Fin 3 → ℝ} (ht : t ∈ U)
    (h1 : firstColumnVector (g (p t)) 0 ≠ 1) :
    ContDiffAt ℝ ∞ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) t ∧
      chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M 2)).pullback p) t =
        (fderiv ℝ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) t).det *
          chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (stereoPoint z))
            (stereoCoord (firstColumnVector (g (p t)))) := by
  have hqp : ContDiffAt ℝ ∞ (fun z ↦ firstColumnVector (g (p z))) t :=
    ((hg.contMDiff_firstColumnVector _).comp t (hp.contMDiffAt ht)).contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) t :=
    ContDiffAt.comp (g := stereoCoord) t (contDiffAt_stereoCoord h1) hqp
  refine ⟨hφ, ?_⟩
  rw [hg.density_pullback_eq hp ht]
  have hne : ∀ᶠ z in 𝓝 t, firstColumnVector (g (p z)) 0 ≠ 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.comp
      hqp.continuousAt).eventually_ne h1
  refine Eq.trans (chernSimonsDensity_congr (b := pureGauge fun z ↦
    suTwoOfVector (stereoPoint (stereoCoord (firstColumnVector (g (p z)))))) ?_)
    (chernSimonsDensity_pureGauge_comp (G := fun z ↦ suTwoOfVector (stereoPoint z))
      (fun i j ↦ ((contDiff_suTwoOfVector i j).comp contDiff_stereoPoint).of_le
        (WithTop.coe_le_coe.2 le_top)) (hφ.of_le (WithTop.coe_le_coe.2 le_top)))
  have e : g ∘ p =ᶠ[𝓝 t] fun z ↦
      suTwoOfVector (stereoPoint (stereoCoord (firstColumnVector (g (p z))))) :=
    hne.mono fun z hz ↦ by
      beta_reduce
      rw [Function.comp_apply, stereoPoint_stereoCoord (firstColumnVector_mem (hg.mem _)) hz,
        suTwoOfVector_firstColumnVector (hg.mem _)]
  refine e.eventuallyEq_nhds.mono fun z hz ↦ funext fun v ↦ ?_
  simp only [pureGauge, hz.self_of_nhds]
  congr 1
  ext i j
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ ↦ L v)
    (Filter.EventuallyEq.fderiv_eq (hz.mono fun y hy ↦ congrFun (congrFun hy i) j))

omit [BoundarylessManifold I M] in
/-- Near a preimage of `-1` where the density is not zero the stereographic coordinate is a
chart. -/
theorem exists_localChart (hg : IsGaugeTransformation I g) {U : Set (Fin 3 → ℝ)}
    {p : (Fin 3 → ℝ) → M} (hp : IsPositiveParametrisation o U p) {t : Fin 3 → ℝ} (ht : t ∈ U)
    (h1 : firstColumnVector (g (p t)) 0 ≠ 1)
    (hd0 : chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M 2)).pullback p) t ≠ 0) :
    ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ t ∈ O ∧ O ⊆ U ∧
      (∀ z ∈ O, firstColumnVector (g (p z)) 0 ≠ 1) ∧
      InjOn (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) O ∧
      (∀ V ⊆ O, IsOpen V → IsOpen ((fun z ↦ stereoCoord (firstColumnVector (g (p z)))) '' V)) ∧
      ∀ z ∈ O, 0 < (fderiv ℝ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) t).det *
        (fderiv ℝ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) z).det := by
  set φ := fun z ↦ stereoCoord (firstColumnVector (g (p z)))
  obtain ⟨hsm, hd⟩ := hg.density_eq_det_mul hp ht h1
  have hne : (fderiv ℝ φ t).det ≠ 0 := fun h0 ↦ hd0 (hd.trans (mul_eq_zero_of_left h0 _))
  have hs : HasStrictFDerivAt φ ((fderiv ℝ φ t).toContinuousLinearEquivOfDetNeZero hne :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) t := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hsm.hasStrictFDerivAt (by simp)
  set e := hs.toOpenPartialHomeomorph φ
  have he : (e : (Fin 3 → ℝ) → Fin 3 → ℝ) = φ := hs.toOpenPartialHomeomorph_coe
  have hU1 : IsOpen (U ∩ (fun z ↦ firstColumnVector (g (p z)) 0) ⁻¹' {a | a ≠ 1}) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      hg.contMDiff_firstColumnVector.continuous).comp_continuousOn
        hp.contMDiffOn.continuousOn).isOpen_inter_preimage hp.isOpen isOpen_ne
  have hJc : ContinuousOn (fun z ↦ (fderiv ℝ φ z).det)
      (U ∩ (fun z ↦ firstColumnVector (g (p z)) 0) ⁻¹' {a | a ≠ 1}) := fun z hz ↦ by
    have h := ((hg.density_eq_det_mul hp hz.1 hz.2).1.fderiv_right (m := 0) (by simp)).continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp h).continuousWithinAt
  refine ⟨e.source ∩ ((U ∩ (fun z ↦ firstColumnVector (g (p z)) 0) ⁻¹' {a | a ≠ 1}) ∩
      (fun z ↦ (fderiv ℝ φ z).det) ⁻¹' {a | 0 < (fderiv ℝ φ t).det * a}),
    e.open_source.inter (hJc.isOpen_inter_preimage hU1
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))),
    ⟨hs.mem_toOpenPartialHomeomorph_source, ⟨ht, h1⟩, mul_self_pos.2 hne⟩,
    fun z hz ↦ hz.2.1.1, fun z hz ↦ hz.2.1.2, ?_, fun V hV hVo ↦ ?_, fun z hz ↦ hz.2.2⟩
  · rw [← he]; exact e.injOn.mono inter_subset_left
  · rw [← he]; exact e.isOpen_image_of_subset_source hVo (hV.trans inter_subset_left)

/-- The map `g` followed by the collapse of the sphere outside a cap. -/
def collapseMap (ε s : ℝ) (g : M → Matrix (Fin 2) (Fin 2) ℂ) (x : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  suTwoOfVector (capCollapse ε s (firstColumnVector (g x)))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The collapse is a smooth family of gauge transformations. -/
theorem collapseMap_smooth (hg : IsGaugeTransformation I g) {ε : ℝ} (hε : 0 < ε) :
    (∀ s, IsGaugeTransformation I (collapseMap ε s g)) ∧
      ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
        fun z : ℝ × M ↦ collapseMap ε z.1 g z.2 i j := by
  have hsm : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      fun z : ℝ × M ↦ collapseMap ε z.1 g z.2 i j := fun i j ↦ by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
        fun z : ℝ × M ↦ (z.1, firstColumnVector (g z.2)) :=
      contMDiff_fst.prodMk_space (hg.contMDiff_firstColumnVector.comp contMDiff_snd)
    have h2 : ContDiff ℝ ∞ fun w : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        suTwoOfVector (capCollapse ε w.1 w.2) i j :=
      (contDiff_suTwoOfVector i j).comp (contDiff_capCollapse hε)
    have h3 := h2.contMDiff.comp h1
    exact h3
  exact ⟨fun s ↦ ⟨fun x ↦ suTwoOfVector_mem (capCollapse_mem_sphere ε s
    (firstColumnVector_mem (hg.mem x))), fun i j ↦
      ContMDiff.comp (f := fun x : M ↦ (s, x)) (g := fun z : ℝ × M ↦ collapseMap ε z.1 g z.2 i j)
        (hsm i j) (contMDiff_const.prodMk contMDiff_id)⟩, hsm⟩

omit [BoundarylessManifold I M] in
/-- Outside the cap the collapsed map is locally constant. -/
theorem density_collapseMap_eq_zero (hg : IsGaugeTransformation I g) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M} (hp : IsPositiveParametrisation o U p)
    {z : Fin 3 → ℝ} (hz : z ∈ U) (hN : ε < 1 + firstColumnVector (g (p z)) 0) :
    chernSimonsDensity
      ((gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2)).pullback p) z = 0 := by
  have hc : ContinuousAt (fun y ↦ 1 + firstColumnVector (g (p y)) 0) z :=
    continuousAt_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      hg.contMDiff_firstColumnVector.continuous).continuousAt.comp (hp.contMDiffAt hz).continuousAt)
  have hev : ∀ᶠ y in 𝓝 z, (collapseMap ε 1 g ∘ p) y = suTwoOfVector !₂[1, 0, 0, 0] :=
    (hc.eventually_const_lt hN).mono fun y hy ↦ by
      rw [Function.comp_apply, collapseMap,
        capCollapse_one_of_le hε (firstColumnVector_mem (hg.mem _)) hy.le]
  rw [((hg.collapseMap_smooth hε).1 1).density_pullback_eq hp hz, chernSimonsDensity_congr
    (b := fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))]
  · simp [chernSimonsDensity, directionalDerivative]
  · refine hev.eventually_nhds.mono fun y hy ↦ funext fun v ↦ ?_
    ext i j
    simp only [pureGauge, matrixDeriv, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun w ↦ (collapseMap ε 1 g ∘ p) w l j)
      (f := fun _ ↦ suTwoOfVector !₂[1, 0, 0, 0] l j)
      (hy.mono fun w hw ↦ congrFun (congrFun hw l) j)]
    simp

omit [BoundarylessManifold I M] in
/-- The density of the collapsed map in terms of the stereographic coordinate. -/
theorem density_collapseMap_eq_det_mul (hg : IsGaugeTransformation I g) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M} (hp : IsPositiveParametrisation o U p)
    {z : Fin 3 → ℝ} (hz : z ∈ U) (h1 : firstColumnVector (g (p z)) 0 ≠ 1) :
    chernSimonsDensity
        ((gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2)).pullback p) z =
      (fderiv ℝ (fun y ↦ stereoCoord (firstColumnVector (g (p y)))) z).det *
        chernSimonsDensity (pureGauge fun y ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint y)))
          (stereoCoord (firstColumnVector (g (p z)))) := by
  rw [((hg.collapseMap_smooth hε).1 1).density_pullback_eq hp hz]
  have hφ := (hg.density_eq_det_mul hp hz h1).1
  refine Eq.trans (chernSimonsDensity_congr ?_) (chernSimonsDensity_pureGauge_comp
    (G := fun y ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint y)))
    (fun i j ↦ (((contDiff_suTwoOfVector i j).comp (contDiff_capCollapse hε)).comp
      (contDiff_const.prodMk contDiff_stereoPoint)).of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)))
  have hc : ContinuousAt (fun y ↦ firstColumnVector (g (p y)) 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
      hg.contMDiff_firstColumnVector.continuous).continuousAt.comp (hp.contMDiffAt hz).continuousAt
  have e : ∀ᶠ y in 𝓝 z, (collapseMap ε 1 g ∘ p) y =
      suTwoOfVector (capCollapse ε 1 (stereoPoint (stereoCoord (firstColumnVector (g (p y)))))) :=
    (hc.eventually_ne h1).mono fun y hy ↦ by
      rw [stereoPoint_stereoCoord (firstColumnVector_mem (hg.mem _)) hy]
      rfl
  refine e.eventually_nhds.mono fun y hy ↦ funext fun v ↦ ?_
  simp only [pureGauge, hy.self_of_nhds]
  congr 1
  ext i j
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ ↦ L v)
    (Filter.EventuallyEq.fderiv_eq (hy.mono fun w hw ↦ congrFun (congrFun hw i) j))

omit [BoundarylessManifold I M] in
/-- Around a preimage the integral of the collapsed map is the sign of the Jacobian. -/
theorem chernSimonsIntegral_collapseMap (hg : IsGaugeTransformation I g) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {O : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M}
    (hp : IsPositiveParametrisation o O p)
    (h1 : ∀ z ∈ O, firstColumnVector (g (p z)) 0 ≠ 1)
    (hinj : InjOn (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) O) {J : ℝ}
    (hsign : ∀ z ∈ O,
      0 < J * (fderiv ℝ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) z).det)
    (hball : ∀ w : Fin 3 → ℝ, ∑ i, w i ^ 2 ≤ ε →
      w ∈ (fun z ↦ stereoCoord (firstColumnVector (g (p z)))) '' O)
    {r : M → ℝ} (hr : ∀ z ∈ O, ¬ ε < 1 + firstColumnVector (g (p z)) 0 → r (p z) = 1) :
    chernSimonsIntegral (gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2)) O p r =
      ((if 0 < J then 1 else -1 : ℤ) : ℝ) := by
  set φ := fun z ↦ stereoCoord (firstColumnVector (g (p z)))
  set σ : ℝ := ((if 0 < J then 1 else -1 : ℤ) : ℝ) with hσ
  set f : (Fin 3 → ℝ) → ℝ := fun w ↦
    chernSimonsDensity (pureGauge fun y ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint y))) w
  have hJσ : ∀ z ∈ O, (fderiv ℝ φ z).det = σ * |(fderiv ℝ φ z).det| := fun z hz ↦ by
    have h := hsign z hz
    rw [hσ]
    rcases lt_or_ge 0 J with hT | hT
    · rw [if_pos hT, abs_of_pos ((pos_iff_pos_of_mul_pos h).1 hT)]; simp
    · rw [if_neg hT.not_gt, abs_of_neg (neg_of_mul_pos_right h hT)]; simp
  have hρd : ∀ z ∈ O, r (p z) * chernSimonsDensity
      ((gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2)).pullback p) z =
      σ * (|(fderiv ℝ φ z).det| • f (φ z)) := fun z hz ↦ by
    have hd := hg.density_collapseMap_eq_det_mul hε hp hz (h1 z hz)
    rw [smul_eq_mul, ← mul_assoc, ← hJσ z hz, ← hd]
    by_cases hzN : ε < 1 + firstColumnVector (g (p z)) 0
    · rw [hg.density_collapseMap_eq_zero hε hp hz hzN, mul_zero]
    · rw [hr z hz hzN, one_mul]
  rw [chernSimonsIntegral, setIntegral_congr_fun hp.isOpen.measurableSet hρd, integral_const_mul,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hp.isOpen.measurableSet
      (fun z hz ↦ ((hg.density_eq_det_mul hp hz (h1 z hz)).1.differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj f,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
      density_capCollapse_eq_zero hε hε1 (not_le.1 fun h ↦ hw (hball w h)),
    integral_density_capCollapse hε hε1]
  field_simp

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- If `-1` is a regular value then the invariant of `g⁻¹ dg` is the sum of the signs of its
preimages, in particular an integer. -/
theorem exists_int_of_regular (h3 : finrank ℝ E = 3) (hg : IsGaugeTransformation I g) {m : ℕ}
    {U : Fin m → Set (Fin 3 → ℝ)} {p : Fin m → (Fin 3 → ℝ) → M}
    (hU : ∀ k, IsPositiveParametrisation o (U k) (p k)) (hcov : ∀ x, ∃ k, x ∈ p k '' U k)
    (hreg : ∀ k, ∀ t ∈ U k, g (p k t) = -1 →
      chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M 2)).pullback (p k)) t ≠ 0)
    {D : ℝ} (hD : IsChernSimonsInvariant o (gaugeTransform g (0 : MatrixOneForm I M 2)) D) :
    ∃ d : ℤ, D = d := by
  classical
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero, hD.eq_sum (ρ := fun i ↦ i.elim0) hU (fun i ↦ i.elim0)
      fun x ↦ (hcov x).choose.elim0, Finset.univ_eq_empty, Finset.sum_empty]
  have : NeZero m := ⟨hm.ne'⟩
  set q : M → EuclideanSpace ℝ (Fin 4) := fun x ↦ firstColumnVector (g x)
  have hq0 : Continuous fun x ↦ q x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp
    hg.contMDiff_firstColumnVector.continuous
  set φ : Fin m → (Fin 3 → ℝ) → Fin 3 → ℝ := fun k z ↦ stereoCoord (q (p k z)) with hφ
  set S : Set M := {x | q x 0 = -1}
  have hS0 : ∀ x ∈ S, stereoCoord (q x) = 0 ∧ g x = -1 := by
    intro x hx
    have hx' : firstColumnVector (g x) 0 = -1 := hx
    have h := mem_sphere_iff_sq.1 (firstColumnVector_mem (hg.mem x))
    rw [hx', imaginarySq] at h
    have a1 : firstColumnVector (g x) 1 = 0 := by
      nlinarith [sq_nonneg (firstColumnVector (g x) 2), sq_nonneg (firstColumnVector (g x) 3)]
    have a2 : firstColumnVector (g x) 2 = 0 := by
      nlinarith [sq_nonneg (firstColumnVector (g x) 1), sq_nonneg (firstColumnVector (g x) 3)]
    have a3 : firstColumnVector (g x) 3 = 0 := by
      nlinarith [sq_nonneg (firstColumnVector (g x) 1), sq_nonneg (firstColumnVector (g x) 2)]
    refine ⟨funext fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [q, stereoCoord, a1, a2, a3]
    · rw [← suTwoOfVector_firstColumnVector (hg.mem x)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [suTwoOfVector, hx', a1, a2, a3]
  -- the local charts at the preimages
  have hloc : ∀ x ∈ S, ∃ (k : Fin m) (t : Fin 3 → ℝ) (O : Set (Fin 3 → ℝ)),
      p k t = x ∧ IsOpen O ∧ t ∈ O ∧ O ⊆ U k ∧ (∀ z ∈ O, q (p k z) 0 ≠ 1) ∧ InjOn (φ k) O ∧
        (∀ V ⊆ O, IsOpen V → IsOpen (φ k '' V)) ∧
        ∀ z ∈ O, 0 < (fderiv ℝ (φ k) t).det * (fderiv ℝ (φ k) z).det := by
    intro x hx
    obtain ⟨k, t, ht, rfl⟩ := hcov x
    have h1 : firstColumnVector (g (p k t)) 0 ≠ 1 := by
      rw [show firstColumnVector (g (p k t)) 0 = -1 from hx]; norm_num
    obtain ⟨O, hO⟩ := hg.exists_localChart (hU k) ht h1 (hreg k t ht (hS0 _ hx).2)
    exact ⟨k, t, O, rfl, hO⟩
  choose! K T O hpT hOo hTO hOU hO1 hinj hopen hsign using hloc
  have hφT : ∀ x ∈ S, φ (K x) (T x) = 0 := fun x hx ↦ by
    simp only [φ, hpT x hx]; exact (hS0 x hx).1
  have hSfin : S.Finite := by
    obtain ⟨F, hFS, hF, hcovF⟩ :=
      (isClosed_eq hq0 continuous_const).isCompact.elim_finite_subcover_image (b := S)
        (c := fun x ↦ p (K x) '' O x)
        (fun x hx ↦ IsPositiveParametrisation.isOpen_image (o := o) ⟨hOo x hx,
          (hU _).injOn.mono (hOU x hx), (hU _).contMDiffOn.mono (hOU x hx),
          fun z hz ↦ (hU _).isPositiveFrame z (hOU x hx hz)⟩)
        fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, T x, hTO x hx, hpT x hx⟩
    refine hF.subset fun y hy ↦ ?_
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 (hcovF hy)
    rwa [hinj x (hFS hx) hz (hTO x (hFS hx)) ((hS0 _ hy).1.trans (hφT x (hFS hx)).symm),
      hpT x (hFS hx)]
  obtain ⟨W, hW, hWdisj⟩ := hSfin.t2_separation
  set O' : M → Set (Fin 3 → ℝ) := fun x ↦ O x ∩ p (K x) ⁻¹' W x
  have hP : ∀ x ∈ S, IsPositiveParametrisation o (O' x) (p (K x)) := fun x hx ↦
    ⟨((hU _).contMDiffOn.continuousOn.mono (hOU x hx)).isOpen_inter_preimage (hOo x hx) (hW x).2,
      (hU _).injOn.mono (inter_subset_left.trans (hOU x hx)),
      (hU _).contMDiffOn.mono (inter_subset_left.trans (hOU x hx)),
      fun z hz ↦ (hU _).isPositiveFrame z (hOU x hx hz.1)⟩
  have hTO' : ∀ x ∈ S, T x ∈ O' x := fun x hx ↦
    ⟨hTO x hx, by rw [mem_preimage, hpT x hx]; exact (hW x).1⟩
  -- the radius of the cap
  obtain ⟨a, ha, hKa⟩ : ∃ a, 0 < a ∧ ∀ y ∈ (⋃ x ∈ S, p (K x) '' O' x)ᶜ, a ≤ 1 + q y 0 := by
    refine (isOpen_biUnion fun x hx ↦ (hP x hx).isOpen_image).isClosed_compl.isCompact
      |>.exists_forall_le'
      (f := fun y ↦ 1 + q y 0) (continuous_const.add hq0).continuousOn fun y hy ↦ ?_
    have h := mem_sphere_iff_sq.1 (firstColumnVector_mem (hg.mem y))
    have : 0 ≤ imaginarySq (q y) := by unfold imaginarySq; positivity
    refine lt_of_le_of_ne (by nlinarith) fun h0 ↦ hy ?_
    have hy' : y ∈ S := by show q y 0 = -1; linarith
    exact mem_iUnion₂.2 ⟨y, hy', T y, hTO' y hy', hpT y hy'⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε < a ∧
      ∀ x ∈ S, ∀ w : Fin 3 → ℝ, ∑ i, w i ^ 2 ≤ ε → w ∈ φ (K x) '' O' x := by
    refine eventually_mem_nhdsWithin.and (((eventually_le_nhds one_pos).filter_mono
      nhdsWithin_le_nhds).and (((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds).and
        ((hSfin.eventually_all).2 fun x hx ↦ ?_)))
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ((hopen x hx _ inter_subset_left
      (hP x hx).isOpen).mem_nhds ⟨T x, hTO' x hx, hφT x hx⟩)
    filter_upwards [(eventually_lt_nhds (pow_pos hδ 2)).filter_mono nhdsWithin_le_nhds] with
      ε hε w hw
    refine hb (mem_ball_zero_iff.2 ((pi_norm_lt_iff hδ).2 fun i ↦ ?_))
    have : w i ^ 2 ≤ ∑ l, w l ^ 2 :=
      Finset.single_le_sum (f := fun l ↦ w l ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact abs_lt_of_sq_lt_sq (by linarith) hδ.le
  obtain ⟨ε, hε, hε1, hεa, hball⟩ := hev.exists
  obtain ⟨hF, hsm⟩ := hg.collapseMap_smooth hε
  have hF0 : collapseMap ε 0 g = g := funext fun x ↦ by
    rw [collapseMap, capCollapse_zero, suTwoOfVector_firstColumnVector (hg.mem x)]
  obtain ⟨D', hD', -⟩ := existsUnique_isChernSimonsInvariant o h3 hD.1
    ((hF 1).isSUConnection_gaugeTransform isSUConnection_zero)
  have hDD : D = D' := chernSimons_eq_of_family (F := fun s ↦ collapseMap ε s g) h3 hF hsm
    (by simpa only [hF0] using hD) hD'
  rw [hDD]
  -- the partition
  set N : Set M := {y | ε < 1 + q y 0}
  have hN : IsOpen N := isOpen_lt continuous_const (continuous_const.add hq0)
  have := hSfin.fintype
  let P : S ⊕ Fin m → Set (Fin 3 → ℝ) :=
    Sum.elim (fun x ↦ O' x.1) fun k ↦ U k ∩ p k ⁻¹' N
  let r : S ⊕ Fin m → (Fin 3 → ℝ) → M := Sum.elim (fun x ↦ p (K x.1)) p
  have hPr : ∀ i, IsPositiveParametrisation o (P i) (r i) := by
    rintro (x | k)
    · exact hP x.1 x.2
    · exact ⟨(hU k).contMDiffOn.continuousOn.isOpen_inter_preimage (hU k).isOpen hN,
        (hU k).injOn.mono inter_subset_left, (hU k).contMDiffOn.mono inter_subset_left,
        fun z hz ↦ (hU k).isPositiveFrame z hz.1⟩
  have hcover : univ ⊆ ⋃ i, r i '' P i := fun y _ ↦ by
    by_cases hy : y ∈ ⋃ x ∈ S, p (K x) '' O' x
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion.2 ⟨Sum.inl ⟨x, hx⟩, hyx⟩
    · obtain ⟨k, z, hz, rfl⟩ := hcov y
      exact mem_iUnion.2 ⟨Sum.inr k, z, ⟨hz, hεa.trans_le (hKa _ hy)⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := M) isClosed_univ
    (fun i ↦ r i '' P i) (fun i ↦ (hPr i).isOpen_image) hcover
  rw [hD'.eq_sum_fintype hPr (fun i ↦ ⟨HasCompactSupport.of_compactSpace _, hρ i⟩) fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x), Fintype.sum_sum_type]
  have hright : ∀ k, chernSimonsIntegral
      (gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2))
      (P (Sum.inr k)) (r (Sum.inr k)) (ρ (Sum.inr k)) = 0 := fun k ↦ by
    rw [chernSimonsIntegral, setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_, mul_zero]
    rw [hg.density_collapseMap_eq_zero hε (hPr (Sum.inr k)) hz hz.2, mul_zero]
  simp only [hright, Finset.sum_const_zero, add_zero]
  -- each preimage contributes its sign
  have hleft : ∀ x : S, chernSimonsIntegral
      (gaugeTransform (collapseMap ε 1 g) (0 : MatrixOneForm I M 2))
      (P (Sum.inl x)) (r (Sum.inl x)) (ρ (Sum.inl x)) =
        ((if 0 < (fderiv ℝ (φ (K x.1)) (T x.1)).det then 1 else -1 : ℤ) : ℝ) := by
    rintro ⟨x, hx⟩
    refine hg.chernSimonsIntegral_collapseMap hε hε1 (hP x hx) (fun z hz ↦ hO1 x hx z hz.1)
      ((hinj x hx).mono inter_subset_left) (fun z hz ↦ hsign x hx z hz.1) (hball x hx)
      fun z hz hzN ↦ ?_
    rw [← ρ.sum_eq_one (mem_univ (p (K x) z)),
      finsum_eq_sum_of_fintype (fun i : S ⊕ Fin m ↦ ρ i (p (K x) z))]
    refine (Finset.sum_eq_single_of_mem (f := fun i : S ⊕ Fin m ↦ ρ i (p (K x) z))
      (Sum.inl ⟨x, hx⟩) (Finset.mem_univ _) fun i _ hi ↦ ?_).symm
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    obtain ⟨w, hw, e⟩ := hρ i hm
    rcases i with ⟨y, hy⟩ | k
    · have hxy : y ≠ x := fun h ↦ hi (by subst h; rfl)
      exact Set.disjoint_left.1 (hWdisj hy hx hxy) hw.2
        (by rw [show p (K y) w = p (K x) z from e]; exact hz.2)
    · refine hzN ?_
      have := hw.2
      rwa [mem_preimage, show p k w = p (K x) z from e] at this
  exact ⟨∑ x : S, if 0 < (fderiv ℝ (φ (K x.1)) (T x.1)).det then 1 else -1, by
    simp only [hleft]; push_cast; rfl⟩

/-- **The invariant of `g⁻¹ dg` is an integer**, for `SU(2)`. -/
theorem exists_int_chernSimons_two (h3 : finrank ℝ E = 3) (hg : IsGaugeTransformation I g) {D : ℝ}
    (hD : IsChernSimonsInvariant o (gaugeTransform g (0 : MatrixOneForm I M 2)) D) :
    ∃ d : ℤ, D = d := by
  obtain ⟨-, -, m, U, p, ρ, hU, hρ, h1, -⟩ := id hD
  have hcov : ∀ x, ∃ k, x ∈ p k '' U k := fun x ↦ by
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [h1 x]; exact one_ne_zero : ∑ k, ρ k x ≠ 0)
    exact ⟨k, (hρ k).2 (subset_tsupport _ hk)⟩
  set φ : Fin m → (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun k z ↦ stereoCoord (firstColumnVector (g (p k z))) with hφ
  set C : Fin m → Set (Fin 3 → ℝ) := fun k ↦
    {z | z ∈ U k ∧ firstColumnVector (g (p k z)) 0 ≠ 1 ∧ (fderiv ℝ (φ k) z).det = 0}
  have hnull : volume (⋃ k, φ k '' C k) = 0 := measure_iUnion_null fun k ↦
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz ↦ ((hg.density_eq_det_mul (hU k) hz.1 hz.2.1).1.differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz ↦ hz.2.2
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ⋃ k, φ k '' C k := by
    by_contra h
    push Not at h
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne'
      (measure_mono_null (fun w _ ↦ h w) hnull)
  set V := suTwoOfVector (stereoPoint w) with hV
  have hVm : V ∈ specialUnitaryGroup (Fin 2) ℂ := suTwoOfVector_mem (stereoPoint_mem_sphere w)
  have hVK : IsGaugeTransformation I fun _ : M ↦ V := ⟨fun _ ↦ hVm, fun _ _ ↦ contMDiff_const⟩
  have hneg : suTwoOfVector !₂[-1, 0, 0, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suTwoOfVector]
  have hn1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ :=
    hneg ▸ suTwoOfVector_mem (mem_sphere_iff_sq.2 (by simp [imaginarySq]))
  rcases isEmpty_or_nonempty M with hM | hM
  · refine hg.exists_int_of_regular h3 hU hcov (fun k t ht _ ↦ (hM.false (p k t)).elim) hD
  have hc : -1 * Vᴴ ∈ specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem hn1 (hVK.conjTranspose.mem hM.some)
  have hg' : IsGaugeTransformation I fun x ↦ -1 * Vᴴ * g x :=
    IsGaugeTransformation.mul ⟨fun _ ↦ hc, fun _ _ ↦ contMDiff_const⟩ hg
  refine hg'.exists_int_of_regular h3 hU hcov (fun k t ht h h0 ↦ hw (mem_iUnion.2 ⟨k, t, ?_⟩))
    (hg.gaugeTransform_const_mul hc ▸ hD)
  rw [hg.gaugeTransform_const_mul hc] at h0
  have hgV : g (p k t) = V := by
    have h' : Vᴴ * g (p k t) = 1 := by simpa using h
    calc g (p k t) = V * Vᴴ * g (p k t) := by rw [hVK.mul_conjTranspose hM.some, one_mul]
      _ = V := by rw [mul_assoc, h', mul_one]
  have hcol : firstColumnVector (g (p k t)) = stereoPoint w := by
    rw [hgV, hV]
    ext i
    fin_cases i <;> simp [firstColumnVector, suTwoOfVector]
  have hne : firstColumnVector (g (p k t)) 0 ≠ 1 := hcol ▸ stereoPoint_zero_ne_one w
  obtain ⟨-, hd⟩ := hg.density_eq_det_mul (hU k) ht hne
  refine ⟨⟨ht, hne, ?_⟩, ?_⟩
  · exact (mul_eq_zero.1 (hd.symm.trans h0)).resolve_right (density_stereoPoint_ne_zero _)
  · rw [hφ]; simp only [hcol, stereoCoord_stereoPoint]

end IsGaugeTransformation

end Canon

end
