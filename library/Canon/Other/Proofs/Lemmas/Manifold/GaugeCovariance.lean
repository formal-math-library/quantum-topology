import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Canon.Other.Proofs.Lemmas.Manifold.PureGauge

/-!
# Gauge covariance of the curvature and of `d_A`

Under a gauge transformation the curvature and the differential `d_A a` of one-forms are conjugated,
so flatness and the vanishing of the first cohomology depend on the gauge class only. For a flat
connection the composite of the first two differentials is zero.
-/

noncomputable section

open Matrix Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → Matrix (Fin n) (Fin n) ℂ} {a b : V → V → Matrix (Fin n) (Fin n) ℂ} {y : V}

/-- Products of entrywise differentiable functions are entrywise differentiable. -/
theorem differentiableAt_entry_mul {p q : V → Matrix (Fin n) (Fin n) ℂ}
    (hp : ∀ i j, DifferentiableAt ℝ (fun z ↦ p z i j) y)
    (hq : ∀ i j, DifferentiableAt ℝ (fun z ↦ q z i j) y) (i j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ (p z * q z) i j) y := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hp i k).fun_mul (hq k j)

/-- The derivative of a conjugated one-form: `d (gᴴ b g) = gᴴ db g + [gᴴ b g, gᴴ dg]`. -/
theorem directionalDerivative_conjugate (hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z)ᴴ * g z = 1)
    (hb : ∀ v i j, DifferentiableAt ℝ (fun z ↦ b z v i j) y) (u v : V) :
    directionalDerivative (fun z w ↦ (g z)ᴴ * b z w * g z) y u v =
      (g y)ᴴ * directionalDerivative b y u v * g y +
        ((g y)ᴴ * b y v * g y * pureGauge g y u - pureGauge g y u * ((g y)ᴴ * b y v * g y)) := by
  have hgs : ∀ i j, DifferentiableAt ℝ (fun z ↦ (g z)ᴴ i j) y := fun i j ↦ by
    simpa using (hg j i).star
  have hu2 : g y * (g y)ᴴ = 1 := mul_eq_one_comm.1 hu.self_of_nhds
  have hd : matrixDeriv g y u = g y * pureGauge g y u := by
    rw [pureGauge, ← mul_assoc, hu2, one_mul]
  have hds : (matrixDeriv g y u)ᴴ = -(pureGauge g y u * (g y)ᴴ) := by
    rw [hd, conjTranspose_mul, pureGauge_conjTranspose hg hu, neg_mul]
  show matrixDeriv (fun z ↦ (g z)ᴴ * b z v * g z) y u = _
  rw [matrixDeriv_mul (differentiableAt_entry_mul hgs (hb v)) hg,
    matrixDeriv_mul hgs (hb v), matrixDeriv_conjTranspose, hds, hd]
  show (-(pureGauge g y u * (g y)ᴴ) * b y v + (g y)ᴴ * directionalDerivative b y u v) * g y +
      (g y)ᴴ * b y v * (g y * pureGauge g y u) = _
  simp only [add_mul, neg_mul, mul_assoc]
  abel

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Conjugation is multiplicative. -/
theorem conjugate_mul (h : g y * (g y)ᴴ = 1) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (g y)ᴴ * X * g y * ((g y)ᴴ * Y * g y) = (g y)ᴴ * (X * Y) * g y := by
  simp only [mul_assoc]
  rw [← mul_assoc (g y) (g y)ᴴ, h, one_mul]

/-- The curvature of a transformed connection is the conjugated curvature. -/
theorem curvature_gaugeTransformed (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z)ᴴ * g z = 1)
    (ha : ∀ v i j, DifferentiableAt ℝ (fun z ↦ a z v i j) y) (u v : V) :
    curvature (fun z w ↦ (g z)ᴴ * a z w * g z + pureGauge g z w) y u v =
      (g y)ᴴ * curvature a y u v * g y := by
  have hg1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y :=
    fun i j ↦ (hg i j).differentiableAt (by decide)
  have hgs : ∀ i j, DifferentiableAt ℝ (fun z ↦ (g z)ᴴ i j) y := fun i j ↦ by
    simpa using (hg1 j i).star
  have hp : ∀ v i j, DifferentiableAt ℝ (fun z ↦ pureGauge g z v i j) y := fun v ↦
    differentiableAt_entry_mul hgs fun i j ↦ by
      simpa [matrixDeriv] using (((hg i j).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const v)
  have hd : ∀ u v, directionalDerivative (fun z w ↦ (g z)ᴴ * a z w * g z + pureGauge g z w) y u v =
      directionalDerivative (fun z w ↦ (g z)ᴴ * a z w * g z) y u v +
        directionalDerivative (pureGauge g) y u v := fun u v ↦ by
    ext i j
    show fderiv ℝ (fun z ↦ ((g z)ᴴ * a z v * g z) i j + pureGauge g z v i j) y u = _
    rw [fderiv_fun_add (differentiableAt_entry_mul (differentiableAt_entry_mul hgs (ha v)) hg1 i j)
      (hp v i j)]
    rfl
  have h0 := curvature_pureGauge hg hu u v
  have hu2 : g y * (g y)ᴴ = 1 := mul_eq_one_comm.1 hu.self_of_nhds
  unfold curvature at h0 ⊢
  simp only [hd, directionalDerivative_conjugate hg1 hu ha, mul_add, add_mul,
    conjugate_mul hu2]
  simp only [mul_sub, sub_mul]
  linear_combination (norm := abel) h0

/-- `d_A a` of transformed forms is the conjugated `d_A a`. -/
theorem twistedDifferential_gaugeTransformed (hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z)ᴴ * g z = 1)
    (hb : ∀ v i j, DifferentiableAt ℝ (fun z ↦ b z v i j) y) (u v : V) :
    twistedDifferential (fun z w ↦ (g z)ᴴ * a z w * g z + pureGauge g z w)
        (fun z w ↦ (g z)ᴴ * b z w * g z) y u v =
      (g y)ᴴ * twistedDifferential a b y u v * g y := by
  have hu2 : g y * (g y)ᴴ = 1 := mul_eq_one_comm.1 hu.self_of_nhds
  unfold twistedDifferential
  simp only [directionalDerivative_conjugate hg hu hb, mul_add, add_mul, conjugate_mul hu2]
  simp only [mul_sub, sub_mul, mul_add, add_mul]
  abel

/-- `d_a (d_a f) = [F_a, f]` on a vector space. -/
theorem twistedDifferential_differential {f : V → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ f z i j) y)
    (ha : ∀ v i j, DifferentiableAt ℝ (fun z ↦ a z v i j) y) (u v : V) :
    twistedDifferential a (fun z w ↦ matrixDeriv f z w + (a z w * f z - f z * a z w)) y u v =
      curvature a y u v * f y - f y * curvature a y u v := by
  have hf1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j) y :=
    fun i j ↦ (hf i j).differentiableAt (by decide)
  have hf2 : ∀ i j, DifferentiableAt ℝ (fderiv ℝ fun z ↦ f z i j) y :=
    fun i j ↦ ((hf i j).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd : ∀ u v, directionalDerivative
      (fun z w ↦ matrixDeriv f z w + (a z w * f z - f z * a z w)) y u v =
      (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ f z i j) y u v) +
        (directionalDerivative a y u v * f y + a y v * matrixDeriv f y u -
          (matrixDeriv f y u * a y v + f y * directionalDerivative a y u v)) := fun u v ↦ by
    ext i j
    have h1 : DifferentiableAt ℝ (fun z ↦ matrixDeriv f z v i j) y := by
      simpa [matrixDeriv] using (hf2 i j).clm_apply (differentiableAt_const v)
    have h2 := differentiableAt_entry_mul (ha v) hf1 i j
    have h3 := differentiableAt_entry_mul hf1 (ha v) i j
    show fderiv ℝ (fun z ↦ matrixDeriv f z v i j + ((a z v * f z) i j - (f z * a z v) i j)) y u = _
    rw [fderiv_fun_add h1 (h2.fun_sub h3), fderiv_fun_sub h2 h3]
    show fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ f x i j) z v) y u +
      (matrixDeriv (fun z ↦ a z v * f z) y u i j - matrixDeriv (fun z ↦ f z * a z v) y u i j) = _
    rw [matrixDeriv_mul (ha v) hf1, matrixDeriv_mul hf1 (ha v),
      fderiv_clm_apply (hf2 i j) (differentiableAt_const v)]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]
    simp
    rfl
  have hs : (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ f z i j) y u v) =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ f z i j) y v u := by
    ext i j
    exact ((hf i j).isSymmSndFDerivAt (by simp)).eq u v
  simp only [twistedDifferential, curvature, hd, hs]
  noncomm_ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {k : M → Matrix (Fin n) (Fin n) ℂ} {A B : MatrixOneForm I M n} {x : M}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A gauge transformation in a chart. -/
theorem IsGaugeTransformation.contDiffAt_chart (hk : IsGaugeTransformation I k) {y : E}
    (hy : y ∈ (extChartAt I x).target) (i j : Fin n) :
    ContDiffAt ℝ 2 (fun z ↦ k ((extChartAt I x).symm z) i j) y :=
  ((((hk.smooth i j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The transformed connection in a chart. -/
theorem pullback_gaugeTransform (hk : IsGaugeTransformation I k) {y : E}
    (hy : y ∈ (extChartAt I x).target) (A : MatrixOneForm I M n) (v : E) :
    (gaugeTransform k A).pullback (extChartAt I x).symm y v =
      (k ((extChartAt I x).symm y))ᴴ * A.pullback (extChartAt I x).symm y v *
          k ((extChartAt I x).symm y) +
        pureGauge (fun z ↦ k ((extChartAt I x).symm z)) y v := by
  set φ := (extChartAt I x).symm
  have hd : matrixDifferential I k (φ y) (mfderiv 𝓘(ℝ, E) I φ y v) =
      matrixDeriv (fun z ↦ k (φ z)) y v := by
    ext a b
    have hφd := ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
    have hc := mfderiv_comp y ((hk.smooth a b (φ y)).mdifferentiableAt (by simp)) hφd
    rw [mfderiv_eq_fderiv] at hc
    exact (congrArg (fun L ↦ L v) hc :).symm
  show gaugeTransform k A (φ y) _ = _
  rw [gaugeTransform_apply, hd, mul_add, ← mul_assoc]
  rfl

/-- A gauge transformation carries flat connections to flat connections. -/
theorem IsGaugeTransformation.isFlatConnection_gaugeTransform (hk : IsGaugeTransformation I k)
    (hA : IsSUConnection A) (h : IsFlatConnection A) : IsFlatConnection (gaugeTransform k A) := by
  refine ⟨(hk.isSUConnection_gaugeTransform hA).contDiffOn, fun x y hy u v ↦ ?_⟩
  have hn := (isOpen_extChartAt_target (I := I) x).mem_nhds hy
  set g' := fun z ↦ k ((extChartAt I x).symm z)
  set a' := A.pullback (extChartAt I x).symm
  have e : ∀ᶠ z in 𝓝 y, ∀ w, (gaugeTransform k A).pullback (extChartAt I x).symm z w =
      (g' z)ᴴ * a' z w * g' z + pureGauge g' z w :=
    Filter.mem_of_superset hn fun z hz w ↦ pullback_gaugeTransform hk hz A w
  have hc : curvature ((gaugeTransform k A).pullback (extChartAt I x).symm) y u v =
      curvature (fun z w ↦ (g' z)ᴴ * a' z w * g' z + pureGauge g' z w) y u v := by
    have hd : ∀ u v, directionalDerivative ((gaugeTransform k A).pullback
      (extChartAt I x).symm) y u v =
        directionalDerivative (fun z w ↦ (g' z)ᴴ * a' z w * g' z + pureGauge g' z w) y u v :=
      fun u v ↦ by
      ext i j
      have ev : (fun z ↦ (gaugeTransform k A).pullback (extChartAt I x).symm z v i j) =ᶠ[𝓝 y]
          fun z ↦ ((g' z)ᴴ * a' z v * g' z + pureGauge g' z v) i j :=
        e.mono fun z hz ↦ by simp only [hz]
      exact congrArg (fun L : E →L[ℝ] ℂ ↦ L u) ev.fderiv_eq
    simp only [curvature, hd, e.self_of_nhds]
  rw [hc, curvature_gaugeTransformed (hk.contDiffAt_chart hy)
    (Eventually.of_forall fun z ↦ hk.conjTranspose_mul _)
    (fun v i j ↦ ((hA.contDiffOn x v i j).contDiffAt hn).differentiableAt (by simp)), h.2 x y hy]
  simp

/-- A gauge transformation carries connections with vanishing first cohomology to such
connections. -/
theorem IsGaugeTransformation.hasVanishingFirstCohomology (hk : IsGaugeTransformation I k)
    (h : HasVanishingFirstCohomology A) : HasVanishingFirstCohomology (gaugeTransform k A) := by
  refine ⟨hk.isSUConnection_gaugeTransform h.1, hk.isFlatConnection_gaugeTransform h.1 h.2.1,
    fun a ha hac ↦ ?_⟩
  set b : MatrixOneForm I M n := fun x ↦
    LinearMap.mulLeft ℝ (k x) ∘ₗ LinearMap.mulRight ℝ (k x)ᴴ ∘ₗ a x
  have hb : ∀ x v, b x v = k x * (a x v * (k x)ᴴ) := fun _ _ ↦ rfl
  have hab : ∀ x v, (k x)ᴴ * b x v * k x = a x v := fun x v ↦ by
    rw [hb, ← mul_assoc (k x)ᴴ, hk.conjTranspose_mul, one_mul, mul_assoc, hk.conjTranspose_mul,
      mul_one]
  have hbsu : IsSUConnection b := by
    refine ⟨fun x v ↦ ?_, fun x v ↦ ?_, fun x v i j ↦ ?_⟩
    · simp [hb, ha.conjTranspose_eq_neg, mul_assoc]
    · rw [hb, Matrix.trace_mul_comm, mul_assoc, hk.conjTranspose_mul, mul_one, ha.trace_eq_zero]
    · have hkc : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ k ((extChartAt I x).symm z) i j)
          (extChartAt I x).target := fun i j ↦
        ((hk.smooth i j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
      simp only [MatrixOneForm.pullback, hb, Matrix.mul_apply]
      exact ContDiffOn.sum fun c _ ↦ (hkc i c).mul (ContDiffOn.sum fun d _ ↦
        (ha.contDiffOn x v c d).mul
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hkc j d)))
  have hbc : IsCovariantlyClosed A b := ⟨h.1.contDiffOn, hbsu.contDiffOn, fun x y hy u v ↦ by
    have hn := (isOpen_extChartAt_target (I := I) x).mem_nhds hy
    set g' := fun z ↦ k ((extChartAt I x).symm z)
    have hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g' z i j) y := fun i j ↦
      (hk.contDiffAt_chart hy i j).differentiableAt (by decide)
    have e := twistedDifferential_gaugeTransformed (g := g')
      (a := A.pullback (extChartAt I x).symm) (b := b.pullback (extChartAt I x).symm) hg
      (Eventually.of_forall fun z ↦ hk.conjTranspose_mul _)
      (fun v i j ↦ ((hbsu.contDiffOn x v i j).contDiffAt hn).differentiableAt (by simp)) u v
    have ea : (fun z w ↦ (g' z)ᴴ * b.pullback (extChartAt I x).symm z w * g' z) =
        a.pullback (extChartAt I x).symm := funext₂ fun z w ↦ hab _ _
    have h0 := hac.2.2 x y hy u v
    have eA : twistedDifferential
        (fun z w ↦ (g' z)ᴴ * A.pullback (extChartAt I x).symm z w * g' z + pureGauge g' z w)
        (a.pullback (extChartAt I x).symm) y u v = 0 := by
      simpa only [twistedDifferential, pullback_gaugeTransform hk hy] using h0
    rw [ea, eA] at e
    have h1 := congrArg (fun X ↦ g' y * X * (g' y)ᴴ) e.symm
    have hu2 : g' y * (g' y)ᴴ = 1 := hk.mul_conjTranspose _
    simpa [mul_assoc, hu2, ← mul_assoc (g' y) ((g' y)ᴴ)] using h1⟩
  obtain ⟨f, hf, hfd⟩ := h.2.2 b hbsu hbc
  refine ⟨fun y ↦ (k y)ᴴ * f y * k y, ⟨fun y ↦ ?_, fun y ↦ ?_, contMDiff_entry_mul
    (contMDiff_entry_mul (contMDiff_entry_conjTranspose hk.smooth) hf.smooth) hk.smooth⟩, ?_⟩
  · simp [hf.conjTranspose_eq_neg, mul_assoc]
  · rw [Matrix.trace_mul_cycle, hk.mul_conjTranspose, one_mul, hf.trace_eq_zero]
  · funext x
    refine LinearMap.ext fun v ↦ ?_
    rw [covariantDifferential_gaugeTransform hk hf.smooth, hfd, hab]

/-- Gauge equivalent connections are flat together. -/
theorem IsGaugeEquivalent.isFlatConnection_iff (hA : IsSUConnection A) (h : IsGaugeEquivalent A B) :
    IsFlatConnection A ↔ IsFlatConnection B := by
  obtain ⟨k, hk, rfl⟩ := id h
  refine ⟨hk.isFlatConnection_gaugeTransform hA, fun hB ↦ ?_⟩
  obtain ⟨m, hm, e⟩ := h.symm
  exact e ▸ hm.isFlatConnection_gaugeTransform (hk.isSUConnection_gaugeTransform hA) hB

/-- Gauge equivalent connections have vanishing first cohomology together. -/
theorem IsGaugeEquivalent.hasVanishingFirstCohomology_iff (h : IsGaugeEquivalent A B) :
    HasVanishingFirstCohomology A ↔ HasVanishingFirstCohomology B := by
  obtain ⟨k, hk, rfl⟩ := id h
  refine ⟨hk.hasVanishingFirstCohomology, fun hB ↦ ?_⟩
  obtain ⟨m, hm, e⟩ := h.symm
  exact e ▸ hm.hasVanishingFirstCohomology hB

/-- Gauge equivalent connections are irreducible together. -/
theorem IsGaugeEquivalent.isIrreducibleConnection_iff (h : IsGaugeEquivalent A B) :
    IsIrreducibleConnection A ↔ IsIrreducibleConnection B := by
  obtain ⟨k, hk, rfl⟩ := id h
  refine ⟨hk.isIrreducibleConnection, fun hB ↦ ?_⟩
  obtain ⟨m, hm, e⟩ := h.symm
  exact e ▸ hm.isIrreducibleConnection hB

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The covariant differential of a function in a chart. -/
theorem pullback_covariantDifferential {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f x i j) {z : E}
    (hz : z ∈ (extChartAt I x).target) (w : E) :
    (covariantDifferential A f).pullback (extChartAt I x).symm z w =
      matrixDeriv (fun z ↦ f ((extChartAt I x).symm z)) z w +
        (A.pullback (extChartAt I x).symm z w * f ((extChartAt I x).symm z) -
          f ((extChartAt I x).symm z) * A.pullback (extChartAt I x).symm z w) := by
  set φ := (extChartAt I x).symm
  show covariantDifferential A f (φ z) _ = _
  rw [covariantDifferential_apply]
  congr 1
  ext i j
  have hφd := ((contMDiffOn_extChartAt_symm x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)).mdifferentiableAt (n := ∞) (by simp)
  have hc := mfderiv_comp z ((hf i j (φ z)).mdifferentiableAt (by simp)) hφd
  rw [mfderiv_eq_fderiv] at hc
  exact (congrArg (fun L ↦ L w) hc :).symm

/-- The covariant differential of a smooth function along a smooth form is a smooth form. -/
theorem isSmooth_covariantDifferential (hA : A.IsSmooth) {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f x i j) :
    (covariantDifferential A f).IsSmooth := fun x v i j ↦ by
  have hfc : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ f ((extChartAt I x).symm z) i j)
      (extChartAt I x).target := fun i j ↦
    ((hf i j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  refine ContDiffOn.congr ?_ fun z hz ↦
    congrFun₂ (pullback_covariantDifferential (A := A) hf hz v) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, matrixDeriv, Matrix.of_apply]
  exact ((((hfc i j).fderiv_of_isOpen (isOpen_extChartAt_target x) le_rfl).clm_apply
    contDiffOn_const)).add ((ContDiffOn.sum fun k _ ↦ (hA x v i k).mul (hfc k j)).sub
      (ContDiffOn.sum fun k _ ↦ (hfc i k).mul (hA x v k j)))

/-- For a flat connection the covariant differential of a function is covariantly closed. -/
theorem IsFlatConnection.isCovariantlyClosed_covariantDifferential (hA : IsSUConnection A)
    (h : IsFlatConnection A) {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f x i j) :
    IsCovariantlyClosed A (covariantDifferential A f) := by
  refine ⟨hA.contDiffOn, isSmooth_covariantDifferential hA.contDiffOn hf, fun x y hy u v ↦ ?_⟩
  have hn := (isOpen_extChartAt_target (I := I) x).mem_nhds hy
  set φ := (extChartAt I x).symm
  have hfφ : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ f (φ z) i j) y := fun i j ↦
    ((((hf i j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).contDiffAt hn).of_le
      (WithTop.coe_le_coe.2 le_top)
  set a := A.pullback φ
  have e : ∀ z ∈ (extChartAt I x).target, ∀ w, (covariantDifferential A f).pullback φ z w =
      matrixDeriv (fun z ↦ f (φ z)) z w + (a z w * f (φ z) - f (φ z) * a z w) :=
    fun z hz w ↦ pullback_covariantDifferential hf hz w
  have hd : ∀ u v, directionalDerivative ((covariantDifferential A f).pullback φ) y u v =
      directionalDerivative
        (fun z w ↦ matrixDeriv (fun z ↦ f (φ z)) z w + (a z w * f (φ z) - f (φ z) * a z w))
        y u v := fun u v ↦ by
    ext i j
    have ev : (fun z ↦ (covariantDifferential A f).pullback φ z v i j) =ᶠ[𝓝 y]
        fun z ↦ (matrixDeriv (fun z ↦ f (φ z)) z v + (a z v * f (φ z) - f (φ z) * a z v)) i j :=
      Filter.mem_of_superset hn fun z hz ↦ by simp only [Set.mem_ofPred_eq, e z hz]
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L u) ev.fderiv_eq
  have h0 := twistedDifferential_differential (a := a) hfφ
    (fun v i j ↦ ((hA.contDiffOn x v i j).contDiffAt hn).differentiableAt (by simp)) u v
  rw [h.2 x y hy, zero_mul, mul_zero, sub_zero] at h0
  rw [← h0]
  simp only [twistedDifferential, hd, e y hy]

end Canon

end
