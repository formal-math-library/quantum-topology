import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

/-!
# The Chern–Simons invariant of a gauge transform

On a compact manifold the exact term in the change of the Chern–Simons form integrates to zero, so
the invariant of `g · A` is that of `A` plus that of the pure gauge connection `g · 0`.
-/

noncomputable section

open Set Filter MeasureTheory Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ}

/-- The density depends only on the germ of the form. -/
theorem chernSimonsDensity_congr {a b : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {t : Fin 3 → ℝ} (h : a =ᶠ[𝓝 t] b) : chernSimonsDensity a t = chernSimonsDensity b t := by
  have hd : ∀ u v, directionalDerivative a t u v = directionalDerivative b t u v := fun u v ↦ by
    ext i j
    have e : (fun z ↦ a z v i j) =ᶠ[𝓝 t] fun z ↦ b z v i j :=
      h.mono fun z hz ↦ congrFun (congrFun (congrFun hz v) i) j
    simp [directionalDerivative, e.fderiv_eq]
  simp only [chernSimonsDensity, hd, h.self_of_nhds]

/-- The exact term is additive in the form. -/
theorem gaugeExactTerm_sum {ι : Type*} (s : Finset ι)
    {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {b : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {t : Fin 3 → ℝ}
    (ha : ∀ᶠ z in 𝓝 t, ∀ v, a z v = ∑ i ∈ s, b i z v)
    (hb : ∀ i ∈ s, ∀ k l, DifferentiableAt ℝ (gaugeBoundaryTerm g (b i) k l) t) :
    gaugeExactTerm g a t = ∑ i ∈ s, gaugeExactTerm g (b i) t := by
  have he : ∀ k l, fderiv ℝ (gaugeBoundaryTerm g a k l) t =
      ∑ i ∈ s, fderiv ℝ (gaugeBoundaryTerm g (b i) k l) t := fun k l ↦ by
    have e : gaugeBoundaryTerm g a k l =ᶠ[𝓝 t] fun z ↦ ∑ i ∈ s, gaugeBoundaryTerm g (b i) k l z :=
      ha.mono fun z hz ↦ by
        simp [gaugeBoundaryTerm, hz, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [e.fderiv_eq, fderiv_fun_sum fun i hi ↦ hb i hi k l]
  simp only [gaugeExactTerm, he, sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The exact term integrates to zero for a form vanishing outside a compact part of the domain. -/
theorem setIntegral_gaugeExactTerm_eq_zero {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {U K : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ g z i j) U)
    (ha : ∀ v i j, ContDiffOn ℝ 1 (fun z ↦ a z v i j) U)
    (h0 : ∀ t ∈ U, t ∉ K → ∀ v, a t v = 0) :
    ∫ t in U, gaugeExactTerm g a t = 0 := by
  classical
  let F : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun k l ↦ U.indicator (gaugeBoundaryTerm g a k l)
  have hFC : ∀ k l, ∀ t ∉ K, F k l t = 0 := fun k l t ht ↦ by
    by_cases hu : t ∈ U
    · simp [F, hu, gaugeBoundaryTerm, h0 t hu ht]
    · simp [F, hu]
  have hFd : ∀ k l, ContDiff ℝ 1 (F k l) := fun k l ↦ contDiff_iff_contDiffAt.2 fun t ↦ by
    by_cases hu : t ∈ U
    · have hn := hU.mem_nhds hu
      have hg1 : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ (g z).conjTranspose i j) t := fun i j ↦
        Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp t
          (((hg j i).contDiffAt hn).of_le one_le_two)
      have hd : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ matrixDeriv g z (coordinateVector k) i j) t :=
        fun i j ↦ (((hg i j).contDiffAt hn).fderiv_right (by norm_num)).clm_apply contDiffAt_const
      refine ContDiffAt.congr_of_eventuallyEq ?_
        (eventually_of_mem hn fun z hz ↦ indicator_of_mem hz _)
      unfold gaugeBoundaryTerm
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        Complex.reCLM.contDiff.contDiffAt.comp t
          (((ContDiffAt.sum fun m _ ↦ (hd i m).mul (hg1 m j))).mul ((ha _ j i).contDiffAt hn))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hu (hKU h)) fun z hz ↦
          hFC k l z hz)
  have hFs : ∀ k l, HasCompactSupport (F k l) := fun k l ↦
    HasCompactSupport.intro hK (hFC k l)
  have hint : ∀ k l (v : Fin 3 → ℝ), Integrable fun t ↦ fderiv ℝ (F k l) t v := fun k l v ↦
    ((hFd k l).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hFs k l).fderiv_apply ℝ v)
  have hzero : ∀ k l (v : Fin 3 → ℝ), ∫ t, fderiv ℝ (F k l) t v = 0 := fun k l v ↦ by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (Fin 3 → ℝ)))
      (f := fun _ ↦ (1 : ℝ)) (g := F k l) (v := v) (by simp)
      (by simpa using hint k l v)
      (by simpa using (hFd k l).continuous.integrable_of_hasCompactSupport (hFs k l))
      (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ (hFd k l).differentiable one_ne_zero x)
    simpa using this
  have he : ∀ t, U.indicator (gaugeExactTerm g a) t = ∑ π : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * fderiv ℝ (F (π 1) (π 2)) t (coordinateVector (π 0)) :=
    fun t ↦ by
    by_cases hu : t ∈ U
    · rw [indicator_of_mem hu, gaugeExactTerm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := F (π 1) (π 2))
        (eventually_of_mem (hU.mem_nhds hu) fun z hz ↦ indicator_of_mem hz _)]
    · rw [indicator_of_notMem hu]
      refine (Finset.sum_eq_zero fun π _ ↦ ?_).symm
      have e : F (π 1) (π 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hu (hKU h)) fun z hz ↦
          hFC _ _ z hz
      simp [e.fderiv_eq]
  rw [← integral_indicator hU.measurableSet, integral_congr_ae (Eventually.of_forall he),
    integral_finsetSum _ fun π _ ↦ (hint _ _ _).const_mul _]
  simp [integral_const_mul, hzero]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {o : ManifoldOrientation I M} {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M}
  {g : M → Matrix (Fin n) (Fin n) ℂ} {A : MatrixOneForm I M n}

omit [I.Boundaryless] in
/-- A smooth real multiple of a connection is one. -/
theorem IsSUConnection.smul (hA : IsSUConnection A) {σ : M → ℝ}
    (hσ : ContMDiff I 𝓘(ℝ, ℝ) ∞ σ) : IsSUConnection fun x ↦ σ x • A x := by
  refine ⟨fun x v ↦ ?_, fun x v ↦ ?_, fun x v i j ↦ ?_⟩
  · show (σ x • A x v).conjTranspose = -(σ x • A x v)
    simp [hA.conjTranspose_eq_neg]
  · show Matrix.trace (σ x • A x v) = 0
    simp [Matrix.trace_smul, hA.trace_eq_zero]
  · exact ((hσ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).smul
      (hA.contDiffOn x v i j)

omit [I.Boundaryless] in
/-- The invariant may be computed in any parametrisations and partition. -/
theorem IsChernSimonsInvariant.eq_sum [T2Space M] {S : ℝ} (h : IsChernSimonsInvariant o A S)
    {m : ℕ} {U : Fin m → Set (Fin 3 → ℝ)} {p : Fin m → (Fin 3 → ℝ) → M} {ρ : Fin m → C(M, ℝ)}
    (hU : ∀ i, IsPositiveParametrisation o (U i) (p i))
    (hρ : ∀ i, HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ p i '' U i)
    (h1 : ∀ x, ∑ i, ρ i x = 1) :
    S = ∑ i, chernSimonsIntegral A (U i) (p i) (ρ i) :=
  h.unique ⟨h.1, h.2.1, m, U, p, ρ, hU, hρ, h1, rfl⟩

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The preimage in the domain of a compact part of the image is compact. -/
theorem IsPositiveParametrisation.isCompact_preimage (hp : IsPositiveParametrisation o U p)
    {K : Set M} (hK : IsCompact K) (hs : K ⊆ p '' U) : IsCompact (U ∩ p ⁻¹' K) := by
  have hemb : Topology.IsOpenEmbedding (U.domRestrict p) := by
    refine .of_continuous_injective_isOpenMap hp.contMDiffOn.continuousOn.domRestrict
      hp.injOn.injective fun V hV ↦ ?_
    obtain ⟨W, hW, rfl⟩ := hV
    have hp2 : IsPositiveParametrisation o (U ∩ W) p :=
      ⟨hp.isOpen.inter hW, hp.injOn.mono inter_subset_left, hp.contMDiffOn.mono inter_subset_left,
        fun t ht ↦ hp.isPositiveFrame t ht.1⟩
    convert hp2.isOpen_image using 1
    ext y
    constructor
    · rintro ⟨⟨t, ht⟩, htW, rfl⟩
      exact ⟨t, ⟨ht, htW⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htW⟩, rfl⟩
      exact ⟨⟨t, ht⟩, htW, rfl⟩
  have h := (hemb.toIsInducing.isCompact_preimage' hK
    (hs.trans (subset_of_eq (Set.range_domRestrict _ _).symm))).image continuous_subtype_val
  convert h using 1
  ext t
  simp [and_comm, Set.domRestrict]

namespace IsGaugeTransformation

variable (hg : IsGaugeTransformation I g) (hp : IsPositiveParametrisation o U p)
include hg hp

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem contDiffOn_comp (i j : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ g (p z) i j) U :=
  ((hg.smooth i j).comp_contMDiffOn hp.contMDiffOn).contDiffOn

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- In coordinates the gauge transform is that of forms on three-space. -/
theorem pullback_gaugeTransform (A : MatrixOneForm I M n) {z : Fin 3 → ℝ} (hz : z ∈ U)
    (v : Fin 3 → ℝ) :
    (gaugeTransform g A).pullback p z v = gaugeTransformed (g ∘ p) (A.pullback p) z v := by
  have e : ∀ i j, fderiv ℝ (fun y ↦ g (p y) i j) z v =
      mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ g y i j) (p z) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I p z v) := fun i j ↦ by
    have := mfderiv_comp z ((hg.smooth i j (p z)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at this
    exact (congrArg (fun L ↦ L v) this :)
  show gaugeTransform g A (p z) _ = _
  rw [gaugeTransform_apply, gaugeTransformed, pureGauge, mul_add, ← mul_assoc]
  congr 2
  ext i j
  exact (e i j).symm

omit [I.Boundaryless] in
/-- In coordinates the change of the density. -/
theorem density_gaugeTransform (hA : IsSUConnection A) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    chernSimonsDensity ((gaugeTransform g A).pullback p) t =
      chernSimonsDensity (A.pullback p) t +
        chernSimonsDensity ((gaugeTransform g (0 : MatrixOneForm I M n)).pullback p) t -
        gaugeExactTerm (g ∘ p) (A.pullback p) t := by
  have hn := hp.isOpen.mem_nhds ht
  have h1 : (gaugeTransform g A).pullback p =ᶠ[𝓝 t] gaugeTransformed (g ∘ p) (A.pullback p) :=
    eventually_of_mem hn fun z hz ↦ funext fun v ↦ pullback_gaugeTransform hg hp A hz v
  have h2 : (gaugeTransform g (0 : MatrixOneForm I M n)).pullback p =ᶠ[𝓝 t] pureGauge (g ∘ p) :=
    eventually_of_mem hn fun z hz ↦ funext fun v ↦ by
      rw [pullback_gaugeTransform hg hp _ hz v, gaugeTransformed]
      simp [MatrixOneForm.pullback]
  rw [chernSimonsDensity_congr h1, chernSimonsDensity_congr h2]
  exact chernSimonsDensity_gaugeTransformed
    (fun i j ↦ ((contDiffOn_comp hg hp i j).contDiffAt hn).of_le (WithTop.coe_le_coe.mpr le_top))
    (Eventually.of_forall fun z ↦ hg.conjTranspose_mul (p z))
    (fun v i j ↦ ((contDiffOn_pullback hA hp v i j).contDiffAt hn).differentiableAt (by simp))

/-- The exact term is integrable against a compactly supported weight. -/
theorem integrableOn_exact [T2Space M] (hA : IsSUConnection A) {r : M → ℝ} (hr : Continuous r)
    (hc : HasCompactSupport r) (hs : tsupport r ⊆ p '' U) :
    IntegrableOn (fun t ↦ r (p t) * gaugeExactTerm (g ∘ p) (A.pullback p) t) U := by
  refine ((((integrableOn_density hA hp hr hc hs).add
    (integrableOn_density (hg.isSUConnection_gaugeTransform isSUConnection_zero) hp hr hc hs)).sub
      (integrableOn_density (hg.isSUConnection_gaugeTransform hA) hp hr hc hs))).congr_fun
        (fun t ht ↦ ?_) hp.isOpen.measurableSet
  simp only [Pi.add_apply, Pi.sub_apply, density_gaugeTransform hg hp hA ht]
  ring

omit hg [I.Boundaryless] [BoundarylessManifold I M] in
/-- The exact term vanishes away from the support of the form. -/
theorem exactTerm_eq_zero {K : Set M} (hK : IsClosed K)
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (h0 : ∀ t ∈ U, p t ∉ K → ∀ v, a t v = 0) {t : Fin 3 → ℝ} (ht : t ∈ U) (h : p t ∉ K) :
    gaugeExactTerm (g ∘ p) a t = 0 := by
  have hn : ∀ᶠ z in 𝓝 t, z ∈ U ∧ p z ∉ K :=
    Filter.inter_mem (hp.isOpen.mem_nhds ht) ((hp.contMDiffAt ht).continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds h))
  refine (gaugeExactTerm_sum (ι := Fin 0) Finset.univ (b := fun i ↦ i.elim0)
    (hn.mono fun z hz v ↦ by rw [h0 z hz.1 hz.2 v]; simp) fun i ↦ i.elim0).trans (by simp)

end IsGaugeTransformation

open IsGaugeTransformation

variable [T2Space M] [CompactSpace M]

/-- On a compact manifold the invariant of `g · A` is that of `A` plus that of `g · 0`. -/
theorem IsChernSimonsInvariant.gaugeTransform {S D : ℝ} (hg : IsGaugeTransformation I g)
    (hS : IsChernSimonsInvariant o A S)
    (hD : IsChernSimonsInvariant o (Canon.gaugeTransform g (0 : MatrixOneForm I M n)) D) :
    IsChernSimonsInvariant o (Canon.gaugeTransform g A) (S + D) := by
  classical
  obtain ⟨hn, hA, m, U, p, ρ, hU, hρ, h1, rfl⟩ := id hS
  have hB := hg.isSUConnection_gaugeTransform hA
  refine ⟨hn, hB, m, U, p, ρ, hU, hρ, h1, ?_⟩
  set X : MatrixOneForm I M n → ∀ i : Fin m, ℝ := fun A' i ↦
    ∫ t in U i, ρ i (p i t) * gaugeExactTerm (g ∘ p i) (A'.pullback (p i)) t with hXdef
  have hsplit : ∀ {k : ℕ} {V : Fin k → Set (Fin 3 → ℝ)} {q : Fin k → (Fin 3 → ℝ) → M}
      {φ : Fin k → C(M, ℝ)}, (∀ i, IsPositiveParametrisation o (V i) (q i)) →
      (∀ i, HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ q i '' V i) →
      ∀ {A' : MatrixOneForm I M n}, IsSUConnection A' → ∀ i,
      chernSimonsIntegral (Canon.gaugeTransform g A') (V i) (q i) (φ i) =
        chernSimonsIntegral A' (V i) (q i) (φ i) +
          chernSimonsIntegral (Canon.gaugeTransform g (0 : MatrixOneForm I M n)) (V i) (q i) (φ i) -
          (1 / (8 * Real.pi ^ 2)) *
            ∫ t in V i, φ i (q i t) * gaugeExactTerm (g ∘ q i) (A'.pullback (q i)) t := by
    intro k V q φ hV hφ A' hA' i
    simp only [chernSimonsIntegral]
    rw [← mul_add, ← mul_sub]
    have ia := integrableOn_density hA' (hV i) (φ i).continuous (hφ i).1 (hφ i).2
    have i0 := integrableOn_density (hg.isSUConnection_gaugeTransform isSUConnection_zero) (hV i)
      (φ i).continuous (hφ i).1 (hφ i).2
    have ie := integrableOn_exact hg (hV i) hA' (φ i).continuous (hφ i).1 (hφ i).2
    rw [← integral_add ia i0, ← integral_sub (Integrable.fun_add ia i0) ie]
    refine congrArg _ (setIntegral_congr_fun (hV i).isOpen.measurableSet fun t ht ↦ ?_)
    simp only [density_gaugeTransform hg (hV i) hA' ht]
    ring
  have hX : ∑ i, X A i = 0 := by
    obtain ⟨σ, hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
      (fun i ↦ p i '' U i) (fun i ↦ (hU i).isOpen_image) fun x _ ↦ by
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1 x]; exact one_ne_zero :
          ∑ i, ρ i x ≠ 0)
        exact mem_iUnion.2 ⟨i, (hρ i).2 (subset_tsupport _ hi)⟩
    have hσs : ∀ x, ∑ j, σ j x = 1 := fun x ↦ by
      rw [← finsum_eq_sum_of_fintype]; exact σ.sum_eq_one (mem_univ x)
    set Aj : Fin m → MatrixOneForm I M n := fun j x ↦ σ j x • A x
    have hAj : ∀ j, IsSUConnection (Aj j) := fun j ↦ hA.smul (σ j).contMDiff
    have hadd : ∀ i, X A i = ∑ j, X (Aj j) i := fun i ↦ by
      simp only [X]
      rw [← integral_finsetSum _ fun j _ ↦ integrableOn_exact hg (hU i) (hAj j)
        (ρ i).continuous (hρ i).1 (hρ i).2]
      refine setIntegral_congr_fun (hU i).isOpen.measurableSet fun t ht ↦ ?_
      have hn := (hU i).isOpen.mem_nhds ht
      rw [← Finset.mul_sum, gaugeExactTerm_sum Finset.univ (b := fun j ↦ (Aj j).pullback (p i))
        (eventually_of_mem hn fun z _ v ↦ by
          simp only [MatrixOneForm.pullback, Aj, LinearMap.smul_apply]
          rw [← Finset.sum_smul, hσs, one_smul])
        fun j _ k l ↦ ?_]
      have hd : ∀ a b,
        DifferentiableAt ℝ (fun z ↦ matrixDeriv (g ∘ p i) z (coordinateVector k) a b) t :=
        fun a b ↦ ((((contDiffOn_comp hg (hU i) a b).contDiffAt hn).fderiv_right (m := 1)
          (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      have hc : ∀ a b, DifferentiableAt ℝ (fun z ↦ (g (p i z)).conjTranspose a b) t := fun a b ↦ by
        simpa using (((contDiffOn_comp hg (hU i) b a).contDiffAt hn).differentiableAt
          (by simp)).star
      unfold gaugeBoundaryTerm
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        Complex.reCLM.differentiableAt.comp t ((DifferentiableAt.fun_sum fun c _ ↦
          (hd a c).fun_mul (hc c b)).fun_mul
            (((contDiffOn_pullback (hAj j) (hU i) (coordinateVector l) b a).contDiffAt
              hn).differentiableAt (by simp)))
    rw [Finset.sum_congr rfl fun i _ ↦ hadd i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hKc : IsCompact (tsupport (σ j)) := (isClosed_tsupport _).isCompact
    obtain ⟨k, hk, hkc, hKk, hkU⟩ : ∃ k, IsCompact k ∧ IsClosed k ∧
        tsupport (σ j) ⊆ interior k ∧ k ⊆ p j '' U j :=
      exists_compact_closed_between hKc (hU j).isOpen_image (hσ j)
    obtain ⟨ψ, hψ1, hψ0, -, -⟩ := exists_continuous_one_zero_of_isCompact hKc
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKk)
    have hψk : tsupport ψ ⊆ k := closure_minimal (fun x hx ↦ interior_subset
      (by_contra fun h ↦ hx (hψ0 h))) hkc
    let φ : Fin m → C(M, ℝ) := fun i ↦ (1 - ψ) * ρ i + if i = j then ψ else 0
    have hφ1 : ∀ x, ∑ i, φ i x = 1 := fun x ↦ by
      have : ∀ i, φ i x = (1 - ψ x) * ρ i x + if i = j then ψ x else 0 := fun i ↦ by
        by_cases h : i = j <;> simp [φ, h]
      simp [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    have hφs : ∀ i, HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ p i '' U i := fun i ↦ by
      refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
      refine (tsupport_add _ _).trans (union_subset (tsupport_mul_subset_right.trans (hρ i).2) ?_)
      by_cases h : i = j
      · subst h; simpa using hψk.trans hkU
      · simp [h, tsupport]
    have hS' : IsChernSimonsInvariant o (Aj j)
        (∑ i, chernSimonsIntegral (Aj j) (U i) (p i) (ρ i)) :=
      ⟨hn, hAj j, m, U, p, ρ, hU, hρ, h1, rfl⟩
    have hT : IsChernSimonsInvariant o (Canon.gaugeTransform g (Aj j))
        (∑ i, chernSimonsIntegral (Canon.gaugeTransform g (Aj j)) (U i) (p i) (ρ i)) :=
      ⟨hn, hg.isSUConnection_gaugeTransform (hAj j), m, U, p, ρ, hU, hρ, h1, rfl⟩
    have key := (hT.eq_sum hU hρ h1).symm.trans (hT.eq_sum hU hφs hφ1)
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit hU hρ (hAj j) i,
      Finset.sum_congr rfl fun i _ ↦ hsplit hU hφs (hAj j) i, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← hS'.eq_sum hU hρ h1, ← hS'.eq_sum hU hφs hφ1, ← hD.eq_sum hU hρ h1,
      ← hD.eq_sum hU hφs hφ1, ← Finset.mul_sum, ← Finset.mul_sum] at key
    have key' := mul_left_cancel₀ (by positivity) (sub_right_injective key)
    refine key'.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hvan : ∀ t ∈ U i, p i t ∉ tsupport (σ j) → ∀ v, (Aj j).pullback (p i) t v = 0 :=
      fun t _ ht v ↦ by
        show σ j (p i t) • A (p i t) _ = 0
        rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
    by_cases hij : i = j
    · subst hij
      refine (setIntegral_congr_fun (hU i).isOpen.measurableSet fun t ht ↦ ?_).trans
        (setIntegral_gaugeExactTerm_eq_zero (g := g ∘ p i) (hU i).isOpen
          ((hU i).isCompact_preimage hKc (hσ i))
          inter_subset_left (fun a b ↦ (contDiffOn_comp hg (hU i) a b).of_le
            (WithTop.coe_le_coe.mpr le_top))
          (fun v a b ↦ (contDiffOn_pullback (hAj i) (hU i) v a b).of_le
            (WithTop.coe_le_coe.mpr le_top))
          fun t ht hK ↦ hvan t ht fun h ↦ hK ⟨ht, h⟩)
      by_cases h : p i t ∈ tsupport (σ i)
      · simp [φ, hψ1 h]
      · rw [exactTerm_eq_zero (hU i) (isClosed_tsupport (σ i)) hvan ht h, mul_zero]
    · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      by_cases h : p i t ∈ tsupport (σ j)
      · simp [φ, hij, hψ1 h]
      · rw [exactTerm_eq_zero (hU i) (isClosed_tsupport (σ j)) hvan ht h, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit hU hρ hA i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← hD.eq_sum hU hρ h1, ← Finset.mul_sum]
  simp [X] at hX
  rw [hX, mul_zero, sub_zero]

end Canon

end
