/-
The propagator kernel of a flat bundle from that of a covering.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.ConnectionCover
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.KernelCoefficient
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SheetIntegral

/-!
# Propagator kernels and coverings

The propagator kernel of a flat bundle over a covered manifold is the sum over the sheets of the
kernel of the covering bundle.

## Main result

* `StatementNotions.AxelrodSinger.IsConnectionCover.kernel_eq_finsum`.
-/

open MulOpposite Module Set Filter Manifold MeasureTheory Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle G N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) I I''} {Θ' : Q.flatConnections I I'' hQ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : N => TangentSpace (𝓡 3) y)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {B : LinearMap.BilinForm ℝ E} {k : ℕ}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A function times a form with values in the adjoint bundle is one. -/
theorem isAdjointForm_fun_smul {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsAdjointForm Θ fun p => f (P.proj p) • η p := by
  refine ⟨fun a p v => ?_, fun U s hs x₀ => ?_⟩
  · show f (P.proj (op a • p)) • η (op a • p) v = LieGroup.adjoint I G a⁻¹ (f (P.proj p) • η p v)
    rw [P.proj_smul, hη.1]
    exact ((LieGroup.adjoint I G a⁻¹).map_smul (f (P.proj p)) (η p v)).symm
  · have h1 : ContDiffOn ℝ ∞ (fun z => f ((extChartAt (𝓡 3) x₀).symm z))
        (extChartAt (𝓡 3) x₀).target :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    refine ((h1.mono inter_subset_left).smul (hη.2 U s hs x₀)).congr fun z hz => ?_
    show (f (P.proj (s ((extChartAt (𝓡 3) x₀).symm z))) • η (s _)).compContinuousLinearMap _ = _
    rw [(hs.2.2 _ hz.2).1]
    rfl

/-- A form with values in the adjoint bundle takes any value at a given point. -/
theorem exists_isAdjointForm_eq [T2Space M] (q : P.E)
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    ∃ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E, IsAdjointForm Θ ψ ∧ ψ q = a := by
  set y := P.proj q with hy
  obtain ⟨W, t, hWV, hyW, ht, htq⟩ := exists_isParallelSection Θ q (chartAt E₃ y).open_source
    (mem_chart_source E₃ y)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) y).mem_iff.1
    (ht.1.mem_nhds hyW)
  set β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] E := fun z => χ z • chartForm y a z
  refine ⟨sectionExtension I W t β, isAdjointForm_sectionExtension ht (isClosed_tsupport χ) hχ
    (isSmoothFormOn_chartForm χ.contMDiff a hWV) fun z _ hz => ?_, ?_⟩
  · simp [β, image_eq_zero_of_notMem_tsupport hz]
  · have h := sectionForm_sectionExtension (β := β) ht hyW
    refine (congrArg (sectionExtension I W t β) htq).symm.trans (h.trans ?_)
    show χ y • chartForm y a y = a
    rw [χ.eq_one, one_smul]
    refine ContinuousAlternatingMap.ext fun w => ?_
    refine Eq.trans ?_ (chartForm_apply (mem_chart_source E₃ y) a w)
    exact congrArg _ (funext fun i =>
      (tangentCoordChange_self (I := 𝓡 3) (v := w i) (mem_extChartAt_source y)).symm)

/-- A map that preserves metric and orientation at a point carries positive orthonormal frames to
such frames. -/
theorem isPosOrthoFrame_mfderiv_comp {φ : M → N} {x : M}
    (hg : ∀ v w, g'.inner (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) (mfderiv (𝓡 3) (𝓡 3) φ x w) =
      g.inner x v w) (ho : o.PreservesAt o' φ x)
    {F : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) x} (hF : IsPosOrthoFrame g o x F) :
    IsPosOrthoFrame g' o' (φ x) ((mfderiv (𝓡 3) (𝓡 3) φ x).comp F) := by
  obtain ⟨A, hA, hAo⟩ := ho
  obtain ⟨b, hb, hn, hbo⟩ := hF
  refine ⟨b.map A, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [Basis.map_apply, hA, ← hb]
    rfl
  · rw [Basis.map_apply, Basis.map_apply, hA, hA, hg, hn]
  · have hidx : ∀ {m : ℕ} (hm : m = m)
        (u : _root_.Orientation ℝ (TangentSpace (𝓡 3) (φ x)) (Fin m)),
        _root_.Orientation.reindex ℝ _ (finCongr hm) u = u := fun hm u => by simp
    rw [← hAo, ← hbo, ← Basis.orientation_map]
    refine Eq.trans ?_ (hidx _ _).symm
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by
      simp only [Basis.reindex_apply, Basis.map_apply])

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] {φ : M → N} {Φ : P.E → Q.E}
  (h : IsConnectionCover Θ Θ' φ Φ)
  (hg : ∀ x v w, g'.inner (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) (mfderiv (𝓡 3) (𝓡 3) φ x w) =
    g.inner x v w)
  (ho : o.Preserves o' φ)
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {L' : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  (hL : IsPropagatorKernel Θ g o B L) (hL' : IsPropagatorKernel Θ' g' o' B L')
  (hex : ∀ (n : ℕ) (ψ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] E),
    IsAdjointForm Θ' ψ → ∃ η, IsAdjointForm Θ' η ∧ IsTwistedLaplacian Θ' g' o' η ψ)
include h hg ho hL hL' hex

/-- **The pairing of a kernel with a form is the sum over the sheets of a covering.** -/
theorem IsConnectionCover.pairingCoefficient_eq_finsum
    {ψ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hψ : IsAdjointForm Θ' ψ)
    (p : P.E) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) {s : M → P.E}
    (hs : ∀ x, P.proj (s x) = x) {t : N → Q.E} (ht : ∀ y, Q.proj (t y) = y) {y : N}
    (hne : (φ ⁻¹' {y}).Nonempty) (hy : φ (P.proj p) ≠ y) :
    pairingCoefficient g' o' L' ψ (Φ p) ξ
        (fun j => show E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p) (v j)) t y =
      ∑ᶠ x : φ ⁻¹' {y}, pairingCoefficient g o L (coverForm φ Φ ψ) p ξ v s x := by
  borelize M N
  obtain ⟨hfin, W, e, hWV, hW, hyW, het, heφ, hes, hed, hec⟩ := exists_sheets
    h.isLocalDiffeomorph hne (isOpen_compl_singleton (x := φ (P.proj p))) (Ne.symm hy)
  cases nonempty_fintype (φ ⁻¹' {y})
  set v' : Fin k → E₃ := fun j => show E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p) (v j) with hv'
  set a' : N → ℝ := pairingCoefficient g' o' L' ψ (Φ p) ξ v' t with ha'
  set a : M → ℝ := pairingCoefficient g o L (coverForm φ Φ ψ) p ξ v s with ha
  set b : N → ℝ := fun z => ∑ᶠ i, a ((e i).symm z) with hb
  have ha'c : ∀ z ∈ W, ContinuousAt a' z := fun z hz =>
    continuousAt_pairingCoefficient hL' hψ ht (by rw [h.proj]; exact fun hh => hWV hz hh.symm)
  have hac : ∀ x, φ x ∈ W → ContinuousAt a x := fun x hx =>
    continuousAt_pairingCoefficient hL (h.isAdjointForm_coverForm hψ) hs
      fun hh => hWV hx (congrArg φ hh.symm)
  have hsymm : ∀ i, ∀ z ∈ W, φ ((e i).symm z) = z := fun i z hz => by
    have hz' : z ∈ (e i).target := by rwa [het]
    rw [← heφ i ((e i).map_target hz'), (e i).right_inv hz']
  have hbc : ContinuousOn b W := by
    simp only [hb, finsum_eq_sum_of_fintype]
    refine continuousOn_finsetSum _ fun i _ z hz => ?_
    exact ((hac _ (by rw [hsymm i z hz]; exact hz)).comp
      ((e i).continuousAt_symm (by rwa [het]))).continuousWithinAt
  have key : ∀ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → tsupport f ⊆ W →
      ∫ z, f z * a' z ∂Riemannian.volumeMeasure g' =
        ∫ z in W, f z * b z ∂Riemannian.volumeMeasure g' := by
    intro f hf hfW
    have hfψ := isAdjointForm_fun_smul hf hψ
    obtain ⟨α, hα, hlap⟩ := hex k _ hfψ
    obtain ⟨η, hη⟩ : ∃ η, IsTwistedCodiff Θ' g' o' α η := by
      obtain ⟨η, -, -, -, hη, -⟩ := hlap
      exact ⟨η, hη⟩
    have hc' : Continuous fun z => f z * a' z := continuous_of_tsupport fun z hz =>
      hf.continuous.continuousAt.mul (ha'c z (hfW (tsupport_mul_subset_left hz)))
    have hc : Continuous fun x => f (φ x) * a x := continuous_of_tsupport fun x hx => by
      refine (hf.continuous.comp h.isLocalDiffeomorph.contMDiff.continuous).continuousAt.mul
        (hac x (hfW ?_))
      exact tsupport_comp_subset_preimage f h.isLocalDiffeomorph.contMDiff.continuous
        (tsupport_mul_subset_left hx)
    have h1 : HasVolumeIntegral g' o' (fun z => f z * a' z) (B (η (Φ p) v') ξ) := by
      have h3 := (isVolumeCoefficient_pairingCoefficient (g := g')
        (o := o')).isIntegralOverConfigurations_iff.1
          (hL'.2.2.2 k α _ η hα hfψ hlap hη (Φ p) ξ v' t ht)
      have h4 : pairingCoefficient g' o' L' (fun q => f (Q.proj q) • ψ q) (Φ p) ξ v' t =
          fun z => f z * a' z := funext fun z => kernelPairing_smul L' (f z) (by rw [ht]) ξ v' _
      rwa [h4] at h3
    have h2 : HasVolumeIntegral g o (fun x => f (φ x) * a x) (B (η (Φ p) v') ξ) := by
      have h3 := (isVolumeCoefficient_pairingCoefficient (g := g)
        (o := o)).isIntegralOverConfigurations_iff.1
          (hL.2.2.2 k _ _ _ (h.isAdjointForm_coverForm hα) (h.isAdjointForm_coverForm hfψ)
            (h.isTwistedLaplacian_coverForm hg ho hlap) (h.isTwistedCodiff_coverForm hg ho hη)
              p ξ v s hs)
      have h4 : pairingCoefficient g o L (coverForm φ Φ fun q => f (Q.proj q) • ψ q) p ξ v s =
          fun x => f (φ x) * a x := funext fun x => kernelPairing_smul L (f (φ x)) (by
            rw [← congrArg f (congrArg φ (hs x)), ← h.proj]
            rfl) ξ v _
      rwa [h4] at h3
    have e1 := (hasVolumeIntegral_of_continuous (g := g') (o := o') hc').unique h1
    have e2 := (hasVolumeIntegral_of_continuous (g := g) (o := o) hc).unique h2
    have e3 : volumeIntegral g' o' (fun z => f z * a' z) = _ :=
      sum_chartIntegral_density_eq_integral (g := g') (o := o') hc'
    have e4 : volumeIntegral g o (fun x => f (φ x) * a x) = _ :=
      sum_chartIntegral_density_eq_integral (g := g) (o := o) hc
    rw [← e3, e1, ← e2, e4, integral_eq_setIntegral_sum_sheets
      h.isLocalDiffeomorph.contMDiff hg het heφ hed hec hc fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hh => hx (hfW hh), zero_mul]]
    refine setIntegral_congr_fun hW.measurableSet fun z hz => ?_
    simp only [hb, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hsymm i z hz]
  have := Riemannian.isFiniteMeasure_volumeMeasure g'
  have hae : ∀ᵐ z ∂Riemannian.volumeMeasure g', z ∈ W → a' z - b z = 0 := by
    refine hW.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3)
      ((ContinuousOn.sub (fun z hz => (ha'c z hz).continuousWithinAt) hbc).locallyIntegrableOn
        hW.measurableSet) fun f hf _ hfW => ?_
    have hc : ∀ c : N → ℝ, ContinuousOn c W →
        Integrable (fun z => f z * c z) (Riemannian.volumeMeasure g') := fun c hc =>
      Riemannian.Global.integrable_of_continuous g' (continuous_of_tsupport fun z hz =>
        have hz' := hfW (tsupport_mul_subset_left hz)
        hf.continuous.continuousAt.mul (hc.continuousAt (hW.mem_nhds hz')))
    have h1 := key f hf hfW
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hfW hh), zero_mul], ← sub_eq_zero,
      ← integral_sub (hc a' fun z hz => (ha'c z hz).continuousWithinAt) (hc b hbc)] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring)
  have := Riemannian.isOpenPosMeasure_volumeMeasure g'
  have heq : EqOn a' b W := Measure.eqOn_open_of_ae_eq (μ := Riemannian.volumeMeasure g')
    ((ae_restrict_iff' hW.measurableSet).2 (hae.mono fun z hz hzW => sub_eq_zero.1 (hz hzW))) hW
    (fun z hz => (ha'c z hz).continuousWithinAt) hbc
  rw [heq hyW]
  refine finsum_congr fun i => congrArg a ?_
  have h1 := (e i).left_inv (hes i)
  rwa [heφ i (hes i), show φ i = y from i.2] at h1

/-- **The propagator kernel from that of a covering.**  The kernel at two points of the base
bundle, the first lifted to the covering bundle, is the sum of the kernels of the covering at all
lifts of the second. -/
theorem IsConnectionCover.kernel_eq_finsum {p : P.E} {q' : Q.E} (hy : φ (P.proj p) ≠ Q.proj q')
    (hne : (φ ⁻¹' {Q.proj q'}).Nonempty) {q : φ ⁻¹' {Q.proj q'} → P.E}
    (hq : ∀ x, P.proj (q x) = x) (hΦ : ∀ x, Φ (q x) = q')
    {u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {w : φ ⁻¹' {Q.proj q'} → Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ (x : φ ⁻¹' {Q.proj q'}) j,
      (show E₃ from mfderiv (𝓡 3) (𝓡 3) φ x.1 (w x j)) = (u j).2) :
    L' (Φ p) q' (fun j => (show E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p) (u j).1, (u j).2)) =
      ∑ᶠ x, L p (q x) fun j => ((u j).1, w x j) := by
  classical
  have hfin : Finite (φ ⁻¹' {Q.proj q'}) :=
    (exists_sheets h.isLocalDiffeomorph hne isOpen_univ (mem_univ _)).1
  cases nonempty_fintype (φ ⁻¹' {Q.proj q'})
  let D : M → E₃ ≃L[ℝ] E₃ := fun x =>
    (h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  let Λ : φ ⁻¹' {Q.proj q'} → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
    (L p (q x)).compContinuousLinearMap
      (((D (P.proj p)).symm : E₃ →L[ℝ] E₃).prodMap ((D x).symm : E₃ →L[ℝ] E₃))
  obtain ⟨b, hb, -, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g') (o := o')
    (mem_extChartAt_source (I := 𝓡 3) (Q.proj q'))
  have hpos : ∀ (x : M) (y : N), φ x = y → ∀ (K : Q.E → Q.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) {k : ℕ} (ψ : Q.E → E₃ [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E) (v : Fin k → E₃),
      kernelPairing K ψ (Φ p) q' ξ v
          (fun i => D x (positiveFrameMap g o x x (EuclideanSpace.single i 1))) =
        kernelPairing K ψ (Φ p) q' ξ v
          (fun i => positiveFrameMap g' o' y y (EuclideanSpace.single i 1)) := by
    rintro x _ rfl K k ψ ξ v
    exact kernelPairing_eq_of_isPosOrthoFrame (isPosOrthoFrame_mfderiv_comp (hg x) (ho x)
      (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x)))
        (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source _)) _ _ _ _
  have key : L' (Φ p) q' = ∑ x, Λ x := by
    refine eq_of_kernelPairing_eq (L' := fun _ _ => ∑ x, Λ x) (show Basis (Fin 3) ℝ E₃ from b)
      fun k ψ₀ ξ v => ?_
    obtain ⟨ψ, hψ, hψq⟩ := exists_isAdjointForm_eq (Θ := Θ') q' (ψ₀ q')
    let t : N → Q.E := fun z => if Q.proj q' = z then q' else Function.surjInv Q.surjective_proj z
    let s : M → P.E := fun x =>
      if hx : φ x = Q.proj q' then q ⟨x, hx⟩ else Function.surjInv P.surjective_proj x
    have ht : ∀ z, Q.proj (t z) = z := fun z => by
      simp only [t]
      split_ifs with hz
      · exact hz
      · exact Function.surjInv_eq Q.surjective_proj z
    have hs : ∀ x, P.proj (s x) = x := fun x => by
      simp only [s]
      split_ifs with hx
      · exact hq ⟨x, hx⟩
      · exact Function.surjInv_eq P.surjective_proj x
    have h1 := h.pairingCoefficient_eq_finsum hg ho hL hL' hex hψ p ξ
      (fun j => (D (P.proj p)).symm (v j)) hs ht hne hy
    have hframe : ∀ K : Q.E → Q.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
        kernelPairing K ψ₀ (Φ p) q' ξ v b = kernelPairing K ψ (Φ p) q' ξ v fun i =>
          positiveFrameMap g' o' (Q.proj q') (Q.proj q') (EuclideanSpace.single i 1) := fun K => by
      have hw : (b : Fin 3 → E₃) = fun i =>
          positiveFrameMap g' o' (Q.proj q') (Q.proj q') (EuclideanSpace.single i 1) :=
        funext fun i => (hb i).symm.trans (congrArg _ (by simp [FormCoeff.stdBasis]))
      rw [hw]
      simp only [kernelPairing, hψq]
    have hx : ∀ x : φ ⁻¹' {Q.proj q'}, pairingCoefficient g o L (coverForm φ Φ ψ) p ξ
        (fun j => (D (P.proj p)).symm (v j)) s x =
          kernelPairing (fun _ _ => Λ x) ψ (Φ p) q' ξ v fun i =>
            positiveFrameMap g' o' (Q.proj q') (Q.proj q') (EuclideanSpace.single i 1) := by
      intro x
      have hsx : s x = q x := dif_pos x.2
      have h2 := kernelPairing_map L (coverForm φ Φ ψ) p (q x) ξ (fun _ _ => Λ x) ψ (Φ p) q'
        (D (P.proj p)) (D x) (fun a => ?_) (fun a => ?_) (fun j => (D (P.proj p)).symm (v j))
        (fun i => positiveFrameMap g o x x (EuclideanSpace.single i 1))
      · rw [pairingCoefficient, hsx]
        refine h2.symm.trans ?_
        have h3 : (fun j => D (P.proj p) ((D (P.proj p)).symm (v j))) = v :=
          funext fun j => (D (P.proj p)).apply_symm_apply _
        refine (congrArg (fun z => kernelPairing (fun _ _ => Λ x) ψ (Φ p) q' ξ z _) h3).trans ?_
        exact hpos x _ x.2 _ _ _ _
      · refine congrArg (L p (q x)) (funext fun i => ?_)
        exact Prod.ext ((D (P.proj p)).symm_apply_apply _).symm ((D x).symm_apply_apply _).symm
      · show ψ (Φ (q x)) (fun j => mfderiv (𝓡 3) (𝓡 3) φ (P.proj (q x)) (a j)) = _
        rw [hΦ, hq]
        rfl
    refine (hframe L').trans (Eq.trans ?_ (hframe _).symm)
    simp only [finsum_eq_sum_of_fintype, hx] at h1
    have h4 : pairingCoefficient g' o' L' ψ (Φ p) ξ
        (fun j => show E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p) ((D (P.proj p)).symm (v j))) t
          (Q.proj q') = kernelPairing L' ψ (Φ p) q' ξ v fun i =>
            positiveFrameMap g' o' (Q.proj q') (Q.proj q') (EuclideanSpace.single i 1) := by
      have h3 : (fun j => D (P.proj p) ((D (P.proj p)).symm (v j))) = v :=
        funext fun j => (D (P.proj p)).apply_symm_apply _
      rw [pairingCoefficient, show t (Q.proj q') = q' from if_pos rfl]
      exact congrArg (fun z => kernelPairing L' ψ (Φ p) q' ξ z _) h3
    rw [← h4, h1]
    simp only [kernelPairing, ContinuousAlternatingMap.sum_apply, _root_.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_comm
  rw [key, finsum_eq_sum_of_fintype, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => congrArg (L p (q x)) (funext fun j => ?_)
  exact Prod.ext ((D (P.proj p)).symm_apply_apply _)
    ((congrArg (D x).symm (hw x j)).symm.trans ((D x).symm_apply_apply _))

end StatementNotions.AxelrodSinger

end
