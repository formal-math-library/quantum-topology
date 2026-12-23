/-
Homogeneous families of transformations of the covectors of a manifold.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentChart
import Canon.Lemmas.MicrolocalSheaf.Geometry.Fragment

/-!
# Families of homogeneous transformations of the punctured cotangent bundle

## Main definitions

* `MicrolocalSheaf.IsCotangentFamily A Ω`: a smooth family, with parameters in `Ω`, of homogeneous
  maps of the non-zero covectors that preserve the Liouville form.
* `MicrolocalSheaf.chartMap e F`: a family given in the coordinates of a chart, extended by the
  identity.
* `MicrolocalSheaf.coordFamily e A`: a family read in the coordinates of a chart.
* `MicrolocalSheaf.timeCovariable A`: minus the Liouville form on the velocity of a family.

## Main statements

* `MicrolocalSheaf.IsCotangentFamily.comp`, `MicrolocalSheaf.IsCotangentFamily.timeCovariable_comp`.
* `MicrolocalSheaf.IsChartOntoModel.isCotangentFamily_chartMap`.
* `MicrolocalSheaf.IsCotangentFamily.isHomogeneousFamilyOn_coordFamily`.
-/

open Filter Topology Set Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth family, with parameters in an open set, of homogeneous maps of the non-zero covectors
into themselves that preserve the Liouville form. -/
structure IsCotangentFamily
    (A : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (Ω : Set P) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen Ω
  /-- The family is smooth. -/
  smooth : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)))
    (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ A (Ω ×ˢ puncturedCotangent 𝓘(ℝ, E))
  /-- Non-zero covectors go to non-zero covectors. -/
  mapsTo : ∀ p ∈ Ω, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A (p, q) ∈ puncturedCotangent 𝓘(ℝ, E)
  /-- The maps are positively homogeneous. -/
  homogeneous : ∀ p ∈ Ω, ∀ c : ℝ, 0 < c → ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
    A (p, ⟨q.proj, c • q.2⟩) = ⟨(A (p, q)).proj, c • (A (p, q)).2⟩
  /-- The Liouville form is preserved at each parameter. -/
  preservesLiouville : ∀ p ∈ Ω, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
    PreservesLiouvilleAt 𝓘(ℝ, E) (fun r => A (p, r)) q

/-- The preservation of the Liouville form, applied to tangent vectors. -/
theorem preservesLiouvilleAt_iff
    {F : Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} :
    PreservesLiouvilleAt 𝓘(ℝ, E) F q ↔ ∀ X,
      covector (F q) (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E) (fun r => (F r).proj) q X) =
        covector q (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E)
          (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M => r.proj) q X) :=
  DFunLike.ext_iff

/-- The non-zero covectors form an open set. -/
theorem isOpen_puncturedCotangent [FiniteDimensional ℝ E] :
    IsOpen (puncturedCotangent 𝓘(ℝ, E) : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨e, he, hqe⟩ := exists_isChartOntoModel (E := E) q.proj
  have h1 : ∀ᶠ r in 𝓝 q, (cotangentCoord e r).2 ≠ 0 :=
    (continuousAt_snd.comp (he.contMDiffAt_cotangentCoord hqe).continuousAt).eventually_ne
      (he.cotangentCoord_snd_ne_zero hqe hq)
  filter_upwards [h1] with r hr hr0
  refine hr (ext_inner_right ℝ fun b => ?_)
  rw [inner_zero_left, inner_cotangentCoord_snd]
  exact DFunLike.congr_fun hr0 _

/-- A family given in the coordinates of a chart, extended by the identity. -/
def chartMap [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph M E) (F : P × E × E → E × E)
    (z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    Manifold.CotangentBundle 𝓘(ℝ, E) M := by
  classical exact
    if z.2.proj ∈ e.source then cotangentCoordInv e (F (z.1, cotangentCoord e z.2)) else z.2

/-- A family read in the coordinates of a chart. -/
def coordFamily [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph M E)
    (A : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (z : P × E × E) : E × E :=
  cotangentCoord e (A (z.1, cotangentCoordInv e z.2))

/-- Minus the Liouville form on the velocity of a family depending on time. -/
def timeCovariable
    (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M) : ℝ :=
  -covector (A z) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (A (s, z.2)).proj) z.1 (1 : ℝ))

namespace IsCotangentFamily

variable [FiniteDimensional ℝ E]
  {A B : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  {Ω Ω' : Set P}

/-- A family is smooth at every point of its domain. -/
theorem contMDiffAt (h : IsCotangentFamily A Ω) {p : P} (hp : p ∈ Ω)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ A (p, q) :=
  h.smooth.contMDiffAt ((h.isOpen.prod isOpen_puncturedCotangent).mem_nhds ⟨hp, hq⟩)

/-- Each map of a family is differentiable. -/
theorem mdifferentiableAt_slice (h : IsCotangentFamily A Ω) {p : P} (hp : p ∈ Ω)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun r => A (p, r)) q :=
  ((h.contMDiffAt hp hq).comp q (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
    (by simp)

/-- Each base point of a family is differentiable. -/
theorem mdifferentiableAt_proj (h : IsCotangentFamily A Ω) {p : P} (hp : p ∈ Ω)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    MDifferentiableAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, E)
      (fun z => (A z).proj) (p, q) :=
  ((contMDiffAt_proj _).comp (p, q) (h.contMDiffAt hp hq)).mdifferentiableAt (n := ∞) (by simp)

omit [FiniteDimensional ℝ E] in
/-- A family restricted to an open set of parameters. -/
theorem mono (h : IsCotangentFamily A Ω) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsCotangentFamily A Ω' where
  isOpen := hΩ'
  smooth := h.smooth.mono (prod_mono hsub subset_rfl)
  mapsTo p hp := h.mapsTo p (hsub hp)
  homogeneous p hp := h.homogeneous p (hsub hp)
  preservesLiouville p hp := h.preservesLiouville p (hsub hp)

/-- The composition of two families at equal parameters. -/
theorem comp (hA : IsCotangentFamily A Ω) (hB : IsCotangentFamily B Ω') :
    IsCotangentFamily (fun z => A (z.1, B z)) (Ω ∩ Ω') where
  isOpen := hA.isOpen.inter hB.isOpen
  smooth := hA.smooth.comp
    (contMDiff_fst.contMDiffOn.prodMk (hB.smooth.mono (prod_mono inter_subset_right subset_rfl)))
    fun z hz => ⟨hz.1.1, hB.mapsTo z.1 hz.1.2 z.2 hz.2⟩
  mapsTo p hp q hq := hA.mapsTo p hp.1 _ (hB.mapsTo p hp.2 q hq)
  homogeneous p hp c hc q hq := by
    simp only [hB.homogeneous p hp.2 c hc q hq]
    exact hA.homogeneous p hp.1 c hc _ (hB.mapsTo p hp.2 q hq)
  preservesLiouville p hp q hq := preservesLiouvilleAt_iff.2 fun X => by
    have hb := hB.mapsTo p hp.2 q hq
    have h1 := mfderiv_comp q
      ((hA.mdifferentiableAt_proj hp.1 hb).comp (B (p, q))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      (hB.mdifferentiableAt_slice hp.2 hq)
    have h2 := (preservesLiouvilleAt_iff.1 (hA.preservesLiouville p hp.1 _ hb))
      (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun r => B (p, r)) q X)
    have h3 := mfderiv_comp q
      ((contMDiffAt_proj (n := ∞) _).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt_slice hp.2 hq)
    refine Eq.trans ?_ (preservesLiouvilleAt_iff.1 (hB.preservesLiouville p hp.2 q hq) X)
    refine Eq.trans ?_ (h2.trans ?_)
    · exact congrArg (covector (A (p, B (p, q)))) (DFunLike.congr_fun h1 X)
    · exact congrArg (covector (B (p, q))) (DFunLike.congr_fun h3 X).symm

end IsCotangentFamily

variable (P E M) in
/-- The identity family. -/
theorem isCotangentFamily_snd :
    IsCotangentFamily (Prod.snd : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) univ where
  isOpen := isOpen_univ
  smooth := contMDiff_snd.contMDiffOn
  mapsTo _ _ _ hq := hq
  homogeneous _ _ _ _ _ _ := rfl
  preservesLiouville _ _ _ _ := rfl

variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph M E} {F G : P × E × E → E × E}
  {S : Set E}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Over the source of the chart the extended family is the given one in coordinates. -/
theorem chartMap_of_mem {z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hz : z.2.proj ∈ e.source) :
    chartMap e F z = cotangentCoordInv e (F (z.1, cotangentCoord e z.2)) := if_pos hz

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Outside the source of the chart the extended family is the identity. -/
theorem chartMap_of_notMem {z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hz : z.2.proj ∉ e.source) : chartMap e F z = z.2 := if_neg hz

namespace IsChartOntoModel

variable (he : IsChartOntoModel e)
include he

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- An extended family that undoes another one in coordinates undoes it. -/
theorem chartMap_chartMap (hG : ∀ z : P × E × E, z.2.2 ≠ 0 → G (z.1, F z) = z.2) {p : P}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    chartMap e G (p, chartMap e F (p, q)) = q := by
  by_cases h : q.proj ∈ e.source
  · rw [chartMap_of_mem (z := (p, q)) h]
    rw [chartMap_of_mem (z := (p, cotangentCoordInv e (F (p, cotangentCoord e q))))
      (by simpa using he.symm_mem_source _), he.cotangentCoord_cotangentCoordInv,
      hG (p, cotangentCoord e q) (he.cotangentCoord_snd_ne_zero h hq),
      he.cotangentCoordInv_cotangentCoord h]
  · rw [chartMap_of_notMem (z := (p, q)) h, chartMap_of_notMem (z := (p, q)) h]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The extended family is the identity at covectors where the given one is, in coordinates. -/
theorem chartMap_eq_self {z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (h : z.2.proj ∈ e.source → F (z.1, cotangentCoord e z.2) = cotangentCoord e z.2) :
    chartMap e F z = z.2 := by
  by_cases hz : z.2.proj ∈ e.source
  · rw [chartMap_of_mem hz, h hz, he.cotangentCoordInv_cotangentCoord hz]
  · exact chartMap_of_notMem hz

/-- The coordinates of a point of the extended family are smooth. -/
theorem contMDiffAt_coordPair {z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hz : z.2.proj ∈ e.source) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, P × E × E) ∞
      (fun w : P × Manifold.CotangentBundle 𝓘(ℝ, E) M => (w.1, cotangentCoord e w.2)) z :=
  contMDiffAt_fst.prodMk_space ((he.contMDiffAt_cotangentCoord hz).comp z contMDiffAt_snd)

/-- A family given in coordinates that is the identity outside a compact set extends to a family
on all covectors. -/
theorem isCotangentFamily_chartMap [T2Space M] (hF : IsHomogeneousFamilyOn F (nonzeroSet P E))
    (hS : IsCompact S) (hFS : ∀ p x, x ∉ S → ∀ ξ : E, ξ ≠ 0 → F (p, x, ξ) = (x, ξ)) :
    IsCotangentFamily (chartMap e F : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) univ := by
  have hoff : ∀ q : Manifold.CotangentBundle 𝓘(ℝ, E) M, q.proj ∉ e.source →
      ∀ᶠ r in 𝓝 q, r ∈ puncturedCotangent 𝓘(ℝ, E) → ∀ p : P, chartMap e F (p, r) = r := by
    intro q hq
    have hc : IsClosed (e.symm '' S) := (hS.image he.contMDiff_symm.continuous).isClosed
    filter_upwards [(hc.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
      (show q.proj ∉ e.symm '' S from fun ⟨y, _, hy⟩ => hq (hy ▸ he.symm_mem_source y))]
      with r hr hr0 p
    refine he.chartMap_eq_self fun hre => hFS p _ (fun hS' => hr ⟨e r.proj, hS', e.left_inv hre⟩) _
      (he.cotangentCoord_snd_ne_zero hre hr0)
  refine ⟨isOpen_univ, fun z hz => ?_, fun p _ q hq => ?_, fun p _ c hc q hq => ?_,
    fun p _ q hq => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : z.2.proj ∈ e.source
    · have hne : (cotangentCoord e z.2).2 ≠ 0 := he.cotangentCoord_snd_ne_zero h hz.2
      refine ((he.contMDiffAt_cotangentCoordInv _).comp z
        (((hF.smooth.contDiffAt (hF.isOpen.mem_nhds (show (z.1, cotangentCoord e z.2) ∈
          nonzeroSet P E from hne))).contMDiffAt).comp z
            (he.contMDiffAt_coordPair h))).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.preimage
        ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds h] with w hw
      exact chartMap_of_mem hw
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hoff z.2 h),
        (isOpen_puncturedCotangent.preimage continuous_snd).mem_nhds hz.2] with w hw hw'
      exact hw hw' w.1
  · by_cases h : q.proj ∈ e.source
    · rw [chartMap_of_mem (z := (p, q)) h]
      exact he.cotangentCoordInv_snd_ne_zero
        (hF.ne_zero _ (he.cotangentCoord_snd_ne_zero h hq))
    · rwa [chartMap_of_notMem (z := (p, q)) h]
  · by_cases h : q.proj ∈ e.source
    · rw [chartMap_of_mem (z := (p, q)) h,
        chartMap_of_mem (z := (p, ⟨q.proj, c • q.2⟩)) h, cotangentCoord_smul,
        hF.map_smul (p, cotangentCoord e q) (he.cotangentCoord_snd_ne_zero h hq) c hc,
        cotangentCoordInv_smul]
    · rw [chartMap_of_notMem (z := (p, q)) h,
        chartMap_of_notMem (z := (p, ⟨q.proj, c • q.2⟩)) h]
  · refine preservesLiouvilleAt_iff.2 fun X => ?_
    by_cases h : q.proj ∈ e.source
    · set g : Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M :=
        fun r => cotangentCoordInv e (F (p, cotangentCoord e r)) with hg
      have hev : (fun r => chartMap e F (p, r)) =ᶠ[𝓝 q] g := by
        filter_upwards [(e.open_source.preimage (FiberBundle.continuous_proj _ _)).mem_nhds h]
          with r hr
        exact chartMap_of_mem (z := (p, r)) hr
      have hne : (p, cotangentCoord e q) ∈ nonzeroSet P E := he.cotangentCoord_snd_ne_zero h hq
      have hc := (he.contMDiffAt_cotangentCoord h).mdifferentiableAt (n := ∞) (by simp)
      have hgd : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) g q :=
        ((he.contMDiffAt_cotangentCoordInv _).mdifferentiableAt (n := ∞) (by simp)).comp q
          (((hF.differentiableAt hne).comp (cotangentCoord e q)
            ((differentiableAt_const p).prodMk differentiableAt_id)).mdifferentiableAt.comp q hc)
      have hFd : HasFDerivAt (fun v : E × E => (F (p, v)).1)
          (((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ F (p, cotangentCoord e q))).comp
            (.inr ℝ P (E × E))) (cotangentCoord e q) :=
        (hF.differentiableAt hne).hasFDerivAt.fst.comp (cotangentCoord e q)
          (hasFDerivAt_prodMk_right p _)
      have h1 := he.inner_mfderiv_cotangentCoord hgd (by simpa [hg] using he.symm_mem_source _) X
      have h2 := he.inner_mfderiv_cotangentCoord mdifferentiableAt_id (x := q) h X
      have e1 : (fun r => (cotangentCoord e (g r)).1) =
          (fun v : E × E => (F (p, v)).1) ∘ cotangentCoord e := funext fun r => by
        simp only [hg, he.cotangentCoord_cotangentCoordInv]; rfl
      have e2 : (fun r => (cotangentCoord e (id r)).1) = Prod.fst ∘ cotangentCoord e := rfl
      rw [e1, (hFd.hasMFDerivAt.comp q hc.hasMFDerivAt).mfderiv] at h1
      rw [e2, ((hasFDerivAt_fst (𝕜 := ℝ) (p := cotangentCoord e q)).hasMFDerivAt.comp q
        hc.hasMFDerivAt).mfderiv] at h2
      have h3 : covector (g q) (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E)
          (fun r => (g r).proj) q X) = covector q (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
            𝓘(ℝ, E) (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M => r.proj) q X) := by
        refine (h1.symm.trans ?_).trans h2
        have h4 : (cotangentCoord e (g q)).2 = (F (p, cotangentCoord e q)).2 := by
          simp only [hg, he.cotangentCoord_cotangentCoordInv]
        rw [h4]
        exact hF.inner_fderiv _ hne _
      have hev' : (fun r => (chartMap e F (p, r)).proj) =ᶠ[𝓝 q] fun r => (g r).proj :=
        hev.mono fun r hr => congrArg TotalSpace.proj hr
      rw [hev'.mfderiv_eq, show chartMap e F (p, q) = g q from hev.self_of_nhds]
      exact h3
    · have hev : (fun r => chartMap e F (p, r)) =ᶠ[𝓝 q] id := by
        filter_upwards [hoff q h, isOpen_puncturedCotangent.mem_nhds hq] with r hr hr'
        exact hr hr' p
      have hev' : (fun r => (chartMap e F (p, r)).proj) =ᶠ[𝓝 q] fun r => r.proj :=
        hev.mono fun r hr => congrArg TotalSpace.proj hr
      rw [hev'.mfderiv_eq, show chartMap e F (p, q) = q from hev.self_of_nhds]

end IsChartOntoModel

/-- A family read in the coordinates of a chart is a family of homogeneous transformations. -/
theorem IsCotangentFamily.isHomogeneousFamilyOn_coordFamily
    {A : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    {Ω : Set P} (h : IsCotangentFamily A Ω) (he : IsChartOntoModel e) :
    IsHomogeneousFamilyOn (coordFamily e A) {z : P × E × E | z.1 ∈ Ω ∧ z.2.2 ≠ 0 ∧
      (A (z.1, cotangentCoordInv e z.2)).proj ∈ e.source} := by
  have hpair : ∀ z : P × E × E, ContMDiffAt 𝓘(ℝ, P × E × E)
      (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) ∞
      (fun w : P × E × E => (w.1, cotangentCoordInv e w.2)) z := fun z =>
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((he.contMDiffAt_cotangentCoordInv _).comp z contDiff_snd.contMDiff.contMDiffAt)
  have hsm : ∀ z : P × E × E, z.1 ∈ Ω → z.2.2 ≠ 0 → ContMDiffAt 𝓘(ℝ, P × E × E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun w => A (w.1, cotangentCoordInv e w.2)) z :=
    fun z hz hz' => (h.contMDiffAt hz (he.cotangentCoordInv_snd_ne_zero hz')).comp z (hpair z)
  refine ⟨?_, fun z hz => hz.2.1, fun z hz c hc => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz c hc => ?_, fun z hz v => ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [(h.isOpen.preimage continuous_fst).mem_nhds hz.1,
      isOpen_nonzeroSet.mem_nhds (show z ∈ nonzeroSet P E from hz.2.1),
      ((FiberBundle.continuous_proj _ _).continuousAt.comp
        (hsm z hz.1 hz.2.1).continuousAt).eventually (e.open_source.mem_nhds hz.2.2)]
      with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · refine ⟨hz.1, smul_ne_zero hc.ne' hz.2.1, ?_⟩
    rw [cotangentCoordInv_smul, h.homogeneous _ hz.1 c hc _
      (he.cotangentCoordInv_snd_ne_zero hz.2.1)]
    exact hz.2.2
  · exact (((he.contMDiffAt_cotangentCoord hz.2.2).comp z
      (hsm z hz.1 hz.2.1)).contDiffAt).contDiffWithinAt
  · exact he.cotangentCoord_snd_ne_zero hz.2.2
      (h.mapsTo _ hz.1 _ (he.cotangentCoordInv_snd_ne_zero hz.2.1))
  · simp only [coordFamily]
    rw [cotangentCoordInv_smul, h.homogeneous _ hz.1 c hc _
      (he.cotangentCoordInv_snd_ne_zero hz.2.1), cotangentCoord_smul]
  · obtain ⟨p, y⟩ := z
    obtain ⟨hp, hy, hA⟩ := hz
    have hq := he.cotangentCoordInv_snd_ne_zero hy
    have hcd := (he.contMDiffAt_cotangentCoordInv y).mdifferentiableAt (n := ∞) (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun w : E × E => A (p, cotangentCoordInv e w)) y :=
      (h.mdifferentiableAt_slice hp hq).comp y hcd
    have hd : DifferentiableAt ℝ (coordFamily e A) (p, y) :=
      (((he.contMDiffAt_cotangentCoord hA).comp (p, y)
        (hsm (p, y) hp hy)).contDiffAt).differentiableAt (by simp)
    have h1 := he.inner_mfderiv_cotangentCoord hgd hA v
    have h2 := he.inner_mfderiv_cotangentCoord (g := cotangentCoordInv e) hcd
      (by simpa using he.symm_mem_source _) v
    have e2 : (fun w : E × E => (cotangentCoord e (cotangentCoordInv e w)).1) = Prod.fst :=
      funext fun w => by rw [he.cotangentCoord_cotangentCoordInv]
    rw [mfderiv_eq_fderiv, e2, fderiv_fst, he.cotangentCoord_cotangentCoordInv] at h2
    rw [mfderiv_eq_fderiv, show (fun w : E × E => (cotangentCoord e (A (p, cotangentCoordInv e w))).1)
      = fun w => (coordFamily e A (p, w)).1 from rfl,
      (show HasFDerivAt (fun w : E × E => (coordFamily e A (p, w)).1) _ y from
        hd.hasFDerivAt.fst.comp y (hasFDerivAt_prodMk_right p y)).fderiv] at h1
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine Eq.trans ?_ ((preservesLiouvilleAt_iff.1 (h.preservesLiouville p hp _ hq)
      (mfderiv 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentCoordInv e) y v)).trans ?_)
    · exact congrArg (covector (A (p, cotangentCoordInv e y))) (DFunLike.congr_fun (mfderiv_comp y
        ((h.mdifferentiableAt_proj hp hq).comp (cotangentCoordInv e y)
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hcd) v)
    · exact congrArg (covector (cotangentCoordInv e y)) (DFunLike.congr_fun (mfderiv_comp y
        ((contMDiffAt_proj (n := ∞) _).mdifferentiableAt (by simp)) hcd) v).symm

section Time

variable {A B : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  {Ω Ω' : Set ℝ}

/-- The covariable of a composition is the sum of the covariables. -/
theorem IsCotangentFamily.timeCovariable_comp (hA : IsCotangentFamily A Ω)
    (hB : IsCotangentFamily B Ω') {t : ℝ} (ht : t ∈ Ω) (ht' : t ∈ Ω')
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    timeCovariable (fun z => A (z.1, B z)) (t, q) =
      timeCovariable A (t, B (t, q)) + timeCovariable B (t, q) := by
  have hb := hB.mapsTo t ht' q hq
  set b := B (t, q)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun s => B (s, q)) t :=
    ((hB.contMDiffAt ht' hq).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)
  have hpA := hA.mdifferentiableAt_proj ht hb
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) t := mdifferentiableAt_id
  have h1 := (hpA.hasMFDerivAt.comp t (hid.hasMFDerivAt.prodMk hγ.hasMFDerivAt)).mfderiv
  have h2 := DFunLike.congr_fun h1 (1 : ℝ)
  have h3 := mfderiv_prod_eq_add_apply
    (v := (((1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun s => B (s, q)) t
      (1 : ℝ)) : ℝ × (E × (E →L[ℝ] ℝ)))) hpA
  have h4 := preservesLiouvilleAt_iff.1 (hA.preservesLiouville t ht _ hb)
    (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun s => B (s, q)) t (1 : ℝ))
  have h5 := DFunLike.congr_fun
    (mfderiv_comp t ((contMDiffAt_proj (n := ∞) _).mdifferentiableAt (by simp)) hγ) (1 : ℝ)
  have hi : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) t (1 : ℝ) = (1 : ℝ) := by
    rw [show (fun s : ℝ => s) = id from rfl, mfderiv_id]; rfl
  simp only [timeCovariable]
  have h6 : covector (A (t, b)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (A (s, B (s, q))).proj) t
      (1 : ℝ)) = covector (A (t, b)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (A (s, b)).proj) t
      (1 : ℝ)) + covector b (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (B (s, q)).proj) t (1 : ℝ)) := by
    have h7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => (A (s, B (s, q))).proj) t (1 : ℝ) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, E) (fun z => (A z).proj) (t, b)
          ((((1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun s => B (s, q)) t
            (1 : ℝ)) : ℝ × (E × (E →L[ℝ] ℝ)))) :=
      h2.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, E)
        (fun z => (A z).proj) (t, b)) (Prod.ext hi rfl))
    exact (congrArg (covector (A (t, b))) (h7.trans h3)).trans ((map_add (covector (A (t, b)))
      _ _).trans (congrArg₂ (· + ·) rfl (h4.trans (congrArg (covector b) h5.symm))))
  change -covector (A (t, b)) _ = _
  rw [h6]
  ring

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- The covariable depends only on the family at nearby times. -/
theorem timeCovariable_congr {t : ℝ} {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (h : ∀ᶠ s in 𝓝 t, A (s, q) = B (s, q)) : timeCovariable A (t, q) = timeCovariable B (t, q) := by
  simp only [timeCovariable, h.self_of_nhds]
  have h' : (fun s => (A (s, q)).proj) =ᶠ[𝓝 t] fun s => (B (s, q)).proj :=
    h.mono fun s hs => congrArg TotalSpace.proj hs
  rw [h'.mfderiv_eq]
  rfl

/-- The covariable of a family given in coordinates. -/
theorem IsChartOntoModel.timeCovariable_chartMap (he : IsChartOntoModel e)
    {F : ℝ × E × E → E × E} (hF : IsHomogeneousFamilyOn F (nonzeroSet ℝ E)) {t : ℝ}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E))
    (hqe : q.proj ∈ e.source) :
    timeCovariable (chartMap e F) (t, q) = familyCovariable F (t, cotangentCoord e q) 1 := by
  set v := cotangentCoord e q
  have hd : DifferentiableAt ℝ (fun s : ℝ => F (s, v)) t :=
    (hF.differentiableAt (q := (t, v)) (he.cotangentCoord_snd_ne_zero hqe hq)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const v))
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun s => cotangentCoordInv e (F (s, v))) t :=
    ((he.contMDiffAt_cotangentCoordInv _).mdifferentiableAt (n := ∞) (by simp)).comp t
      hd.mdifferentiableAt
  rw [timeCovariable_congr (B := fun z => cotangentCoordInv e (F (z.1, cotangentCoord e z.2)))
    (Eventually.of_forall fun s => chartMap_of_mem (z := (s, q)) hqe)]
  have h1 := he.inner_mfderiv_cotangentCoord hgd (by simpa using he.symm_mem_source _) (1 : ℝ)
  have e1 : (fun s : ℝ => (cotangentCoord e (cotangentCoordInv e (F (s, v)))).1) =
      fun s => (F (s, v)).1 := funext fun s => by rw [he.cotangentCoord_cotangentCoordInv]
  rw [mfderiv_eq_fderiv, e1, he.cotangentCoord_cotangentCoordInv,
    (((hF.differentiableAt (q := (t, v))
      (he.cotangentCoord_snd_ne_zero hqe hq)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left t v)).fst :
          HasFDerivAt (fun s : ℝ => (F (s, v)).1) _ t).fderiv] at h1
  simp only [timeCovariable, familyCovariable]
  exact (congrArg Neg.neg h1.symm).trans rfl

end Time

end MicrolocalSheaf
