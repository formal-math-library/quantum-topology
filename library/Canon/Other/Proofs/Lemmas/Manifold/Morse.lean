/-
Elementary properties of Morse functions.
-/
import Canon.Other.Proofs.Manifold.Morse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Elementary properties of Morse functions

At an interior point, being critical and being non-degenerate can be read in any chart of the
manifold. Non-degenerate critical points of a finite-dimensional manifold are isolated, so a Morse
function on a compact manifold has only finitely many critical points. Critical points,
non-degeneracy and adapted Morse functions are transported by diffeomorphisms.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {x : M}

/-- A function which is `C²` at an interior point is `C²` there in the preferred chart. -/
theorem contDiffAt_comp_extChartAt_symm (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simp only [extChartAt_self_eq] at h
  exact h.contDiffAt (range_mem_nhds_isInteriorPoint hx)

/-- At an interior point where the function is differentiable in the chart, being critical means
that the derivative in the chart vanishes. -/
theorem isCriticalPoint_iff_fderiv_eq_zero (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    IsCriticalPoint I f x ↔ fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  rw [IsCriticalPoint, and_iff_right hf, hf.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_self_eq]
  rw [fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)]
  rfl

/-- The Hessian at a non-degenerate critical point is symmetric. -/
theorem IsNondegenerateCriticalPoint.chartHessian_symm (h : IsNondegenerateCriticalPoint I f x)
    (u v : E) : chartHessian I f x u v = chartHessian I f x v u :=
  (contDiffAt_comp_extChartAt_symm h.1 h.2.1).isSymmSndFDerivAt (by simp) u v

/-- The second derivative of a composition at a point where the outer first derivative vanishes. -/
theorem fderiv_fderiv_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {φ : E → F} {p : E} (hg : ContDiffAt ℝ 2 g (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (h0 : fderiv ℝ g (φ p) = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ φ)) p u v =
      fderiv ℝ (fderiv ℝ g) (φ p) (fderiv ℝ φ p u) (fderiv ℝ φ p v) := by
  have hev : fderiv ℝ (g ∘ φ) =ᶠ[𝓝 p] fun y ↦ (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually (hg.eventually (by simp))] with y h₁ h₂
    exact fderiv_comp y (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) (φ p) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hφ₁ : DifferentiableAt ℝ φ p := hφ.differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g (φ y)) p := hdg.comp p hφ₁
  have hc' : fderiv ℝ (fun y ↦ fderiv ℝ g (φ y)) p =
      (fderiv ℝ (fderiv ℝ g) (φ p)).comp (fderiv ℝ φ p) := fderiv_comp p hdg hφ₁
  rw [hev.fderiv_eq, fderiv_clm_comp hc hdφ, hc']
  simp [h0]

section Charts

variable [IsManifold I ∞ M] {e : OpenPartialHomeomorph M H}

/-- Reading a function at an interior point in two charts: the chart change is a local
diffeomorphism near that point, and it carries one reading to the other. -/
private theorem chartReading (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source)
    (hint : I.IsInteriorPoint x) (f : M → ℝ) :
    ∃ φ : E → E, φ (extChartAt I x x) = e.extend I x ∧ ContDiffAt ℝ ∞ φ (extChartAt I x x) ∧
      Bijective (fderiv ℝ φ (extChartAt I x x)) ∧ e.extend I x ∈ interior (range I) ∧
      f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] (f ∘ (e.extend I).symm) ∘ φ := by
  set c := chartAt H x
  set p := extChartAt I x x
  set φ := I.extendCoordChange c e
  have hc : c ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  have hsrc : φ.source ∈ 𝓝 p := by
    simp only [φ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, Filter.inter_mem_iff]
    refine ⟨mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hint), ?_⟩
    exact c.extend_preimage_mem_nhds (mem_chart_source H x)
      (by rw [OpenPartialHomeomorph.extend_source]; exact e.open_source.mem_nhds hx)
  have hφp : φ p = e.extend I x := by
    simp [φ, p, ModelWithCorners.extendCoordChange, extChartAt, c]
  have hd : ContDiffAt ℝ ∞ φ p := (I.contDiffOn_extendCoordChange hc he).contDiffAt hsrc
  have hbij : Bijective (fderiv ℝ φ p) := by
    have h := I.isInvertible_fderivWithin_extendCoordChange (by simp) hc he (mem_of_mem_nhds hsrc)
    rw [fderivWithin_of_mem_nhds hsrc] at h
    exact h.bijective
  refine ⟨φ, hφp, hd, hbij, ?_, ?_⟩
  · rw [← hφp]
    exact (hd.differentiableAt (by simp)).mem_interior_convex_of_surjective_fderiv hsrc
      I.convex_range I.isClosed_range I.nonempty_interior
      (fun z hz ↦ e.extend_target_subset_range (φ.map_source hz).1) hbij.2
  · filter_upwards [hsrc] with y hy
    have hy' : (c.extend I).symm y ∈ (e.extend I).source := hy.2
    show f ((c.extend I).symm y) = f ((e.extend I).symm (e.extend I ((c.extend I).symm y)))
    rw [(e.extend I).left_inv hy']

/-- A function which is `C²` at an interior point is `C²` in every chart around it. -/
theorem contDiffAt_comp_extend_symm (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source)
    (hint : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (e.extend I).symm) (e.extend I x) := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h := ((contMDiffAt_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (I := I) h2 he)
    (e' := OpenPartialHomeomorph.refl ℝ)
    (IsManifold.subset_maximalAtlas (by simp)) hx (by simp)).1 hf).2
  refine ContDiffWithinAt.contDiffAt (by simpa using h) ?_
  obtain ⟨φ, -, -, -, hint', -⟩ := chartReading he hx hint f
  exact mem_interior_iff_mem_nhds.1 hint'

/-- At an interior point, a critical point of a `C²` function may be read in any chart. -/
theorem isCriticalPoint_iff_fderiv_extend_eq_zero (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (hx : x ∈ e.source) (hint : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    IsCriticalPoint I f x ↔ fderiv ℝ (f ∘ (e.extend I).symm) (e.extend I x) = 0 := by
  obtain ⟨φ, hφp, hφ, hbij, -, hev⟩ := chartReading he hx hint f
  have hg : DifferentiableAt ℝ (f ∘ (e.extend I).symm) (φ (extChartAt I x x)) :=
    hφp ▸ (contDiffAt_comp_extend_symm he hx hint hf).differentiableAt (by simp)
  rw [isCriticalPoint_iff_fderiv_eq_zero hint (hf.mdifferentiableAt (by simp)), hev.fderiv_eq,
    fderiv_comp _ hg (hφ.differentiableAt (by simp)), hφp]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
  ext v
  obtain ⟨w, rfl⟩ := hbij.2 v
  exact DFunLike.congr_fun h w

/-- At an interior critical point, non-degeneracy may be read in any chart. -/
theorem isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source) (hint : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    IsNondegenerateCriticalPoint I f x ↔
      fderiv ℝ (f ∘ (e.extend I).symm) (e.extend I x) = 0 ∧
      ∀ u : E, (∀ v : E, fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x) u v = 0) →
        u = 0 := by
  rw [IsNondegenerateCriticalPoint, and_iff_right hint, and_iff_right hf,
    isCriticalPoint_iff_fderiv_extend_eq_zero he hx hint hf]
  refine and_congr_right fun h0 ↦ ?_
  obtain ⟨φ, hφp, hφ, hbij, -, hev⟩ := chartReading he hx hint f
  have key (u v : E) : chartHessian I f x u v =
      fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x)
        (fderiv ℝ φ (extChartAt I x x) u) (fderiv ℝ φ (extChartAt I x x) v) := by
    rw [chartHessian, hev.fderiv.fderiv_eq, fderiv_fderiv_comp_apply
      (hφp ▸ contDiffAt_comp_extend_symm he hx hint hf) (hφ.of_le (WithTop.coe_le_coe.2 le_top))
        (hφp ▸ h0), hφp]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u', rfl⟩ := hbij.2 u
    rw [h u' fun v ↦ (key u' v).trans (hu _), map_zero]
  · refine hbij.1 ((h _ fun v ↦ ?_).trans (map_zero _).symm)
    obtain ⟨v', rfl⟩ := hbij.2 v
    exact (key u v').symm.trans (hu v')

end Charts

section Isolated

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- A non-degenerate critical point of a smooth function has no other critical point near it. -/
theorem IsNondegenerateCriticalPoint.eventually_not_isCriticalPoint
    (h : IsNondegenerateCriticalPoint I f x) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᶠ y in 𝓝[≠] x, ¬ IsCriticalPoint I f y := by
  have hint := h.1
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  set g := f ∘ (extChartAt I x).symm
  set p := extChartAt I x x
  have hD : HasFDerivAt (fderiv ℝ g) (chartHessian I f x) p :=
    (((contDiffAt_comp_extChartAt_symm hint h.2.1).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)).hasFDerivAt
  have hinj : Injective (chartHessian I f x) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ h.2.2.2 u fun v ↦ by simp [hu]
  obtain ⟨K, -, hK⟩ := (chartHessian I f x).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hne : ∀ᶠ z in 𝓝[≠] p, fderiv ℝ g z ≠ 0 := hD.eventually_ne ⟨K, hK⟩
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source := extChartAt_source_mem_nhds x
  have hI : ∀ᶠ y in 𝓝 x, I.IsInteriorPoint y :=
    (I.isOpen_interior (n := ∞) (by simp)).mem_nhds hint
  have hne' : ∀ᶠ y in 𝓝 x,
      extChartAt I x y ∈ ({p}ᶜ : Set E) → fderiv ℝ g (extChartAt I x y) ≠ 0 :=
    (continuousAt_extChartAt x).eventually (eventually_nhdsWithin_iff.1 hne)
  filter_upwards [nhdsWithin_le_nhds hsrc, nhdsWithin_le_nhds hI, nhdsWithin_le_nhds hne',
    self_mem_nhdsWithin] with y hy hyI hy' hyx hcrit
  refine hy' (fun hp ↦ hyx ((extChartAt I x).injOn hy (mem_extChartAt_source x) hp)) ?_
  exact (isCriticalPoint_iff_fderiv_extend_eq_zero he (by simpa [extChartAt] using hy) hyI
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).1 hcrit

/-- A Morse function on a compact manifold has only finitely many critical points. -/
theorem IsMorseFunction.finite_setOf_isCriticalPoint [CompactSpace M] (h : IsMorseFunction I f) :
    {x | IsCriticalPoint I f x}.Finite := by
  by_contra hinf
  obtain ⟨x, hx⟩ := (Set.not_finite.1 hinf).exists_accPt_principal
  have hfr : ∃ᶠ y in 𝓝[≠] x, IsCriticalPoint I f y := accPt_iff_frequently_nhdsNE.1 hx
  by_cases hcrit : IsCriticalPoint I f x
  · obtain ⟨y, hy, hy'⟩ :=
      (hfr.and_eventually ((h.2 x hcrit).eventually_not_isCriticalPoint h.1)).exists
    exact hy' hy
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  set g := f ∘ (extChartAt I x).symm
  set p := extChartAt I x x
  have hg : ContDiffWithinAt ℝ ∞ g (range I) p := by
    have := (contMDiffAt_iff.1 (h.1.contMDiffAt (x := x))).2
    simpa only [extChartAt_self_eq, modelWithCornersSelf_coe, id_comp] using this
  have hcont : ContinuousWithinAt (fderivWithin ℝ g (range I)) (range I) p :=
    (hg.fderivWithin_right (m := 1) I.uniqueDiffOn (WithTop.coe_le_coe.2 le_top)
      (mem_range_self _)).continuousWithinAt
  have hne : fderivWithin ℝ g (range I) p ≠ 0 := fun h0 ↦ by
    refine hcrit ⟨(h.1.contMDiffAt).mdifferentiableAt (by simp), ?_⟩
    rw [(h.1.contMDiffAt.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_self_eq]
    exact h0
  have hev : ∀ᶠ y in 𝓝 x, fderivWithin ℝ g (range I) (extChartAt I x y) ≠ 0 := by
    have ht : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] p) := (map_extChartAt_nhds (I := I) x).le
    exact ht.eventually (hcont.eventually_ne hne)
  obtain ⟨y, hy, hyne, hysrc⟩ := (hfr.and_eventually
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) x)))).exists
  have hyI : I.IsInteriorPoint y := (h.2 y hy).1
  have hys : y ∈ (chartAt H x).source := extChartAt_source I x ▸ hysrc
  refine hyne ?_
  have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero he hys hyI
    (h.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).1 hy
  obtain ⟨φ, -, -, -, hq, -⟩ := chartReading he hys hyI f
  rw [fderivWithin_of_mem_nhds (s := range I) (x := extChartAt I x y)
    (mem_interior_iff_mem_nhds.1 hq)]
  exact h0

end Isolated

section Diffeomorph

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {g : N → ℝ}

/-- Critical points correspond under a diffeomorphism. -/
theorem isCriticalPoint_comp_diffeomorph_iff (φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsCriticalPoint I (g ∘ φ) x ↔ IsCriticalPoint J g (φ x) := by
  have hφ : MDifferentiableAt I J φ x := φ.mdifferentiable (by simp) x
  constructor
  · rintro ⟨hd, h0⟩
    have hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x) := by
      have h := (show MDifferentiableAt I 𝓘(ℝ, ℝ) (g ∘ φ) (φ.symm (φ x)) by
        rwa [φ.symm_apply_apply]).comp (φ x) (φ.symm.mdifferentiable (by simp) (φ x))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
    refine ⟨hg, ?_⟩
    rw [mfderiv_comp x hg hφ] at h0
    ext v
    obtain ⟨u, rfl⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    exact DFunLike.congr_fun h0 u
  · rintro ⟨hd, h0⟩
    refine ⟨hd.comp x hφ, ?_⟩
    rw [mfderiv_comp x hd hφ, h0]
    exact ContinuousLinearMap.zero_comp _

/-- A non-degenerate critical point pulls back along a local diffeomorphism there. -/
theorem IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt [IsManifold I ∞ M]
    [IsManifold J ∞ N] {φ : M → N} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (h : IsNondegenerateCriticalPoint J g (φ x)) :
    IsNondegenerateCriticalPoint I (g ∘ φ) x := by
  obtain ⟨hint, hg, hc, hn⟩ := h
  have hx : I.IsInteriorPoint x := (hφ.isInteriorPoint_iff (by simp)).2 hint
  have hφd : MDifferentiableAt I J φ x := hφ.mdifferentiableAt (by simp)
  have hφ2 : ContMDiffAt I J 2 φ x := hφ.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hcomp : IsCriticalPoint I (g ∘ φ) x := ⟨hc.1.comp x hφd, by
    rw [mfderiv_comp x hc.1 hφd, hc.2]
    exact ContinuousLinearMap.zero_comp _⟩
  refine ⟨hx, hg.comp x hφ2, hcomp, fun u hu => ?_⟩
  set ψ := extChartAt J (φ x) ∘ φ ∘ (extChartAt I x).symm with hψ
  have hψd : ContDiffAt ℝ 2 ψ (extChartAt I x x) :=
    (contMDiffAt_iff.1 hφ2).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  have hψx : ψ (extChartAt I x x) = extChartAt J (φ x) (φ x) := by simp [hψ]
  have hψ' : fderiv ℝ ψ (extChartAt I x x) = mfderiv I J φ x := by
    rw [hφd.mfderiv]
    exact (fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)).symm
  have hev : (g ∘ φ) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      (g ∘ (extChartAt J (φ x)).symm) ∘ ψ := by
    have hc : ContinuousAt (φ ∘ (extChartAt I x).symm) (extChartAt I x x) :=
      ContinuousAt.comp (by rw [extChartAt_to_inv]; exact hφ.contMDiffAt.continuousAt)
        (continuousAt_extChartAt_symm x)
    have hs : (extChartAt J (φ x)).source ∈ 𝓝 ((φ ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
      rw [comp_apply, extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (φ x)
    filter_upwards [hc.preimage_mem_nhds hs] with y hy
    exact congrArg g ((extChartAt J (φ x)).left_inv hy).symm
  have hG := contDiffAt_comp_extChartAt_symm hint hg
  have h0 : fderiv ℝ (g ∘ (extChartAt J (φ x)).symm) (ψ (extChartAt I x x)) = 0 := by
    rw [hψx]
    exact (isCriticalPoint_iff_fderiv_eq_zero hint (hg.mdifferentiableAt (by simp))).1 hc
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J φ x v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hφ (by simp)) v
  refine e.injective ((hn (e u) fun w => ?_).trans (map_zero e).symm)
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [← hu v, chartHessian, chartHessian, hev.fderiv.fderiv_eq]
  have := fderiv_fderiv_comp_apply (hψx ▸ hG) hψd h0 u v
  rw [hψx, hψ'] at this
  simp only [he]
  exact this.symm

/-- Non-degenerate critical points pull back along diffeomorphisms. -/
theorem IsNondegenerateCriticalPoint.comp_diffeomorph [IsManifold I ∞ M] [IsManifold J ∞ N]
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (h : IsNondegenerateCriticalPoint J g (φ x)) :
    IsNondegenerateCriticalPoint I (g ∘ φ) x :=
  h.comp_isLocalDiffeomorphAt (φ.isLocalDiffeomorph x)

/-- An adapted Morse function pulls back along a diffeomorphism. -/
theorem IsAdaptedMorseFunction.comp_diffeomorph [IsManifold I ∞ M] [IsManifold J ∞ N]
    {A B : Set N} (h : IsAdaptedMorseFunction J g A B) (φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsAdaptedMorseFunction I (g ∘ φ) (φ ⁻¹' A) (φ ⁻¹' B) where
  isMorse := ⟨h.isMorse.1.comp φ.contMDiff, fun _ hx =>
    (h.isMorse.2 _ ((isCriticalPoint_comp_diffeomorph_iff φ).1 hx)).comp_diffeomorph φ⟩
  mem_Icc x := h.mem_Icc _
  preimage_zero := by rw [preimage_comp, h.preimage_zero]
  preimage_one := by rw [preimage_comp, h.preimage_one]
  boundary_eq := by rw [← φ.preimage_boundary (by simp), h.boundary_eq, preimage_union]
  finite_criticalPoints :=
    (h.finite_criticalPoints.preimage φ.injective.injOn).subset fun _ hx ↦
      (isCriticalPoint_comp_diffeomorph_iff φ).1 hx
  injOn_criticalPoints x hx y hy hxy := φ.injective (h.injOn_criticalPoints
    ((isCriticalPoint_comp_diffeomorph_iff φ).1 hx)
    ((isCriticalPoint_comp_diffeomorph_iff φ).1 hy) hxy)
  criticalValue_mem_Ioo hx := h.criticalValue_mem_Ioo
    ((isCriticalPoint_comp_diffeomorph_iff φ).1 hx)

end Diffeomorph

/-- An interior local extremum of a differentiable function is a critical point. -/
theorem isCriticalPoint_of_isLocalExtr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : I.IsInteriorPoint x) (h : IsLocalExtr f x) : IsCriticalPoint I f x := by
  refine ⟨hf.mdifferentiableAt (by simp), ?_⟩
  have hs : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    have := continuousAt_extChartAt_symm (I := I) x
    rwa [ContinuousAt, (extChartAt I x).left_inv (mem_extChartAt_source x)] at this
  have hl : IsLocalExtr (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    rcases h with h | h
    · refine Or.inl ?_
      show ∀ᶠ y in 𝓝 _, _ ≤ f _
      simpa [(extChartAt I x).left_inv (mem_extChartAt_source x)] using hs.eventually h
    · refine Or.inr ?_
      show ∀ᶠ y in 𝓝 _, f _ ≤ _
      simpa [(extChartAt I x).left_inv (mem_extChartAt_source x)] using hs.eventually h
  rw [(hf.mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp]
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx |>
    interior_mono (extChartAt_target_subset_range x)))]
  exact hl.fderiv_eq_zero

end Canon
