/-
Framed links moved by maps of the model space of a chart.
-/
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Manifold.ConjOn

/-!
# Framed links moved by maps of a chart

Let `c` be a chart of a manifold `M` on an open set `Z` of a normed space `V`, with inverse `c'`
(`Skein.IsChartOn`), and let `Φ` be a smooth map of `V` which maps `Z` into itself and is the
identity off a compact subset of `Z`.  The map `Skein.chartMap c c' Z Φ` of `M` is `Φ` read in
the chart on `c '' Z` and the identity elsewhere; it is smooth, but in general neither injective
nor an immersion.  If however a family of bands of `M` meets the chart in the image of a set `X`
on which `Φ` is injective with injective derivative, then the bands composed with the map are
again a family of bands: a framed link is carried to a framed link, with its bands and their
parameters.  A smooth one-parameter family of such maps carries a framed link through an isotopy
of bands.

This is the tool for moving strands of a framed link which cross a chart: the maps of the model
need to be controlled on the picture of the link only.

## Main definitions and results

* `Skein.IsChartOn`, `Skein.chartMap`.
* `Skein.IsChartOn.contMDiff_chartMap`: joint smoothness of a family of chart maps.
* `Skein.IsChartOn.chartMap_image`: the image of a set with a given picture in the chart.
* `Skein.IsChartOn.isMovingPiece_chartMap`: a family of chart maps which are injective with
  injective derivative on the picture of a set is a moving piece on the set.
* `Skein.IsChartOn.isBandFamily_chartMap`: the bands of a family composed with a chart map.
* `Skein.IsChartOn.bandIsotopic_chartMap`: the framed links swept out at the times `0` and `1`
  are joined by an isotopy of bands.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {c : V → M} {c' : M → V} {Z K X : Set V} {A : Set M}

variable (I) in
/-- The map `c` is a chart of the manifold `M` on the open subset `Z` of the normed space `V`,
with inverse `c'`: the image `c '' Z` is open, `c` is smooth on `Z`, `c'` is smooth on `c '' Z`
and `c' (c p) = p` for the points `p` of `Z`. -/
structure IsChartOn (c : V → M) (c' : M → V) (Z : Set V) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen Z
  /-- The image is open. -/
  isOpen_image : IsOpen (c '' Z)
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, V) I ∞ c Z
  /-- The inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn I 𝓘(ℝ, V) ∞ c' (c '' Z)
  /-- The inverse undoes the chart. -/
  symm_apply : ∀ p ∈ Z, c' (c p) = p

/-- The map of `M` which is the map `Φ` of the model space read in the chart `c` of `Z`, with
inverse `c'`, on the image `c '' Z`, and the identity elsewhere. -/
def chartMap (c : V → M) (c' : M → V) (Z : Set V) (Φ : V → V) : M → M :=
  conjOn (c '' Z) c' c Φ

namespace IsChartOn

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] in
/-- Off the image `c '' Z` of the chart, the chart map is the identity. -/
theorem chartMap_of_notMem (Φ : V → V) {x : M} (hx : x ∉ c '' Z) :
    chartMap c c' Z Φ x = x :=
  conjOn_of_notMem hx

/-- A chart is injective on its domain `Z`. -/
theorem injOn (h : IsChartOn I c c' Z) : InjOn c Z := fun p hp q hq hpq => by
  rw [← h.symm_apply p hp, ← h.symm_apply q hq, hpq]

/-- In the chart, the chart map is `Φ`. -/
theorem chartMap_apply (h : IsChartOn I c c' Z) (Φ : V → V) {p : V} (hp : p ∈ Z) :
    chartMap c c' Z Φ (c p) = c (Φ p) := by
  rw [chartMap, conjOn_of_mem (mem_image_of_mem c hp), h.symm_apply p hp]

/-- The chart map fixes the points outside the image of a set off which `Φ` is the identity. -/
theorem chartMap_eq_self (h : IsChartOn I c c' Z) {Φ : V → V} (hΦK : ∀ p, p ∉ K → Φ p = p)
    {x : M} (hx : x ∉ c '' K) : chartMap c c' Z Φ x = x := by
  by_cases hxZ : x ∈ c '' Z
  · obtain ⟨p, hp, rfl⟩ := hxZ
    rw [h.chartMap_apply Φ hp, hΦK p fun hpK => hx (mem_image_of_mem c hpK)]
  · exact chartMap_of_notMem Φ hxZ

/-- The image under a chart map of a set which meets the image of the chart in the image of
the set `X`. -/
theorem chartMap_image (h : IsChartOn I c c' Z) (Φ : V → V) (hA : A ∩ c '' Z = c '' X)
    (hXZ : X ⊆ Z) : chartMap c c' Z Φ '' A = (A \ c '' Z) ∪ c '' (Φ '' X) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxZ : x ∈ c '' Z
    · have hxX : x ∈ c '' X := hA ▸ (⟨hx, hxZ⟩ : x ∈ A ∩ c '' Z)
      obtain ⟨p, hp, rfl⟩ := hxX
      rw [h.chartMap_apply Φ (hXZ hp)]
      exact Or.inr ⟨Φ p, ⟨p, hp, rfl⟩, rfl⟩
    · rw [chartMap_of_notMem Φ hxZ]
      exact Or.inl ⟨hx, hxZ⟩
  · rintro (⟨hy, hyZ⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨y, hy, chartMap_of_notMem Φ hyZ⟩
    · have hcp : c p ∈ A ∩ c '' Z := hA ▸ mem_image_of_mem c hp
      exact ⟨c p, hcp.1, h.chartMap_apply Φ (hXZ hp)⟩

/-- A chart map is injective on a set on whose picture in the chart the map of the model space
is injective. -/
theorem injOn_chartMap (h : IsChartOn I c c' Z) {Φ : V → V} (hΦZ : MapsTo Φ Z Z)
    (hA : A ∩ c '' Z = c '' X) (hXZ : X ⊆ Z) (hinj : InjOn Φ X) :
    InjOn (chartMap c c' Z Φ) A := by
  have key : ∀ x ∈ A, x ∈ c '' Z → ∃ p ∈ X, x = c p ∧ chartMap c c' Z Φ x = c (Φ p) := by
    intro x hx hxZ
    have hxX : x ∈ c '' X := hA ▸ (⟨hx, hxZ⟩ : x ∈ A ∩ c '' Z)
    obtain ⟨p, hp, rfl⟩ := hxX
    exact ⟨p, hp, rfl, h.chartMap_apply Φ (hXZ hp)⟩
  intro x hx y hy hxy
  by_cases hxZ : x ∈ c '' Z
  · obtain ⟨p, hp, rfl, hFp⟩ := key x hx hxZ
    by_cases hyZ : y ∈ c '' Z
    · obtain ⟨q, hq, rfl, hFq⟩ := key y hy hyZ
      rw [hFp, hFq] at hxy
      rw [hinj hp hq (h.injOn (hΦZ (hXZ hp)) (hΦZ (hXZ hq)) hxy)]
    · rw [hFp, chartMap_of_notMem Φ hyZ] at hxy
      exact absurd (hxy ▸ mem_image_of_mem c (hΦZ (hXZ hp))) hyZ
  · by_cases hyZ : y ∈ c '' Z
    · obtain ⟨q, hq, rfl, hFq⟩ := key y hy hyZ
      rw [hFq, chartMap_of_notMem Φ hxZ] at hxy
      exact absurd (hxy ▸ mem_image_of_mem c (hΦZ (hXZ hq))) hxZ
    · rwa [chartMap_of_notMem Φ hxZ, chartMap_of_notMem Φ hyZ] at hxy

/-- The image of a compact subset of the domain of a chart is closed. -/
theorem isClosed_image [T2Space M] (h : IsChartOn I c c' Z) (hK : IsCompact K) (hKZ : K ⊆ Z) :
    IsClosed (c '' K) :=
  (hK.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hKZ)).isClosed

/-- **Joint smoothness of a family of chart maps.**  If the maps `Φ u` of the model space are
jointly smooth in the parameter and the point, map the domain `Z` of the chart into itself and
are the identity off a compact subset `K` of `Z`, their chart maps are jointly smooth. -/
theorem contMDiff_chartMap [T2Space M] (h : IsChartOn I c c' Z) (hK : IsCompact K)
    (hKZ : K ⊆ Z) {Φ : ℝ → V → V} (hΦ : ContDiff ℝ ∞ fun p : ℝ × V => Φ p.1 p.2)
    (hΦZ : ∀ u, MapsTo (Φ u) Z Z) (hΦK : ∀ u p, p ∉ K → Φ u p = p) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => chartMap c c' Z (Φ p.1) p.2 := by
  rintro ⟨u, x⟩
  by_cases hx : x ∈ c '' Z
  · obtain ⟨q, hq, rfl⟩ := hx
    have hc' : ContMDiffAt I 𝓘(ℝ, V) ∞ c' (c q) :=
      h.contMDiffOn_symm.contMDiffAt (h.isOpen_image.mem_nhds (mem_image_of_mem c hq))
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        (fun p : ℝ × M => (p.1, c' p.2)) (u, c q) :=
      contMDiffAt_fst.prodMk (hc'.comp (u, c q) contMDiffAt_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (u, c' (c q)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hΦ.contMDiff.contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, V) I ∞ c (Φ u (c' (c q))) := by
      rw [h.symm_apply q hq]
      exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hΦZ u hq))
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => c (Φ p.1 (c' p.2))) (u, c q) :=
      h4.comp (u, c q) (h3.comp (u, c q) h2)
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, c q)).eventually
      (h.isOpen_image.mem_nhds (mem_image_of_mem c hq))] with p hp
    exact conjOn_of_mem hp
  · have hxK : x ∉ c '' K := fun hxK => hx (image_mono hKZ hxK)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, x)).eventually
      ((h.isClosed_image hK hKZ).isOpen_compl.mem_nhds hxK)] with p hp
    exact h.chartMap_eq_self (hΦK p.1) hp

end IsChartOn

/-- If `g ∘ f` is the identity near `x`, with `f` differentiable at `x` and `g` at `f x`, the
differential of `f` at `x` is injective. -/
theorem injective_mfderiv_of_eventually_leftInverse {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) : Injective (mfderiv I J f x) := by
  have h3 : mfderiv I I (fun y => g (f y)) x = (mfderiv J I g (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hg hf
  have h4 : mfderiv I I (fun y => g (f y)) x = mfderiv I I id x :=
    Filter.EventuallyEq.mfderiv_eq hgf
  rw [h4, mfderiv_id] at h3
  have key : ∀ v, mfderiv J I g (f x) (mfderiv I J f x v) = v := fun v =>
    (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

/-- If `f ∘ g` is the identity near `y` and `g y = x`, with `g` differentiable at `y` and `f` at
`x`, the differential of `f` at `x` is surjective. -/
theorem surjective_mfderiv_of_eventually_rightInverse {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {g : N → M} {y : N}
    (hf : MDifferentiableAt I J f (g y)) (hg : MDifferentiableAt J I g y)
    (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z) : Surjective (mfderiv I J f (g y)) := by
  have h3 : mfderiv J J (fun z => f (g z)) y = (mfderiv I J f (g y)).comp (mfderiv J I g y) :=
    mfderiv_comp y hf hg
  have h4 : mfderiv J J (fun z => f (g z)) y = mfderiv J J id y :=
    Filter.EventuallyEq.mfderiv_eq hfg
  rw [h4, mfderiv_id] at h3
  exact fun v => ⟨mfderiv J I g y v, (DFunLike.congr_fun h3 v).symm⟩

namespace IsChartOn

/-- The chart is differentiable at the points of its domain. -/
theorem mdifferentiableAt (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    MDifferentiableAt 𝓘(ℝ, V) I c p :=
  (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The inverse of the chart is differentiable at the points of the image. -/
theorem mdifferentiableAt_symm (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    MDifferentiableAt I 𝓘(ℝ, V) c' (c p) :=
  (h.contMDiffOn_symm.contMDiffAt
    (h.isOpen_image.mem_nhds (mem_image_of_mem c hp))).mdifferentiableAt (by simp)

/-- The chart undoes its inverse near the points of the image. -/
theorem eventually_apply_symm (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    ∀ᶠ y in 𝓝 (c p), c (c' y) = y := by
  filter_upwards [h.isOpen_image.mem_nhds (mem_image_of_mem c hp)] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [h.symm_apply q hq]

/-- The differential of the chart is injective. -/
theorem injective_mfderiv (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    Injective (mfderiv 𝓘(ℝ, V) I c p) := by
  refine injective_mfderiv_of_eventually_leftInverse (g := c') (h.mdifferentiableAt hp)
    (h.mdifferentiableAt_symm hp) ?_
  filter_upwards [h.isOpen.mem_nhds hp] with q hq
  exact h.symm_apply q hq

/-- The differential of the inverse of the chart is injective. -/
theorem injective_mfderiv_symm (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    Injective (mfderiv I 𝓘(ℝ, V) c' (c p)) := by
  refine injective_mfderiv_of_eventually_leftInverse (g := c) (h.mdifferentiableAt_symm hp) ?_
    (h.eventually_apply_symm hp)
  rw [h.symm_apply p hp]
  exact h.mdifferentiableAt hp

/-- The points of the image of the chart are interior points. -/
theorem isInteriorPoint (h : IsChartOn I c c' Z) {p : V} (hp : p ∈ Z) :
    I.IsInteriorPoint (c p) := by
  have h1 : Surjective (mfderiv 𝓘(ℝ, V) I c (c' (c p))) := by
    refine surjective_mfderiv_of_eventually_rightInverse ?_ (h.mdifferentiableAt_symm hp)
      (h.eventually_apply_symm hp)
    rw [h.symm_apply p hp]
    exact h.mdifferentiableAt hp
  rw [h.symm_apply p hp] at h1
  exact (h.mdifferentiableAt hp).isInteriorPoint_of_surjective_mfderiv h1
    BoundarylessManifold.isInteriorPoint

/-- The differential of a chart map is injective at the points of the image of the chart at
which the map of the model space has injective derivative. -/
theorem injective_mfderiv_chartMap (h : IsChartOn I c c' Z) {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦZ : MapsTo Φ Z Z) {p : V} (hp : p ∈ Z) (hd : Injective (fderiv ℝ Φ p)) :
    Injective (mfderiv I I (chartMap c c' Z Φ) (c p)) := by
  have hev : chartMap c c' Z Φ =ᶠ[𝓝 (c p)] fun y => c (Φ (c' y)) := by
    filter_upwards [h.isOpen_image.mem_nhds (mem_image_of_mem c hp)] with y hy
    exact conjOn_of_mem hy
  rw [hev.mfderiv_eq]
  have hΦd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) Φ (c' (c p)) :=
    (hΦ.differentiable (by simp)).differentiableAt.mdifferentiableAt
  have hcd : MDifferentiableAt 𝓘(ℝ, V) I c (Φ (c' (c p))) := by
    rw [h.symm_apply p hp]
    exact h.mdifferentiableAt (hΦZ hp)
  have h1 : mfderiv I 𝓘(ℝ, V) (fun y => Φ (c' y)) (c p) =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Φ (c' (c p))).comp (mfderiv I 𝓘(ℝ, V) c' (c p)) :=
    mfderiv_comp (c p) hΦd (h.mdifferentiableAt_symm hp)
  have h2 : mfderiv I I (fun y => c (Φ (c' y))) (c p) =
      (mfderiv 𝓘(ℝ, V) I c (Φ (c' (c p)))).comp (mfderiv I 𝓘(ℝ, V) (fun y => Φ (c' y)) (c p)) :=
    mfderiv_comp (c p) hcd (hΦd.comp (c p) (h.mdifferentiableAt_symm hp))
  rw [h2, h1, mfderiv_eq_fderiv, h.symm_apply p hp]
  exact (h.injective_mfderiv (hΦZ hp)).comp (hd.comp (h.injective_mfderiv_symm hp))

/-- The differential of a chart map is the identity at the points outside the image of a
closed set off which the map of the model space is the identity. -/
theorem injective_mfderiv_chartMap_of_notMem (h : IsChartOn I c c' Z) {Φ : V → V}
    (hcl : IsClosed (c '' K)) (hΦK : ∀ p, p ∉ K → Φ p = p) {x : M} (hx : x ∉ c '' K) :
    Injective (mfderiv I I (chartMap c c' Z Φ) x) := by
  have hev : chartMap c c' Z Φ =ᶠ[𝓝 x] id := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    exact h.chartMap_eq_self hΦK hy
  rw [hev.mfderiv_eq, mfderiv_id]
  exact fun v w hvw => hvw

/-- **A family of chart maps as a moving piece.**  Let the maps `Φ u` of the model space be
jointly smooth, map the domain `Z` of the chart into itself and be the identity off a compact
subset of `Z`.  Let the set `A` of interior points of `M` meet the image of the chart in the
image of `X`, and let every `Φ u`, `0 ≤ u ≤ 1`, be injective on `X` with injective derivative
at its points.  Then the chart maps of the `Φ u` form a moving piece on `A`. -/
theorem isMovingPiece_chartMap [T2Space M] (h : IsChartOn I c c' Z) (hK : IsCompact K)
    (hKZ : K ⊆ Z) {Φ : ℝ → V → V} (hΦ : ContDiff ℝ ∞ fun p : ℝ × V => Φ p.1 p.2)
    (hΦZ : ∀ u, MapsTo (Φ u) Z Z) (hΦK : ∀ u p, p ∉ K → Φ u p = p)
    (hA : A ∩ c '' Z = c '' X) (hXZ : X ⊆ Z) (hAint : ∀ x ∈ A, I.IsInteriorPoint x)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (Φ u) X)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ X, Injective (fderiv ℝ (Φ u) p)) :
    IsMovingPiece I I (fun u => chartMap c c' Z (Φ u)) A := by
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hcases : ∀ x ∈ A, (∃ p ∈ X, x = c p) ∨ x ∉ c '' Z := by
    intro x hx
    by_cases hxZ : x ∈ c '' Z
    · have hxX : x ∈ c '' X := hA ▸ (⟨hx, hxZ⟩ : x ∈ A ∩ c '' Z)
      obtain ⟨p, hp, rfl⟩ := hxX
      exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr hxZ
  refine ⟨h.contMDiff_chartMap hK hKZ hΦ hΦZ hΦK,
    fun u hu => h.injOn_chartMap (hΦZ u) hA hXZ (hinj u hu), fun u hu x hx => ?_,
    fun u hu x hx => ?_⟩
  · rcases hcases x hx with ⟨p, hp, rfl⟩ | hxZ
    · exact h.injective_mfderiv_chartMap (hΦu u) (hΦZ u) (hXZ hp) (hd u hu p hp)
    · exact h.injective_mfderiv_chartMap_of_notMem (h.isClosed_image hK hKZ) (hΦK u)
        fun hxK => hxZ (image_mono hKZ hxK)
  · rcases hcases x hx with ⟨p, hp, rfl⟩ | hxZ
    · show I.IsInteriorPoint (chartMap c c' Z (Φ u) (c p))
      rw [h.chartMap_apply (Φ u) (hXZ hp)]
      exact h.isInteriorPoint (hΦZ u (hXZ hp))
    · show I.IsInteriorPoint (chartMap c c' Z (Φ u) x)
      rw [chartMap_of_notMem (Φ u) hxZ]
      exact hAint x hx

/-- **The bands of a family composed with a chart map.**  Let the map `Φ` of the model space be
smooth, map the domain `Z` of the chart into itself and be the identity off a compact subset of
`Z`.  If a family of bands of `M` meets the image of the chart in the image of a set `X` on
which `Φ` is injective with injective derivative, then the bands composed with the chart map of
`Φ` form a family of bands, which sweeps out the part of the given bands outside the chart and
the image of `Φ '' X`. -/
theorem isBandFamily_chartMap [T2Space M] (h : IsChartOn I c c' Z) (hK : IsCompact K)
    (hKZ : K ⊆ Z) {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ) (hΦZ : MapsTo Φ Z Z)
    (hΦK : ∀ p, p ∉ K → Φ p = p) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hX : bandSet b ∩ c '' Z = c '' X) (hXZ : X ⊆ Z) (hinj : InjOn Φ X)
    (hd : ∀ p ∈ X, Injective (fderiv ℝ Φ p)) :
    IsBandFamily I (fun i p => chartMap c c' Z Φ (b i p)) ∧
      bandSet (fun i p => chartMap c c' Z Φ (b i p)) =
        (bandSet b \ c '' Z) ∪ c '' (Φ '' X) := by
  have hint : ∀ x ∈ bandSet b, I.IsInteriorPoint x := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact hb.2.2.2.2 i s t ht
  have hmove := h.isMovingPiece_chartMap hK hKZ (Φ := fun _ => Φ) (hΦ.comp contDiff_snd)
    (fun _ => hΦZ) (fun _ => hΦK) hX hXZ hint (fun _ _ => hinj) fun _ _ => hd
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨(hmove.isBandDeformation hb rfl).2 0 h0, ?_⟩
  rw [bandSet_comp, h.chartMap_image Φ hX hXZ]

/-- **A framed link moved by a family of chart maps.**  Let the maps `Φ u` of the model space
be jointly smooth, map the domain `Z` of the chart into itself and be the identity off a compact
subset of `Z`; let the framed link `L` meet the image of the chart in the image of `X`, and let
every `Φ u`, `0 ≤ u ≤ 1`, be injective on `X` with injective derivative at its points.  Then
framed links which are `L` outside the chart and the images of `Φ 0 '' X` and of `Φ 1 '' X`
inside are joined by an isotopy of bands. -/
theorem bandIsotopic_chartMap [T2Space M] (h : IsChartOn I c c' Z) (hK : IsCompact K)
    (hKZ : K ⊆ Z) {Φ : ℝ → V → V} (hΦ : ContDiff ℝ ∞ fun p : ℝ × V => Φ p.1 p.2)
    (hΦZ : ∀ u, MapsTo (Φ u) Z Z) (hΦK : ∀ u p, p ∉ K → Φ u p = p) {L L₀ L₁ : FramedLink I M}
    (hX : (L : Set M) ∩ c '' Z = c '' X) (hXZ : X ⊆ Z)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (Φ u) X)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ X, Injective (fderiv ℝ (Φ u) p))
    (h0 : (L₀ : Set M) = ((L : Set M) \ c '' Z) ∪ c '' (Φ 0 '' X))
    (h1 : (L₁ : Set M) = ((L : Set M) \ c '' Z) ∪ c '' (Φ 1 '' X)) : L₀.BandIsotopic L₁ := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  have hint : ∀ x ∈ (L : Set M), I.IsInteriorPoint x := by
    rw [hLb']
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact hb.2.2.2.2 i s t ht
  have hmove := h.isMovingPiece_chartMap hK hKZ hΦ hΦZ hΦK hX hXZ hint hinj hd
  refine (hmove.isBandDeformation hb hLb').bandIsotopic ?_ ?_
  · rw [h0, bandSet_comp, ← hLb', h.chartMap_image (Φ 0) hX hXZ]
  · rw [h1, bandSet_comp, ← hLb', h.chartMap_image (Φ 1) hX hXZ]

end IsChartOn

end Skein
