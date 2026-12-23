/-
Extending a self-map of the model vector space, read in one chart of a manifold, by the identity.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Extension of chart maps by the identity

Let `a` be a point of a manifold `S` with model vector space `E`, and `K` a compact subset of the
target of the extended chart at `a`.  A self-map `g` of `E` that is the identity off `K` and maps
`K` into itself defines a self-map of `S`: read `g` in the chart on the chart preimage of `K`, and
take the identity elsewhere.

## Main definitions and results

* `Manifold.chartExtend I a K g`: the extended map.
* `Manifold.contMDiff_chartExtend`: for a smooth family `g (v, ·)` of such maps, the extended
  family is smooth in the parameter and the point together, when `S` is Hausdorff.
* `Manifold.chartExtend_chartExtend`: extending mutually inverse maps gives mutually inverse
  maps.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I) in
/-- The self-map of the manifold `S` that reads as `g` in the chart at `a` at the points whose
chart coordinate lies in `K`, and is the identity elsewhere. -/
noncomputable def chartExtend (a : S) (K : Set E) (g : E → E) (x : S) : S :=
  open Classical in
  if x ∈ (extChartAt I a).source ∧ extChartAt I a x ∈ K then
    (extChartAt I a).symm (g (extChartAt I a x)) else x

/-- In the chart domain the extension of a map that is the identity off `K` is that map read in
the chart. -/
theorem chartExtend_of_mem_source {a : S} {K : Set E} {g : E → E} (hg : ∀ y, y ∉ K → g y = y)
    {x : S} (hx : x ∈ (extChartAt I a).source) :
    chartExtend I a K g x = (extChartAt I a).symm (g (extChartAt I a x)) := by
  unfold chartExtend
  by_cases hK : extChartAt I a x ∈ K
  · rw [if_pos ⟨hx, hK⟩]
  · rw [if_neg (fun h => hK h.2), hg _ hK, (extChartAt I a).left_inv hx]

/-- Off the chart preimage of `K` the extension is the identity. -/
theorem chartExtend_of_notMem {a : S} {K : Set E} {g : E → E} {x : S}
    (hx : x ∉ (extChartAt I a).symm '' K) :
    chartExtend I a K g x = x := by
  unfold chartExtend
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hx ⟨extChartAt I a x, h2, (extChartAt I a).left_inv h1⟩

/-- The extension of a smooth family of self-maps of the model vector space, each the identity
off the compact set `K` and mapping `K` into itself, is smooth in the parameter and the point
together. -/
theorem contMDiff_chartExtend [IsManifold I ∞ S] [T2Space S] {a : S} {K : Set E}
    (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I a).target) {g : V × E → E} (hg : ContDiff ℝ ∞ g)
    (hid : ∀ v y, y ∉ K → g (v, y) = y) (hmap : ∀ v y, y ∈ K → g (v, y) ∈ K) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞
      (fun p : V × S => chartExtend I a K (fun y => g (p.1, y)) p.2) := by
  set φ := extChartAt I a with hφ
  have hK' : IsClosed (φ.symm '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)).isClosed
  have hmaps : ∀ v y, y ∈ φ.target → g (v, y) ∈ φ.target := by
    intro v y hy
    by_cases hyK : y ∈ K
    · exact hKt (hmap v y hyK)
    · rw [hid v y hyK]; exact hy
  intro p
  by_cases hx : p.2 ∈ φ.source
  · have h1 : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E) ∞ (fun q : V × S => (q.1, φ q.2))
        (univ ×ˢ φ.source) := by
      refine ContMDiffOn.prodMk_space contMDiff_fst.contMDiffOn ?_
      refine (contMDiffOn_extChartAt (x := a)).comp contMDiff_snd.contMDiffOn ?_
      intro q hq
      have := hq.2
      rw [hφ, extChartAt_source] at this
      exact this
    have h2 : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, E) ∞ (fun q : V × S => g (q.1, φ q.2))
        (univ ×ˢ φ.source) :=
      hg.contMDiff.comp_contMDiffOn h1
    have h3 : ContMDiffOn (𝓘(ℝ, V).prod I) I ∞ (fun q : V × S => φ.symm (g (q.1, φ q.2)))
        (univ ×ˢ φ.source) :=
      (contMDiffOn_extChartAt_symm a).comp h2
        (fun q hq => hmaps _ _ (φ.map_source hq.2))
    have hopen : IsOpen ((univ : Set V) ×ˢ φ.source) :=
      isOpen_univ.prod (isOpen_extChartAt_source a)
    have hmem : (univ : Set V) ×ˢ φ.source ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx⟩
    refine (h3.contMDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_mem_source (fun y hy => hid q.1 y hy) hq.2
  · have hx' : p.2 ∉ φ.symm '' K := by
      rintro ⟨y, hy, hyx⟩
      exact hx (hyx ▸ φ.map_target (hKt hy))
    have hopen : IsOpen ((univ : Set V) ×ˢ (φ.symm '' K)ᶜ) := isOpen_univ.prod hK'.isOpen_compl
    have hmem : (univ : Set V) ×ˢ (φ.symm '' K)ᶜ ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx'⟩
    refine (contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_notMem hq.2

/-- Extending a map and then a left inverse of it gives the identity, when the map sends `K`
into itself. -/
theorem chartExtend_chartExtend {a : S} {K : Set E} (hKt : K ⊆ (extChartAt I a).target)
    {g g' : E → E} (hmap : ∀ y ∈ K, g y ∈ K) (hinv : ∀ y, g' (g y) = y) (x : S) :
    chartExtend I a K g' (chartExtend I a K g x) = x := by
  classical
  by_cases hx : x ∈ (extChartAt I a).source ∧ extChartAt I a x ∈ K
  · have h1 : chartExtend I a K g x = (extChartAt I a).symm (g (extChartAt I a x)) := by
      unfold chartExtend
      rw [if_pos hx]
    have h2 : g (extChartAt I a x) ∈ K := hmap _ hx.2
    have h3 : (extChartAt I a).symm (g (extChartAt I a x)) ∈ (extChartAt I a).source :=
      (extChartAt I a).map_target (hKt h2)
    have h4 : extChartAt I a ((extChartAt I a).symm (g (extChartAt I a x))) =
        g (extChartAt I a x) := (extChartAt I a).right_inv (hKt h2)
    rw [h1]
    unfold chartExtend
    rw [if_pos ⟨h3, by rw [h4]; exact h2⟩, h4, hinv, (extChartAt I a).left_inv hx.1]
  · have h1 : chartExtend I a K g x = x := by
      unfold chartExtend
      rw [if_neg hx]
    rw [h1]
    unfold chartExtend
    rw [if_neg hx]

end Manifold
