/-
Perturbations of a map into a manifold inside one chart onto a vector space.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Pushes in a chart

Let `e` be a chart of `M` onto the whole of a vector space `P` and `f : A → M` a map.  For a
displacement `h : A → P` which vanishes outside a closed set `K` with `f '' K` in the domain of
`e`, the pushed map adds `h` to `f` in the chart and is `f` elsewhere.  It depends smoothly on
`f` and `h` together, so families of pushes are smooth in the parameter and the point; the
immersion and transversality lemmas of general position are applied to such families.

## Main definitions and results

* `TopologicalFour.chartPush e f h`: the pushed map.
* `TopologicalFour.contMDiff_chartPush`: smoothness in families.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {P : Type*} [NormedAddCommGroup P] {A : Type*}

open scoped Classical in
/-- The map `f` with the displacement `h` added in the chart `e`, where `f` lies in its domain. -/
noncomputable def chartPush (e : OpenPartialHomeomorph M P) (f : A → M) (h : A → P) (x : A) : M :=
  if f x ∈ e.source then e.symm (e (f x) + h x) else f x

/-- In the domain of the chart the push adds the displacement. -/
theorem chartPush_of_mem (e : OpenPartialHomeomorph M P) {f : A → M} (h : A → P) {x : A}
    (hx : f x ∈ e.source) : chartPush e f h x = e.symm (e (f x) + h x) :=
  if_pos hx

/-- For a chart onto the whole space, the pushed point, read in the chart, is the sum. -/
theorem chart_chartPush {e : OpenPartialHomeomorph M P} (he : e.target = univ) {f : A → M}
    (h : A → P) {x : A} (hx : f x ∈ e.source) :
    chartPush e f h x ∈ e.source ∧ e (chartPush e f h x) = e (f x) + h x := by
  rw [chartPush_of_mem e h hx]
  exact ⟨e.map_target (he ▸ mem_univ _), e.right_inv (he ▸ mem_univ _)⟩

/-- Where the displacement vanishes, the map is unchanged. -/
theorem chartPush_of_eq_zero (e : OpenPartialHomeomorph M P) (f : A → M) {h : A → P} {x : A}
    (hx : h x = 0) : chartPush e f h x = f x := by
  by_cases hs : f x ∈ e.source
  · rw [chartPush_of_mem e h hs, hx, add_zero, e.left_inv hs]
  · exact if_neg hs

variable [NormedSpace ℝ P] {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {T : Type*} [TopologicalSpace T]
  [ChartedSpace HA T] {n : ℕ∞ω}

/-- **Families of pushes are smooth.**  If `f` and the displacement `h` are `C^n` and `h`
vanishes outside a closed set which `f` sends into the domain of the chart, the pushed map is
`C^n`. -/
theorem contMDiff_chartPush {e : OpenPartialHomeomorph M P}
    (heo : ContMDiffOn IM 𝓘(ℝ, P) n e e.source) (hei : ContMDiff 𝓘(ℝ, P) IM n e.symm)
    {f : T → M} (hf : ContMDiff IA IM n f) {h : T → P} (hh : ContMDiff IA 𝓘(ℝ, P) n h)
    {K : Set T} (hK : IsClosed K) (hKe : MapsTo f K e.source) (h0 : ∀ x, x ∉ K → h x = 0) :
    ContMDiff IA IM n (chartPush e f h) := by
  intro x
  by_cases hx : f x ∈ e.source
  · have hev : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
      hf.continuous.continuousAt (e.open_source.mem_nhds hx)
    refine ContMDiffAt.congr_of_eventuallyEq ?_
      (hev.mono fun y hy => chartPush_of_mem e h hy)
    have h1 : ContMDiffAt IA 𝓘(ℝ, P) n (fun y => e (f y)) x :=
      (heo.contMDiffAt (e.open_source.mem_nhds hx)).comp x (hf x)
    exact hei.contMDiffAt.comp x
      ((contDiff_add (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x (h1.prodMk_space (hh x)))
  · have hev : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isOpen_compl.mem_nhds fun hxK => hx (hKe hxK)
    exact (hf x).congr_of_eventuallyEq (hev.mono fun y hy => chartPush_of_eq_zero e f (h0 y hy))

end TopologicalFour
