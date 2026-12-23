/-
The orientation double cover of a manifold is a covering space whose sections are the
orientations.
-/
import Canon.Lemmas.Manifold.OrientationCover.Basic
import Canon.Manifold.Orientation
import Mathlib.Topology.Covering.Basic

/-!
# The orientation double cover as a covering space

Over the domain of a preferred chart the orientation double cover is the product of the domain
with the two-element set of the orientations of the model vector space
(`Manifold.TwistedIBundle.Cover.localTrivialization`).  Hence its projection is a covering map
(`Manifold.TwistedIBundle.Cover.isCoveringMap_proj`) and has continuous sections over chart domains
through any given point (`Manifold.TwistedIBundle.Cover.exists_continuousOn_section`).

The continuous sections of the projection over the whole manifold are the orientations of the
manifold in the sense of `Manifold.Orientation`
(`Manifold.TwistedIBundle.Cover.continuous_mk_orientation`,
`Manifold.TwistedIBundle.Cover.exists_orientation_of_section`).
-/

open scoped Manifold Topology
open Module Set Bundle

noncomputable section

namespace Manifold

namespace TwistedIBundle.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

open Classical in
/-- The point over `y` whose local orientation read in the preferred chart at `x₀` is `w`; it is
meant for `y` in the domain of that chart. -/
def chartPoint (x₀ : S) (y : S) (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    Cover I S :=
  if h : y ∈ (chartAt H x₀).source then
    mk y ((_root_.Orientation.map (Fin (finrank ℝ E))
      (coordChangeEquiv (I := I) (mem_chart_source H y) h)).symm w)
  else mk y w

/-- The point `chartPoint x₀ y w` of the orientation double cover lies over `y`. -/
theorem proj_chartPoint (x₀ y : S) (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    proj (chartPoint (I := I) x₀ y w) = y := by
  unfold chartPoint
  split_ifs <;> rfl

/-- For `y` in the domain of the preferred chart at `x₀`, the point `chartPoint x₀ y w` is the point
over `y` whose local orientation is the image of `w` under the inverse of the change of coordinates
from the preferred chart at `y` to the preferred chart at `x₀`. -/
theorem chartPoint_of_mem {x₀ y : S} (h : y ∈ (chartAt H x₀).source)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    chartPoint (I := I) x₀ y w = mk y ((_root_.Orientation.map (Fin (finrank ℝ E))
      (coordChangeEquiv (I := I) (mem_chart_source H y) h)).symm w) :=
  dif_pos h

/-- For `y` in the domain of the preferred chart at `x₀`, the local orientation of `chartPoint x₀ y
w` read in that chart is `w`. -/
theorem chartRead_chartPoint {x₀ y : S} (h : y ∈ (chartAt H x₀).source)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    chartRead x₀ (chartPoint (I := I) x₀ y w) = w := by
  rw [chartPoint_of_mem h]
  exact (chartRead_of_mem (ξ := mk y ((_root_.Orientation.map (Fin (finrank ℝ E))
    (coordChangeEquiv (I := I) (mem_chart_source H y) h)).symm w)) h).trans
      ((_root_.Orientation.map (Fin (finrank ℝ E))
        (coordChangeEquiv (I := I) (mem_chart_source H y) h)).apply_symm_apply w)

/-- For a point `ξ` over the domain of the preferred chart at `x₀`, the point over the base point of
`ξ` whose local orientation read in that chart is `chartRead x₀ ξ` is `ξ` itself. -/
theorem chartPoint_chartRead {x₀ : S} {ξ : Cover I S}
    (h : proj ξ ∈ (chartAt H x₀).source) : chartPoint x₀ (proj ξ) (chartRead x₀ ξ) = ξ := by
  rw [chartRead_of_mem h, chartPoint_of_mem h]
  exact ext rfl ((_root_.Orientation.map (Fin (finrank ℝ E))
    (coordChangeEquiv (I := I) (mem_chart_source H (proj ξ)) h)).symm_apply_apply (orient ξ))

/-- Near a point over a chart domain, the local orientation read in that chart is constant. -/
theorem eventually_chartRead_eq (x₀ : S) (ξ : Cover I S)
    (hξ : proj ξ ∈ (chartAt H x₀).source) : ∀ᶠ η in 𝓝 ξ, chartRead x₀ η = chartRead x₀ ξ := by
  obtain ⟨V, hV, -, hiff⟩ := exists_nhds_mem_sheet_iff x₀ ξ hξ
  filter_upwards [sheet_mem_nhds ξ hV] with η hη
  exact (hiff η hη.1).1 (mem_sheet.1 hη).2

/-- Over a chart domain, the point with a given local orientation read in that chart depends
continuously on its base point. -/
theorem continuousOn_chartPoint (x₀ : S) (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ContinuousOn (fun y => chartPoint (I := I) x₀ y w) (chartAt H x₀).source := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  refine (nhds_hasBasis (chartPoint (I := I) x₀ y w)).tendsto_right_iff.2 fun V hV => ?_
  have hξ : proj (chartPoint (I := I) x₀ y w) ∈ (chartAt H x₀).source := by
    rw [proj_chartPoint]
    exact hy
  obtain ⟨V₁, hV₁, -, hiff⟩ := exists_nhds_mem_sheet_iff x₀ (chartPoint (I := I) x₀ y w) hξ
  rw [proj_chartPoint] at hV hV₁
  filter_upwards [hV, hV₁, (chartAt H x₀).open_source.mem_nhds hy] with y' hy' hy₁' hy₀'
  refine mem_sheet.2 ⟨by rw [proj_chartPoint]; exact hy', (hiff _ ?_).2 ?_⟩
  · rw [proj_chartPoint]
    exact hy₁'
  · rw [chartRead_chartPoint hy₀', chartRead_chartPoint hy]

/-- Through every point of the orientation double cover there is a section of the projection
that is continuous on the domain of any given preferred chart containing its base point. -/
theorem exists_continuousOn_section (x₀ : S) (ξ : Cover I S)
    (hξ : proj ξ ∈ (chartAt H x₀).source) :
    ∃ s : S → Cover I S, ContinuousOn s (chartAt H x₀).source ∧
      (∀ y, proj (s y) = y) ∧ s (proj ξ) = ξ :=
  ⟨fun y => chartPoint x₀ y (chartRead x₀ ξ), continuousOn_chartPoint x₀ _,
    fun y => proj_chartPoint x₀ y _, chartPoint_chartRead hξ⟩

section Trivialization

/-- The discrete topology on the set of orientations of the model vector space. -/
local instance orientationTopology :
    TopologicalSpace (_root_.Orientation ℝ E (Fin (finrank ℝ E))) := ⊥

local instance : DiscreteTopology (_root_.Orientation ℝ E (Fin (finrank ℝ E))) := ⟨rfl⟩

/-- The trivialization of the orientation double cover over the domain of the preferred chart at
`x₀`: a point goes to its base point and its local orientation read in that chart. -/
def localTrivialization (x₀ : S) :
    Trivialization (_root_.Orientation ℝ E (Fin (finrank ℝ E)))
      (proj : Cover I S → S) where
  toFun ξ := (proj ξ, chartRead x₀ ξ)
  invFun p := chartPoint x₀ p.1 p.2
  source := proj ⁻¹' (chartAt H x₀).source
  target := (chartAt H x₀).source ×ˢ univ
  map_source' _ hξ := ⟨hξ, mem_univ _⟩
  map_target' p hp := by
    change proj (chartPoint (I := I) x₀ p.1 p.2) ∈ (chartAt H x₀).source
    rw [proj_chartPoint]
    exact hp.1
  left_inv' _ hξ := chartPoint_chartRead hξ
  right_inv' p hp := Prod.ext (proj_chartPoint x₀ p.1 p.2) (chartRead_chartPoint hp.1 p.2)
  open_source := (chartAt H x₀).open_source.preimage continuous_proj
  open_target := (chartAt H x₀).open_source.prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_proj.continuousOn.prodMk fun ξ hξ => ?_
    refine ContinuousAt.continuousWithinAt ?_
    change Filter.Tendsto (chartRead x₀) (𝓝 ξ) (𝓝 (chartRead x₀ ξ))
    rw [nhds_discrete (_root_.Orientation ℝ E (Fin (finrank ℝ E))), Filter.tendsto_pure]
    exact eventually_chartRead_eq x₀ ξ hξ
  continuousOn_invFun := by
    rintro ⟨y, w⟩ ⟨hy, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    change Filter.Tendsto (fun p : S × _root_.Orientation ℝ E (Fin (finrank ℝ E)) =>
      chartPoint (I := I) x₀ p.1 p.2) (𝓝 (y, w)) (𝓝 (chartPoint x₀ y w))
    rw [nhds_prod_eq, nhds_discrete (_root_.Orientation ℝ E (Fin (finrank ℝ E))),
      Filter.prod_pure, Filter.tendsto_map'_iff]
    exact (continuousOn_chartPoint x₀ w).continuousAt ((chartAt H x₀).open_source.mem_nhds hy)
  baseSet := (chartAt H x₀).source
  open_baseSet := (chartAt H x₀).open_source
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The projection of the orientation double cover is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : Cover I S → S) :=
  IsFiberBundle.isCoveringMap fun x => ⟨localTrivialization x, mem_chart_source H x⟩

end Trivialization

/-- An orientation of the manifold gives a continuous section of the orientation double cover. -/
theorem continuous_mk_orientation (o : Orientation I S) :
    Continuous fun x => (mk x (o.toFun x) : Cover I S) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine (nhds_hasBasis (mk x₀ (o.toFun x₀) : Cover I S)).tendsto_right_iff.2
    fun V hV => ?_
  filter_upwards [o.locally_const x₀, hV] with x hx hxV
  exact ⟨hxV, hx⟩

/-- A continuous section of the orientation double cover is given by an orientation of the
manifold. -/
theorem exists_orientation_of_section {s : S → Cover I S} (hs : Continuous s)
    (hpt : ∀ x, proj (s x) = x) : ∃ o : Orientation I S, ∀ x, s x = mk x (o.toFun x) := by
  have key : ∀ (ξ η : Cover I S) (x x₀ : S), proj η = x → proj ξ = x₀ →
      η ∈ sheet ξ univ → ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
        (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ E)) A η.2 = ξ.2 := by
    rintro ξ η _ _ rfl rfl h
    exact h.2
  refine ⟨⟨fun x => (orient (s x) : _root_.Orientation ℝ E (Fin (finrank ℝ E))),
    fun x₀ => ?_⟩, fun x => ?_⟩
  · filter_upwards [hs.continuousAt.eventually (sheet_mem_nhds (s x₀) Filter.univ_mem)]
      with x hx
    exact key (s x₀) (s x) x x₀ (hpt x) (hpt x₀) hx
  · exact ext (hpt x) rfl

end TwistedIBundle.Cover

end Manifold
