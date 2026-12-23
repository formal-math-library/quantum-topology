/-
A surface that maps continuously and injectively into an orientable surface is orientable.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.PlanarChart

/-!
# Orientability of surfaces along continuous injections

Let `M` and `M'` be `C¹` surfaces, both possibly with boundary, with `M'` orientable.  If there
is a continuous injective map `f : M → M'`, then `M` is orientable.  In particular orientability
of a surface is a property of its homeomorphism type; no differentiability of `f` is asked.

By invariance of domain `f` sends interior points to interior points.  Read in planar charts
there, `f` is an injective continuous map of an open set of
the plane, which has a local sign (`Complex.localSign`).  Near each point `x₀` of `M`, also a
boundary point, the interior points in the domain of the chart at `x₀` form a connected set in
the chart, so the local sign of `f` read in the charts at `x₀` and `f x₀` has one value `s x₀`
at the interior points near `x₀`.  The orientation of `M` at `x` is the orientation of `M'` at
`f x`, multiplied by `s x`.  It satisfies the continuity condition of an orientation because the
local sign is multiplicative and the local sign of a change of charts is the sign of its
Jacobian.

## Main results

* `Manifold.exists_isPreconnected_planarChart`: near each point of a surface, the interior
  points lie in a connected set of the planar chart.
* `Manifold.isInteriorPoint_of_continuous_injective`: interior points go to interior points.
* `Manifold.IsOrientableB.of_continuous_injective`: the theorem.
-/

open Set Topology
open scoped Manifold
open Module

namespace Manifold

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- If `x * y` and `y * z` are positive, so is `x * z`. -/
theorem mul_pos_of_mul_pos_of_mul_pos {x y z : ℝ} (h1 : 0 < x * y) (h2 : 0 < y * z) :
    0 < x * z := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hy', hz⟩ | ⟨hy', hz⟩
  · exact mul_pos hx hz
  · exact absurd hy (not_lt.2 hy'.le)
  · exact absurd hy' (not_lt.2 hy.le)
  · exact mul_pos_of_neg_of_neg hx hz

/-- **Interior points near a point of a surface.**  Let `N` be a neighbourhood of the point
`x₀` of a `C¹` surface.  The planar chart at `x₀` has a nonempty preconnected set `S` in its
range, which its inverse maps into `N`, and which contains the images of all interior points
near `x₀`: a half-disc or a disc in the chart. -/
theorem exists_isPreconnected_planarChart (x₀ : M) {N : Set M} (hN : N ∈ 𝓝 x₀) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S.Nonempty ∧ S ⊆ (planarChart I x₀).target ∧
      (∀ w ∈ S, (planarChart I x₀).symm w ∈ N) ∧
      ∀ᶠ x in 𝓝 x₀, I.IsInteriorPoint x → planarChart I x₀ x ∈ S := by
  set z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt I x₀ x₀ with hz₀
  have h1 : (extChartAt I x₀).symm ⁻¹' N ∈ 𝓝 z₀ :=
    (continuousAt_extChartAt_symm x₀).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨r₂, hr₂, hb₂⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x₀)
  set r : ℝ := min r₁ r₂ with hr
  have hrpos : 0 < r := lt_min hr₁ hr₂
  set C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z₀ r ∩ interior (range I) with hC
  have hCconv : Convex ℝ C := (convex_ball z₀ r).inter I.convex_range.interior
  have hCopen : IsOpen C := Metric.isOpen_ball.inter isOpen_interior
  have hCT : C ⊆ interior (extChartAt I x₀).target :=
    interior_maximal (fun c hc => hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hc.1,
      interior_subset hc.2⟩) hCopen
  have hCne : C.Nonempty := by
    have hz : z₀ ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (mem_range_self _)
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 hz r hrpos
    exact ⟨c, by rwa [Metric.mem_ball, dist_comm], hc⟩
  refine ⟨planeToComplex '' C, hCconv.isPreconnected.image _ planeToComplex.continuous.continuousOn,
    hCne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    show planeToComplex.symm (planeToComplex c) ∈ interior (extChartAt I x₀).target
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hCT hc
  · rintro _ ⟨c, hc, rfl⟩
    show (extChartAt I x₀).symm (planeToComplex.symm (planeToComplex c)) ∈ N
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hb₁ (Metric.ball_subset_ball (min_le_left _ _) hc.1)
  · have h2 : ∀ᶠ x in 𝓝 x₀, extChartAt I x₀ x ∈ Metric.ball z₀ r :=
      (continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hrpos)
    filter_upwards [h2, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)]
      with x hx hxs hxi
    have hx' : x ∈ (planarChart I x₀).source := mem_planarChart_source.2 ⟨hxs, hxi⟩
    exact ⟨extChartAt I x₀ x, ⟨hx, interior_mono (extChartAt_target_subset_range x₀) hx'.2⟩, rfl⟩

omit [IsManifold I' 1 M'] in
/-- A continuous injective map of surfaces sends interior points to interior points. -/
theorem isInteriorPoint_of_continuous_injective {f : M → M'} (hf : Continuous f)
    (hi : Function.Injective f) {x : M} (hx : I.IsInteriorPoint x) :
    I'.IsInteriorPoint (f x) := by
  set φ := planarChart I x
  have hxφ : x ∈ φ.source := mem_planarChart_source.2 ⟨mem_chart_source H x, hx⟩
  set V := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source)
  have hV : IsOpen V :=
    φ.isOpen_inter_preimage_symm ((isOpen_extChartAt_source (f x)).preimage hf)
  have hzV : φ x ∈ V := ⟨φ.map_source hxφ, by
    show f (φ.symm (φ x)) ∈ (extChartAt I' (f x)).source
    rw [φ.left_inv hxφ]
    exact mem_extChartAt_source _⟩
  set g : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => extChartAt I' (f x) (f (φ.symm z))
  have hg : ContinuousOn g V := (continuousOn_extChartAt (f x)).comp
    (hf.comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left)) fun z hz => hz.2
  have hgi : InjOn g V := fun a ha b hb hab =>
    φ.symm.injOn ha.1 hb.1 (hi ((extChartAt I' (f x)).injOn ha.2 hb.2 hab))
  have hopen : IsOpen (g '' V) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hV hg hgi
  have hsub : g '' V ⊆ range I' := by
    rintro _ ⟨z, hz, rfl⟩
    exact extChartAt_target_subset_range (f x) ((extChartAt I' (f x)).map_source hz.2)
  have hmem : g (φ x) ∈ interior (range I') :=
    interior_maximal hsub hopen (mem_image_of_mem g hzV)
  rw [show g (φ x) = extChartAt I' (f x) (f x) by
    simp only [g]; rw [φ.left_inv hxφ]] at hmem
  exact hmem

/-- **Orientability along a continuous injection.**  A `C¹` surface, possibly with boundary,
which has a continuous injective map into an orientable `C¹` surface, possibly with boundary, is
orientable. -/
theorem IsOrientableB.of_continuous_injective {f : M → M'}
    (hf : Continuous f) (hi : Function.Injective f) (h : IsOrientableB I' M') :
    IsOrientableB I M := by
  classical
  obtain ⟨o'⟩ := h
  let ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hτ := o'.eventually_sign_mul_det_pos ω
  -- the domain of a planar chart of the surface without boundary
  have hsrc' : ∀ {y₀ : M'} {x : M}, I.IsInteriorPoint x → f x ∈ (chartAt H' y₀).source →
      f x ∈ (planarChart I' y₀).source := fun hx hy =>
    mem_planarChart_source.2 ⟨hy, isInteriorPoint_of_continuous_injective hf hi hx⟩
  have hN : ∀ x₀ : M, f ⁻¹' (chartAt H' (f x₀)).source ∈ 𝓝 x₀ := fun x₀ =>
    hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))
  -- the sign of the map at the interior points near a point
  have hA : ∀ x₀ : M, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ x in 𝓝 x₀, I.IsInteriorPoint x →
      Complex.localSign (planarChart I' (f x₀) ∘ f ∘ (planarChart I x₀).symm)
        (planarChart I x₀ x) = s := by
    intro x₀
    obtain ⟨S, hS, ⟨w₀, hw₀⟩, hST, hSN, hev⟩ :=
      exists_isPreconnected_planarChart (I := I) x₀ (hN x₀)
    have hSdom : S ⊆ (planarChart I x₀).planarDom (planarChart I' (f x₀)) f := fun w hw =>
      ⟨hST hw, hsrc' (mem_planarChart_source.1 ((planarChart I x₀).map_target (hST hw))).2
        (hSN w hw)⟩
    refine ⟨Complex.localSign (planarChart I' (f x₀) ∘ f ∘ (planarChart I x₀).symm) w₀,
      Complex.localSign_eq_one_or _ w₀, ?_⟩
    filter_upwards [hev] with x hx hxi
    exact Complex.localSign_eq_of_isPreconnected (OpenPartialHomeomorph.isOpen_planarDom hf)
      (OpenPartialHomeomorph.continuousOn_planarRead hf)
      (OpenPartialHomeomorph.injOn_planarRead hi) hS hSdom (hx hxi) hw₀
  choose s hs1 hs using hA
  -- interior points are dense
  have hdense : ∀ x₀ : M, ∃ᶠ x in 𝓝 x₀, I.IsInteriorPoint x := by
    intro x₀
    refine Filter.frequently_iff.2 fun {U} hU => ?_
    obtain ⟨S, -, ⟨w₀, hw₀⟩, hST, hSN, -⟩ := exists_isPreconnected_planarChart (I := I) x₀ hU
    exact ⟨_, hSN w₀ hw₀,
      (mem_planarChart_source (I := I).1 ((planarChart I x₀).map_target (hST hw₀))).2⟩
  suffices hsign : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, 0 < s x * o'.sign ω (f x) *
      (s x₀ * o'.sign ω (f x₀)) * (tangentCoordChange I x x₀ x).det by
    obtain ⟨o, -⟩ := Orientation.exists_of_sign (I := I) ω (fun x => s x * o'.sign ω (f x)) hsign
    exact ⟨o⟩
  intro x₀
  have e1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have e3 : ∀ᶠ x in 𝓝 x₀, 0 < o'.sign ω (f x) * o'.sign ω (f x₀) *
      (tangentCoordChange I' (f x) (f x₀) (f x)).det := hf.continuousAt.eventually (hτ (f x₀))
  filter_upwards [e1, hN x₀, e3, (hs x₀).eventually_nhds] with x h1 h2 h3 h4
  -- an interior point near `x`
  have f3 : ∀ᶠ x' in 𝓝 x, x' ∈ (chartAt H x).source ∧ x' ∈ (chartAt H x₀).source :=
    ((chartAt H x).open_source.inter (chartAt H x₀).open_source).mem_nhds
      ⟨mem_chart_source H x, h1⟩
  have f4 : ∀ᶠ x' in 𝓝 x, f x' ∈ (chartAt H' (f x)).source ∧
      f x' ∈ (chartAt H' (f x₀)).source :=
    hf.continuousAt.preimage_mem_nhds
      (((chartAt H' (f x)).open_source.inter (chartAt H' (f x₀)).open_source).mem_nhds
        ⟨mem_chart_source H' (f x), h2⟩)
  have f5 := eventually_det_tangentCoordChange_mul_pos (I := I) (mem_chart_source H x) h1
  have f6 : ∀ᶠ x' in 𝓝 x, 0 < (tangentCoordChange I' (f x₀) (f x) (f x')).det *
      (tangentCoordChange I' (f x₀) (f x) (f x)).det :=
    hf.continuousAt.eventually
      (eventually_det_tangentCoordChange_mul_pos (I := I') h2 (mem_chart_source H' (f x)))
  obtain ⟨x', hx'i, hx's, hx'4, ⟨hx'c, hx'c₀⟩, ⟨hfx'c, hfx'c₀⟩, hx'5, hx'6⟩ :=
    ((hdense x).and_eventually ((hs x).and (h4.and (f3.and (f4.and (f5.and f6)))))).exists
  have hxΦ : x' ∈ (planarChart I x).source := mem_planarChart_source.2 ⟨hx'c, hx'i⟩
  have hxΦ₀ : x' ∈ (planarChart I x₀).source := mem_planarChart_source.2 ⟨hx'c₀, hx'i⟩
  have hJ' := localSign_planarChart_mul_det_pos (I := I') (x := f x₀) (x₀ := f x) (y := f x')
    (hsrc' hx'i hfx'c₀) (hsrc' hx'i hfx'c)
  have hJ := localSign_planarChart_mul_det_pos (I := I) (x := x) (x₀ := x₀) (y := x') hxΦ hxΦ₀
  have hsx : s x = Complex.localSign (planarChart I' (f x) ∘ (planarChart I' (f x₀)).symm)
      (planarChart I' (f x₀) (f x')) * (s x₀ *
        Complex.localSign (planarChart I x₀ ∘ (planarChart I x).symm) (planarChart I x x')) := by
    rw [← hx's hx'i, ← hx'4 hx'i,
      OpenPartialHomeomorph.localSign_planarRead_codomain (Ψ := planarChart I' (f x₀)) hf hi hxΦ
        (hsrc' hx'i hfx'c₀) (hsrc' hx'i hfx'c),
      OpenPartialHomeomorph.localSign_planarRead_domain (Φ := planarChart I x₀) hf hi hxΦ₀ hxΦ
        (hsrc' hx'i hfx'c₀)]
  have hinv := det_tangentCoordChange_mul_det (I := I') (x := f x) (x₀ := f x₀) (y := f x)
    (mem_chart_source H' (f x)) h2
  set a := Complex.localSign (planarChart I' (f x) ∘ (planarChart I' (f x₀)).symm)
    (planarChart I' (f x₀) (f x'))
  set b := Complex.localSign (planarChart I x₀ ∘ (planarChart I x).symm) (planarChart I x x')
  -- the sign bookkeeping
  have hb : 0 < b * (tangentCoordChange I x x₀ x).det := mul_pos_of_mul_pos_of_mul_pos hJ hx'5
  have ha1 : 0 < a * (tangentCoordChange I' (f x₀) (f x) (f x)).det :=
    mul_pos_of_mul_pos_of_mul_pos hJ' hx'6
  have ha2 : 0 < a * (tangentCoordChange I' (f x) (f x₀) (f x)).det :=
    mul_pos_of_mul_pos_of_mul_pos ha1 (by rw [hinv]; exact one_pos)
  have ha3 : 0 < a * (o'.sign ω (f x) * o'.sign ω (f x₀)) :=
    mul_pos_of_mul_pos_of_mul_pos ha2 (by rw [mul_comm]; exact h3)
  have hs0 : s x₀ * s x₀ = 1 := by rcases hs1 x₀ with h | h <;> rw [h] <;> norm_num
  have key : s x * o'.sign ω (f x) * (s x₀ * o'.sign ω (f x₀)) *
      (tangentCoordChange I x x₀ x).det =
      (s x₀ * s x₀) * ((a * (o'.sign ω (f x) * o'.sign ω (f x₀))) *
        (b * (tangentCoordChange I x x₀ x).det)) := by
    rw [hsx]
    ring
  rw [key, hs0, one_mul]
  exact mul_pos ha3 hb

end Manifold
