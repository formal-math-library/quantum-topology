/-
The arc across an inner edge of glued triangles is vertically transverse to the edge.
-/
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Skein.TangleLift

/-!
# The crossing curve is transverse to the edge that it crosses

In a space of glued ideal triangles, the curve that crosses an inner edge from a boundary side of
one face to a boundary side of the other face (`Surface.IdealRealization.crossCurve`) meets the
edge once, at the time `1 / 2`, and crosses it transversally: in the chart around the edge the
edge is the line where the first coordinate is `1`, and the curve is a straight line with
velocity `(-1, 0)`.  So the vertical arc over the crossing curve is vertically transverse to the
edge.

## Main results

* `Surface.IdealTriangulation.faceMap_mem_edgeSet_iff`: the points of a face on an edge.
* `Surface.IdealRealization.IsCrossing.crossCurve_mem_edgeSet_iff`: the crossing curve meets
  the edge at the time `1 / 2` only.
* `Surface.IdealRealization.mem_edgeSet_iff_edgeChartMap`: an inner edge in its chart.
* `Surface.IdealRealization.IsCrossing.isTransverseAt_crossCurve`: the crossing is transversal.
* `Skein.isVerticallyTransverse_arcTangle_crossCurve`: the vertical arc over the crossing curve
  is vertically transverse to the edge.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The points of a face that lie on the edge `e` are the points of its sides labelled `e`. -/
theorem faceMap_mem_edgeSet_iff {f : F} {x : idealTriangle} {e : E} :
    T.faceMap f x ∈ T.edgeSet e ↔ ∃ j, T.side f j = e ∧ (x : Fin 3 → ℝ) (j + 2) = 0 := by
  constructor
  · rintro ⟨f', k', y, he, hy, hs⟩
    rcases T.faceMap_eq_faceMap_iff.1 hs with ⟨rfl, rfl⟩ | ⟨i, l, -, hil, hi, hl, -, -⟩
    · exact ⟨k', he, hy⟩
    · obtain rfl := side_unique y.2 hy hi
      exact ⟨l, hil.symm.trans he, hl⟩
  · rintro ⟨j, rfl, hx⟩
    exact T.faceMap_mem_edgeSet hx

end IdealTriangulation

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} {f g : F} {k l : Fin 3}

/-- **The crossing curve meets the edge once.**  The curve that crosses the inner edge carried
by the side `k` of the face `f` lies on this edge at the time `1 / 2` only. -/
theorem IsCrossing.crossCurve_mem_edgeSet_iff [Finite F] (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hs : SideLeTwo side) (h : IsCrossing side f k g l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossCurve side f k g l t ∈ (IdealTriangulation.ofSide side hsurj hs).edgeSet (side f k) ↔
      t = 1 / 2 := by
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [crossCurve_of_le ht.1 h1]
    refine ((IdealTriangulation.ofSide side hsurj hs).faceMap_mem_edgeSet_iff (f := f)).trans ?_
    constructor
    · rintro ⟨j, hj, hx⟩
      rcases eq_or_eq_of_cornerPath_eq_zero hx with ⟨-, e⟩ | ⟨rfl, -⟩
      · linarith
      · exact absurd (Prod.mk.inj (h.boundary_left (f, k) hj.symm)).2 (hne k)
    · rintro rfl
      exact ⟨k, rfl, by
        change Skein.cornerPath k (2 * (1 / 2)) (k + 2) = 0
        rw [Skein.cornerPath_add_two]
        norm_num⟩
  · rw [crossCurve_of_lt h1 ht.2]
    refine ((IdealTriangulation.ofSide side hsurj hs).faceMap_mem_edgeSet_iff (f := g)).trans ?_
    constructor
    · rintro ⟨j, hj, hx⟩
      rcases eq_or_eq_of_cornerPath_eq_zero hx with ⟨-, e⟩ | ⟨rfl, -⟩
      · linarith
      · exact absurd (Prod.mk.inj (h.boundary_right (g, l) (h.side_eq.trans hj.symm))).2 (hne l)
    · intro e
      linarith

/-- **An inner edge in its chart.**  In the chart around the side `k` of the face `f`, when this
side is glued to another side, the edge of the side is the line where the first coordinate is
`1`. -/
theorem mem_edgeSet_iff_edgeChartMap [Finite F] (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hs : SideLeTwo side) (hb : ¬ IsBoundarySide side f k) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) :
    z ∈ (IdealTriangulation.ofSide side hsurj hs).edgeSet (side f k) ↔
      edgeChartMap hs f k z 0 = 1 := by
  obtain ⟨g, x, j, rfl, hj, he⟩ := hz
  have hval : edgeChartMap hs f k (mk side g x) 0 = 1 + (x : Fin 3 → ℝ) (j + 2) ∨
      edgeChartMap hs f k (mk side g x) 0 = 1 - (x : Fin 3 → ℝ) (j + 2) := by
    rw [edgeChartMap_mk, edgeChartFun_of_nearSide hj he, edgeShift_of_not_boundary hb]
    split_ifs
    · left
      simp
      ring
    · right
      simp
      ring
  refine ((IdealTriangulation.ofSide side hsurj hs).faceMap_mem_edgeSet_iff (f := g)).trans ?_
  constructor
  · rintro ⟨j', -, hx⟩
    obtain rfl := (nearSide_of_side x.2 hx).unique hj
    rcases hval with e | e <;> rw [e, hx] <;> norm_num
  · intro h0
    refine ⟨j, he, ?_⟩
    rcases hval with e | e <;> rw [e] at h0 <;> linarith

/-- **The crossing curve is transverse to the edge.**  At the time `1 / 2` the curve that crosses
the inner edge carried by the side `k` of the face `f` crosses this edge transversally: near the
crossing point the edge is the zero set of the first coordinate of the chart around the edge
minus `1`, a smooth function whose derivative along the curve is `-1`. -/
theorem IsCrossing.isTransverseAt_crossCurve [Finite F] (hsurj : ∀ e : E, ∃ f k, side f k = e)
    [hs : Fact (SideLeTwo side)] (h : IsCrossing side f k g l) :
    Skein.IsTransverseAtB (𝓡∂ 2)
      ((IdealTriangulation.ofSide side hsurj hs.out).edgeSet (side f k))
      (crossCurve side f k g l) (1 / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  refine ⟨edgeNhd side (side f k),
    (isOpen_edgeNhd hs.out _).mem_nhds (h.crossCurve_mem_edgeNhd hhalf),
    fun z => (edgeChart hs.out f k z).1 0 - 1, ?_, ?_, -1, by norm_num, ?_⟩
  · have hc : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (edgeChart hs.out f k) (edgeChart hs.out f k).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr ⟨f, k, rfl⟩))
    have hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun y : EuclideanHalfSpace 2 => y.1 0 - 1) :=
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub
        contDiff_const).contMDiff).comp (𝓡∂ 2).contMDiff
    exact hm.comp_contMDiffOn hc
  · ext z
    constructor
    · rintro ⟨hz, hU⟩
      refine ⟨hU, ?_⟩
      change (edgeChart hs.out f k z).1 0 - 1 = 0
      rw [edgeChart_coe hs.out f k hU,
        (mem_edgeSet_iff_edgeChartMap hsurj hs.out h.not_isBoundarySide hU).1 hz, sub_self]
    · rintro ⟨hU, h0⟩
      refine ⟨(mem_edgeSet_iff_edgeChartMap hsurj hs.out h.not_isBoundarySide hU).2 ?_, hU⟩
      rw [← edgeChart_coe hs.out f k hU]
      exact sub_eq_zero.1 h0
  · have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
        ((fun z => (edgeChart hs.out f k z).1 0 - 1) ∘ crossCurve side f k g l) t =
          1 / 2 - t := by
      filter_upwards [Ioo_mem_nhds hhalf.1 hhalf.2] with t ht
      simp only [Function.comp_apply, h.edgeChart_crossCurve hs.out ht]
      simp
      ring
    exact ((hasDerivAt_id _).const_sub _).congr_of_eventuallyEq hev

end IdealRealization

end Surface

namespace Skein

open Surface Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} {f g : F} {k l : Fin 3}

/-- **The arc across an inner edge is vertically transverse to the edge.**  The vertical arc
over the curve that crosses the inner edge carried by the side `k` of the face `f`, with heights
that go from `h₀` to `h₁` at constant speed, is vertically transverse to this edge: its curve
meets the edge once and crosses it transversally, and its band is vertical. -/
theorem isVerticallyTransverse_arcTangle_crossCurve [Finite F] [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e) (h : IsCrossing side f k g l) {h₀ h₁ r : ℝ}
    (hr : 0 < r) (hh : 2 * r < |h₀ - h₁|) (ε₁ ε₂ : ℤˣ) :
    (arcTangle (h.isTangleParam hr hh) ε₁ ε₂).IsVerticallyTransverse
      ((IdealTriangulation.ofSide side hsurj hs.out).edgeSet (side f k)) := by
  refine ⟨0, 1, fun i => i.elim0,
    fun _ => verticalBand (crossCurve side f k g l) (fun t => h₀ + (h₁ - h₀) * t) r,
    fun _ b => bif b then ε₂ else ε₁, h.isTangleParam hr hh, rfl, fun i => i.elim0, ?_, ?_⟩
  · intro j p hp hc
    have hp1 : p.1 = 1 / 2 := (h.crossCurve_mem_edgeSet_iff hsurj hs.out hp.1).1 hc
    refine ⟨fun s _ => rfl, fun s _ s' _ hss' => ?_, ?_⟩
    · simp only [verticalBand_apply]
      nlinarith
    · rw [hp1]
      exact h.isTransverseAt_crossCurve hsurj
  · intro p hp q hq hpc hqc hpq
    rw [arcTangle_verticalBand_bands hr] at hp hq
    obtain ⟨t, ht, hpt, -⟩ := hp
    obtain ⟨t', ht', hqt, -⟩ := hq
    have e1 : t = 1 / 2 := (h.crossCurve_mem_edgeSet_iff hsurj hs.out ht).1 (hpt ▸ hpc)
    have e2 : t' = 1 / 2 := (h.crossCurve_mem_edgeSet_iff hsurj hs.out ht').1 (hqt ▸ hqc)
    exact Prod.ext (by rw [hpt, hqt, e1, e2]) hpq

end Skein
