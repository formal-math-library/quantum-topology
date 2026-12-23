/-
Holomorphic rectangles that are sectors with a slit.
-/
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.Published5.SectorPolygons

/-!
# Sectors with a slit

The rectangle of height `h` is the product of the map of the disk onto a sector and of its translate
by `h`.  Its edges are an arc of the unit circle, a ray, another ray run through forth and back, and
a third ray.

## Main results

* `Published5.SlitSector.slit_ne_const`: the rectangles are not constant.
* `Published5.SlitSector.rectangleModuli_slitClass`: there is one rectangle of each height.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitSector

/-- The left edge of the strip and the ends are sent to two rays by the map onto a sector. -/
theorem corner_left :
    ((corner bottomPoint ∈ ray (-(Real.pi / 6)) ∧ corner topPoint ∈ ray (Real.pi / 6)) ∧
      stripArc corner 0 0 = 0) ∧ (∀ t ≤ 0, stripArc corner t 0 ∈ ray (-(Real.pi / 6))) ∧
        ∀ t ≥ 0, stripArc corner t 0 ∈ ray (Real.pi / 6) := by
  have him : ∀ s t : ℝ, s ≤ t → (stripPoint (s, 0) : ℂ).im ≤ (stripPoint (t, 0) : ℂ).im :=
    fun s t h => by
      rw [coe_stripPoint_zero, coe_stripPoint_zero]
      exact im_fourthVertex_le_iff.2 h
  have h0 : (stripPoint (0, 0) : ℂ).im = 0 := by simp [coe_stripPoint_zero_zero]
  have hc := fun t => (cornerFun_of_norm_eq_one (norm_stripPoint_edge t).1.1).2
    (norm_stripPoint_edge t).1.2.le
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun t ht => (hc t).1 (h0 ▸ him t 0 ht), fun t ht =>
    (hc t).2 (h0 ▸ him 0 t ht)⟩
  · exact ((cornerFun_of_norm_eq_one (by simp [bottomPoint])).2 (by simp [bottomPoint])).1
      (by simp [bottomPoint])
  · exact ((cornerFun_of_norm_eq_one (by simp [topPoint])).2 (by simp [topPoint])).2
      (by simp [topPoint])
  · change cornerFun (stripPoint (0, 0)) = 0
    rw [coe_stripPoint_zero_zero, cornerFun, halfFun_eq_zero_iff.2 rfl, zero_cpow (by norm_num)]

/-- The point of a ray on the unit circle. -/
theorem eq_exp_of_mem_ray {θ : ℝ} {z : ℂ} (hz : z ∈ ray θ) (h : ‖z‖ = 1) :
    z = Complex.exp (θ * I) := by
  rw [hz, h, ofReal_one, one_mul]

/-- The rectangle of height `h`: a sector with a slit. -/
def slit (h : ℝ) : C(closedBall (0 : ℂ) 1, ℂ) :=
  corner * translate (-h) corner

/-- It depends continuously on the height. -/
theorem continuous_slit : Continuous slit := by
  refine continuous_const.mul ?_
  simp only [translate_eq_comp_diskShift]
  exact continuous_comp_diskShift.comp (continuous_neg.prodMk continuous_const)

/-- It is a Whitney rectangle. -/
theorem isWhitneyRectangle_slit {h : ℝ} (hh : 0 < h) : IsWhitneyRectangle h (edges 0) (edges 1)
    (edges 2) (edges 3) (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 0
      (Complex.exp ((Real.pi / 3 : ℝ) * I)) (slit h) := by
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩ := corner_left
  obtain ⟨-, -, ⟨f1, f2⟩, f3⟩ := isFactor_corner.mul (isFactor_corner.translate (-h))
  have hs : ∀ t s, stripArc (slit h) t s = stripArc corner t s * stripArc corner (t + -h) s :=
    fun t s => congrArg (stripArc corner t s * ·)
      (DFunLike.congr_fun (stripArc_translate (-h) t corner) s)
  have e1 : -(Real.pi / 6) + -(Real.pi / 6) = -(Real.pi / 3) := by ring
  have e2 : Real.pi / 6 + Real.pi / 6 = Real.pi / 3 := by ring
  have hb : slit h bottomPoint ∈ ray (-(Real.pi / 3)) := by
    have := mul_mem_ray c1 c1
    rw [e1] at this
    change corner bottomPoint * translate (-h) corner bottomPoint ∈ _
    rwa [(translate_bottom_top (-h) corner).1]
  have ht : slit h topPoint ∈ ray (Real.pi / 3) := by
    have := mul_mem_ray c2 c2
    rw [e2] at this
    change corner topPoint * translate (-h) corner topPoint ∈ _
    rwa [(translate_bottom_top (-h) corner).2]
  have hb' := eq_exp_of_mem_ray hb f1.1
  have ht' := eq_exp_of_mem_ray ht f2.1
  refine isWhitneyRectangle_iff_stripArc.2 ⟨hh, ⟨hb', ?_, ?_, ht'⟩, ⟨hb' ▸ ⟨f1, hb⟩,
    ht' ▸ ⟨f2, ht⟩⟩, f3, fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [hs, c3, zero_mul]
  · rw [hs, add_neg_cancel, c3, mul_zero]
  · rw [hs]
    have := mul_mem_ray (c4 t ht) (c4 (t + -h) (by linarith))
    rwa [e1] at this
  · rw [hs]
    have := mul_mem_ray (c5 t ht) (c4 (t + -h) (by linarith))
    rwa [add_neg_cancel] at this
  · rw [hs]
    have := mul_mem_ray (c5 t (hh.le.trans ht)) (c5 (t + -h) (by linarith [show h ≤ t from ht]))
    rwa [e2] at this

/-- It is not constant. -/
theorem slit_ne_const {h : ℝ} (hh : 0 < h) (c : ℂ) : slit h ≠ ContinuousMap.const _ c :=
    fun hc => by
  obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := isWhitneyRectangle_iff_stripArc.1 (isWhitneyRectangle_slit hh)
  rw [hc] at h1 h2
  exact exp_ne_zero _ (h1.symm.trans h2)

/-- The class of these rectangles. -/
def slitClass : RectangleClass (edges 0) (edges 1) (edges 2) (edges 3)
    (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 0 (Complex.exp ((Real.pi / 3 : ℝ) * I)) :=
  Quotient.mk _ ⟨(1, slit 1), isWhitneyRectangle_slit one_pos⟩

/-- All of them are in this class. -/
theorem mk_slit {h : ℝ} (hh : 0 < h) :
    Quotient.mk _ ⟨(h, slit h), isWhitneyRectangle_slit hh⟩ = slitClass := by
  have : PathConnectedSpace (Ioi (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi 0).isPathConnected ⟨1, mem_Ioi.2 one_pos⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨h, hh⟩ : Ioi (0 : ℝ)) ⟨1, mem_Ioi.2 one_pos⟩
  let F : Ioi (0 : ℝ) → WhitneyRectangle (edges 0) (edges 1) (edges 2) (edges 3)
      (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 0 (Complex.exp ((Real.pi / 3 : ℝ) * I)) :=
    fun k => ⟨(k, slit k), isWhitneyRectangle_slit k.2⟩
  have hF : Continuous F :=
    (continuous_subtype_val.prodMk (continuous_slit.comp continuous_subtype_val)).subtype_mk _
  exact Quotient.sound ⟨γ.map hF⟩

/-- Each point of the circle is on one edge of the rectangles. -/
theorem exists_edge {h : ℝ} {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ i : Fin 4, ∀ {T : Fin 4 → Set ℂ} {x y v w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)},
      IsWhitneyRectangle h (T 0) (T 1) (T 2) (T 3) x y v w u → u z ∈ T i := by
  rcases le_total 0 (z : ℂ).re with hr | hr
  · exact ⟨0, fun hu => hu.2.2.1 z hz hr⟩
  rcases le_total (z : ℂ).im 0 with hi | hi
  · exact ⟨1, fun hu => (hu.2.2.2 z hz hr).1 hi⟩
  rcases le_total (z : ℂ).im (fourthVertex h).im with hi' | hi'
  · exact ⟨2, fun hu => (hu.2.2.2 z hz hr).2.1 hi hi'⟩
  · exact ⟨3, fun hu => (hu.2.2.2 z hz hr).2.2 hi'⟩

/-- A holomorphic rectangle with these edges and vertices is a sector with a slit. -/
theorem eq_slit {h : ℝ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyRectangle h (edges 0) (edges 1) (edges 2) (edges 3)
      (Complex.exp ((-(Real.pi / 3) : ℝ) * I)) 0 0 (Complex.exp ((Real.pi / 3 : ℝ) * I)) u)
    (hd : DiffContOnCl ℂ (diskExtension u) (ball 0 1)) : u = slit h := by
  have hv := isWhitneyRectangle_slit hu.1
  obtain ⟨f1, f2, -⟩ := isFactor_corner.mul (isFactor_corner.translate (-h))
  refine eq_of_edges hd f1 f2 (fun z hz => ?_) ?_ ?_
  · obtain ⟨i, hi⟩ := exists_edge (h := h) hz
    exact ⟨i, hi (T := edges) hu, hi (T := edges) hv⟩
  · rw [hv.2.1.1 bottomPoint rfl]
    exact exp_ne_zero _
  · exact (hu.2.1.1 bottomPoint rfl).trans (hv.2.1.1 bottomPoint rfl).symm

/-- **The holomorphic rectangles**: one of each height. -/
theorem rectangleModuli_slitClass : rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) slitClass =
    {p | 0 < p.1 ∧ p.2 = slit p.1} := by
  ext ⟨h, u⟩
  constructor
  · rintro ⟨hu, -, hs⟩
    exact ⟨hu.1, eq_slit hu (isHolomorphic_rotation_iff.1 hs)⟩
  · rintro ⟨hh, rfl : u = slit h⟩
    exact ⟨isWhitneyRectangle_slit hh, mk_slit hh, isHolomorphic_rotation_iff.2
      (isFactor_corner.mul (isFactor_corner.translate (-h))).1⟩

end SlitSector

end Published5

end
