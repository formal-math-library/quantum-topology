import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeModel
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Shell
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# The wall of a cell, read in space

Let `e` map space to a smooth three-manifold, an embedding of the shell cylinder that is regular at
its ends. A cell wall is a smooth wall of the image read in the source: a chart of a band about
the round cylinder of radius `3/2` that is the identity at the ends and regular for `e`, the term
of the wall, which is one on the wall, two inside and zero outside, a retraction of the shell onto
the wall, and the fact that the chart does not wind round the axis.

## Main definitions

* `Canon.Smoothing.wallBand`, `Canon.Smoothing.CellWall`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The band of given half width about the round cylinder of radius `3/2`. -/
def wallBand (η : ℝ) : Set E3 :=
  {x | |cylinderRadius x - 3 / 2| < η}

theorem isOpen_wallBand (η : ℝ) : IsOpen (wallBand η) :=
  isOpen_lt (continuous_cylinderRadius.sub continuous_const).abs continuous_const

theorem roundWall_subset_wallBand {η : ℝ} (hη : 0 < η) :
    {x | cylinderRadius x = 3 / 2} ⊆ wallBand η := fun x (hx : cylinderRadius x = 3 / 2) => by
  show |cylinderRadius x - 3 / 2| < η
  rwa [hx, sub_self, abs_zero]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- The wall of a cell for a map of space into a three-manifold. -/
structure CellWall (e : E3 → N) where
  /-- The half width of the band. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 4
  /-- The width of the margins at the rims of the shell in which the term is constant. -/
  margin : ℝ
  margin_pos : 0 < margin
  /-- The chart of the band in the source. -/
  chart : E3 → E3
  /-- The term of the wall. -/
  term : E3 → ℝ
  /-- The retraction of the shell onto the wall. -/
  ret : E3 → E3
  isOpenEmbedding_chart : IsOpenEmbedding ((wallBand width).domRestrict chart)
  mapsTo_chart : MapsTo chart (wallBand width) shellCylinder
  chart_end : ∀ x ∈ wallBand width, 11 / 5 ≤ |x 0| → chart x = x
  regular_chart : wallBand width ⊆ regularSet (e ∘ chart)
  term_chart : ∀ x ∈ wallBand width, term (chart x) = wallTerm width (cylinderRadius x)
  term_end : ∀ x, 2 ≤ |x 0| → term x = wallTerm width (cylinderRadius x)
  term_outer : ∀ x, 2 - margin ≤ cylinderRadius x → term x = 0
  term_inner : ∀ x, cylinderRadius x ≤ 1 + margin → term x = 2
  term_mem_image : ∀ x, term x ∈ Ioo (0 : ℝ) 2 → x ∈ chart '' wallBand width
  continuous_term : Continuous term
  smooth_term : ∀ x ∈ shellCylinder,
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (term ∘ invFunOn e shellCylinder) (e x)
  continuousOn_ret : ContinuousOn ret shellCylinder
  mapsTo_ret : MapsTo ret shellCylinder (chart '' {x | cylinderRadius x = 3 / 2})
  ret_wall : ∀ x, cylinderRadius x = 3 / 2 → ret (chart x) = chart x
  winding : ∀ z : Circle, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 11 / 5 ≤ |t| → ψ t = 0) ∧
    ∀ t, shellAngle (chart (shellPoint t (3 / 2) z)) = z * Circle.exp (ψ t)

namespace CellWall

variable {e : E3 → N} (W : CellWall e)

/-- Where the term is one, the point is on the wall. -/
theorem term_eq_one (x : E3) (h : W.term x = 1) :
    x ∈ W.chart '' {x | cylinderRadius x = 3 / 2} := by
  obtain ⟨y, hy, rfl⟩ := W.term_mem_image x (by rw [h]; norm_num)
  refine ⟨y, ?_, rfl⟩
  rw [W.term_chart y hy, wallTerm, ramp_eq_one_iff, sub_eq_self, div_eq_zero_iff,
    or_iff_left W.width_pos.ne', sub_eq_zero] at h
  exact h

/-- A band point whose image lies at the ends is fixed by the chart. -/
theorem chart_eq_self_of_image_end {x : E3} (hx : x ∈ wallBand W.width)
    (h : 11 / 5 ≤ |W.chart x 0|) : W.chart x = x := by
  have hη := W.width_pos
  set y := W.chart x with hy
  have hterm : wallTerm W.width (cylinderRadius y) = wallTerm W.width (cylinderRadius x) := by
    rw [← W.term_end y (by linarith), hy, W.term_chart x hx]
  obtain ⟨hx1, hx2⟩ := abs_lt.1 (show |cylinderRadius x - 3 / 2| < W.width from hx)
  have hsx : |(cylinderRadius x - 3 / 2) / W.width| < 1 := by
    rw [abs_div, abs_of_pos hη, div_lt_one hη]
    exact hx
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hsx
  set s := 1 - (cylinderRadius x - 3 / 2) / W.width
  set u := 1 - (cylinderRadius y - 3 / 2) / W.width
  have hsu : ramp u = ramp s := hterm
  have hu : u = s := by
    have hmono : StrictMonoOn ramp (Icc 0 2) := fun a ha b hb hab =>
      mul_lt_mul_of_pos_left (smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)) two_pos
    have hs : s ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    refine hmono.injOn ⟨?_, ?_⟩ hs hsu
    · by_contra hneg
      have h0 : ramp u = ramp 0 := by
        rw [ramp_of_nonpos (not_le.1 hneg).le, ramp_of_nonpos le_rfl]
      linarith [hmono.injOn (left_mem_Icc.2 zero_le_two) hs (h0.symm.trans hsu)]
    · by_contra hbig
      have h2 : ramp u = ramp 2 := by
        rw [ramp_of_two_le (not_le.1 hbig).le, ramp_of_two_le le_rfl]
      linarith [hmono.injOn (right_mem_Icc.2 zero_le_two) hs (h2.symm.trans hsu)]
  have hr : cylinderRadius y = cylinderRadius x := by
    have := sub_right_injective hu
    rwa [div_left_inj' hη.ne', sub_left_inj] at this
  have hyb : y ∈ wallBand W.width := by
    show |cylinderRadius y - 3 / 2| < W.width
    rw [hr]; exact hx
  exact congrArg Subtype.val
    (W.isOpenEmbedding_chart.injective (a₁ := ⟨y, hyb⟩) (a₂ := ⟨x, hx⟩) (W.chart_end y hyb h))

end CellWall

end Canon.Smoothing

end
