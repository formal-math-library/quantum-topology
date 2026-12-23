/-
Moving the starting point of the parameter of the annuli of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponPieces

/-!
# Rotating the annuli of a diagram

An annulus of a ribbon diagram is a curve of period `1`, and the diagram records it from the
parameter `0`. The choice of that starting point is not seen by the figure of the diagram.

* `RibbonGraphB.Diagram.rotate`: the diagram whose annuli are run from other starting points.
* `RibbonGraphB.Diagram.figure_rotate`: it has the same figure.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The diagram `D` with the parameter of every annulus `r` shifted by `t r`: the annulus is
run from its point of parameter `t r`. The other ribbons are not changed. -/
def rotate (D : Diagram A B) (t : Fin D.graph.ribbons → ℝ)
    (ht : ∀ r, D.graph.annular r = false → t r = 0) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := D.strand r (s + t r)
  framing r s := D.framing r (s + t r)
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [ht b.1 hb.1, add_zero]; exact hb'⟩
  plaque_upward := D.plaque_upward
  strand_contDiff r := (D.strand_contDiff r).comp (contDiff_id.add contDiff_const)
  framing_contDiff r := (D.framing_contDiff r).comp (contDiff_id.add contDiff_const)
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    have e : deriv (fun s => D.strand r (s + t r)) s = deriv (D.strand r) (s + t r) :=
      deriv_comp_add_const _ _ _
    rw [e]
    exact D.framing_independent' fun h => by rw [ht r h, add_zero]; exact hs
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show D.strand r (s + 1 + t r) = D.strand r (s + t r)
      rw [← (D.annular_periodic r hr).1 (s + t r)]
      congr 1
      ring
    · show D.framing r (s + 1 + t r) = D.framing r (s + t r)
      rw [← (D.annular_periodic r hr).2 (s + t r)]
      congr 1
      ring
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨rfl, h2, h3⟩ := D.eq_of_strand_eq_strand (r := r) (r' := r') (s := s + t r)
      (s' := s' + t r') (fun hr => by rw [ht r hr, add_zero]; exact hs)
      (fun hr => by rw [ht r' hr, add_zero]; exact hs') h
    refine ⟨rfl, ?_⟩
    cases hr : D.graph.annular r
    · left
      have := h2 hr
      linarith
    · obtain ⟨n, hn⟩ := h3 hr
      have hss : s' = s + n := by linarith
      have hn1 : n ≤ 1 := by
        have : (n : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
        exact_mod_cast this
      have hn2 : -1 ≤ n := by
        have : (-1 : ℝ) ≤ n := by linarith [hs.2, hs'.1]
        exact_mod_cast this
      have hn3 : n = 0 ∨ n = 1 ∨ n = -1 := by omega
      rcases hn3 with rfl | rfl | rfl
      · left
        simpa using hss.symm
      · right
        exact ⟨rfl, by rw [hss]; simp⟩
      · right
        exact ⟨rfl, by rw [hss]; simp⟩
  plaque_injective := D.plaque_injective
  strand_plaque r c s q hs hq h := by
    cases hr : D.graph.annular r
    · rw [ht r hr, add_zero] at h
      exact D.strand_plaque r c s q hs hq h
    · exact absurd h (D.strand_ne_plaque_of_annular hr _ c hq)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hb : D.graph.annular b.1 = false := by
      by_contra hann
      exact D.graph.annular_not_leg b.1 b.2 c top (by simpa using hann) (List.of_mem_zip hbx).1
    have e : t b.1 = 0 := ht b.1 hb
    simp only [e, add_zero]
    exact h3.2 hbx
  strand_mem_openCube r s hs h := by
    cases hr : D.graph.annular r
    · rw [ht r hr, add_zero]
      exact D.strand_mem_openCube r s hs h
    · exact D.strand_mem_openCube_of_annular hr _
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    refine ⟨top, a, ha, h1, h2, ?_⟩
    have e : t b.1 = 0 := ht b.1 hb.1
    simp only [e, add_zero]
    exact h3

/-- The points of the ribbons of a diagram with shifted annuli, with their tangent and framing
vectors, in terms of the diagram. -/
theorem mem_strandFigure_rotate (D : Diagram A B) (t : Fin D.graph.ribbons → ℝ)
    (ht : ∀ r, D.graph.annular r = false → t r = 0)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (D.rotate t ht).strandFigure ↔ ∃ r : Fin D.graph.ribbons, ∃ s ∈ Icc (0 : ℝ) 1,
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (D.strand r (s + t r),
        (a * outward (D.graph.dir r)) • deriv (D.strand r) (s + t r),
        b • D.framing r (s + t r) + c • deriv (D.strand r) (s + t r), D.colouring.ribbon r) := by
  have hd : ∀ (r : Fin D.graph.ribbons) (s : ℝ),
      deriv (fun s => D.strand r (s + t r)) s = deriv (D.strand r) (s + t r) :=
    fun r s => deriv_comp_add_const _ _ _
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, by rw [← hd r s]; rfl⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, by rw [← hd r s]; rfl⟩

/-- Shifting the parameters of the annuli does not change the figure of a diagram. -/
theorem figure_rotate (D : Diagram A B) (t : Fin D.graph.ribbons → ℝ)
    (ht : ∀ r, D.graph.annular r = false → t r = 0) : (D.rotate t ht).figure = D.figure := by
  refine Prod.ext ?_ rfl
  ext z
  show z ∈ (D.rotate t ht).strandFigure ↔ z ∈ D.strandFigure
  rw [mem_strandFigure_rotate]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    cases hr : D.graph.annular r
    · rw [ht r hr, add_zero]
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    · obtain ⟨n, hn⟩ := exists_fract_eq (s + t r)
      refine ⟨r, s + t r + n, ⟨hn.1, hn.2.le⟩, a, ha, b, hb, c, ?_⟩
      rw [D.strand_add_intCast hr, D.deriv_strand_add_intCast hr, D.framing_add_intCast hr]
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    cases hr : D.graph.annular r
    · refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      rw [ht r hr, add_zero]
    · obtain ⟨n, hn⟩ := exists_fract_eq (s - t r)
      refine ⟨r, s - t r + n, ⟨hn.1, hn.2.le⟩, a, ha, b, hb, c, ?_⟩
      have e : s - t r + n + t r = s + n := by ring
      rw [e, D.strand_add_intCast hr, D.deriv_strand_add_intCast hr, D.framing_add_intCast hr]

end Diagram

end RibbonGraphB

end
