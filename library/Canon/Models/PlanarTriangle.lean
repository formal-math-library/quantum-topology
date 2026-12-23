import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PlanarTriangle

open Metric

/-- The closed planar triangle with corners `(0, 0)`, `(1/2, 0)`, `(0, 1/2)`.
See more: none quoted; support definition.
Catalogue: no entry cited; a support file.
-/
def tri2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 / 2}

/-- The coordinate functions of the plane are continuous.
See more: none quoted.
-/
theorem continuous_coord (l : Fin 2) : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p l :=
  (EuclideanSpace.proj l).continuous

/-- The open triangle: all three inequalities strict.
See more: none quoted; support definition.
Catalogue: no entry cited; a support file.
-/
def openTri2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 / 2}

/-- The open triangle is open.
See more: none quoted; support lemma.
-/
theorem isOpen_openTri2 : IsOpen openTri2 :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    ((isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt ((continuous_coord 0).add (continuous_coord 1)) continuous_const))

/-- The open triangle lies in the interior of the closed one.
See more: none quoted; support lemma.
-/
theorem openTri2_subset_interior : openTri2 ⊆ interior tri2 :=
  interior_maximal (fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩) isOpen_openTri2

/-- The closed triangle is closed.
See more: none quoted; support lemma.
-/
theorem isClosed_tri2 : IsClosed tri2 :=
  (isClosed_le continuous_const (continuous_coord 0)).inter
    ((isClosed_le continuous_const (continuous_coord 1)).inter
      (isClosed_le ((continuous_coord 0).add (continuous_coord 1)) continuous_const))

/-- The closed triangle is convex.
See more: none quoted; support lemma.
-/
theorem convex_tri2 : Convex ℝ tri2 := by
  intro x hx y hy a c ha hc hac
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith

/-- The closed triangle has a nonempty interior.
See more: none quoted; support lemma.
-/
theorem interior_tri2_nonempty : (interior tri2).Nonempty :=
  ⟨!₂[1 / 8, 1 / 8], openTri2_subset_interior (by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num)⟩

/-- The closed triangle is bounded: it lies in the closed unit disk.
See more: none quoted; support lemma.
-/
theorem isBounded_tri2 : Bornology.IsBounded tri2 := by
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset ?_
  rintro p ⟨h0, h1, h2⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- A point of the closed triangle lies on its frontier if and only if one of the three
inequalities is an equality.
See more: none quoted; support lemma.
-/
theorem mem_frontier_tri2_iff {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ tri2) :
    p ∈ frontier tri2 ↔ p 0 = 0 ∨ p 1 = 0 ∨ p 0 + p 1 = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := hp
  rw [frontier, isClosed_tri2.closure_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨-, hint⟩
    by_contra hc
    simp only [not_or] at hc
    exact hint (openTri2_subset_interior
      ⟨lt_of_le_of_ne h0 (Ne.symm hc.1), lt_of_le_of_ne h1 (Ne.symm hc.2.1),
        lt_of_le_of_ne h2 hc.2.2⟩)
  · intro h
    refine ⟨⟨h0, h1, h2⟩, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hn : ∀ l : Fin 2, ‖(ε / 2) • EuclideanSpace.single l (1 : ℝ)‖ = ε / 2 := by
      intro l
      rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rcases h with h | h | h
    · have hq : p - (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) ∈ ball p ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
        linarith
      have := (hball hq).1
      simp at this
      linarith
    · have hq : p - (ε / 2) • EuclideanSpace.single 1 (1 : ℝ) ∈ ball p ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
        linarith
      have := (hball hq).2.1
      simp at this
      linarith
    · have hq : p + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) ∈ ball p ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        linarith
      have := (hball hq).2.2
      simp at this
      linarith

/-- The closed unit disk is homeomorphic to the closed triangle, by a homeomorphism that carries
the unit circle exactly onto the frontier of the triangle.
See more: none quoted; support lemma.
-/
theorem exists_homeomorph_closedBall :
    ∃ h : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ ↥tri2,
      ∀ x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
        (h x : EuclideanSpace ℝ (Fin 2)) ∈ frontier tri2 := by
  obtain ⟨g, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_tri2 interior_tri2_nonempty isBounded_tri2
  rw [isClosed_tri2.closure_eq] at hcl
  let Ψ : ↥tri2 ≃ₜ ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (g.image tri2).trans (Homeomorph.setCongr hcl)
  refine ⟨Ψ.symm, fun x => ?_⟩
  have hx : (x : EuclideanSpace ℝ (Fin 2)) = g (Ψ.symm x) := by
    conv_lhs => rw [← Ψ.apply_symm_apply x]
    rfl
  rw [hx, ← mem_sphere_zero_iff_norm, ← hfr]
  exact g.injective.mem_set_image

end PlanarTriangle
