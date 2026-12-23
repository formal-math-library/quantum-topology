/-
The vectors of the figure of a diagram over a surface, and of its images.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Lemmas.RibbonGraph.Det3

/-!
# Frames in the figure of a diagram

The tangent and the framing vector at a point of the figure of a diagram are independent, and at
a point on a coupon the first lies in the plane of the coupon and the second on its front side.
So a map of `M × ℝ` that carries a diagram onto a diagram is of rank at least two along the
ribbons and on the coupons, and keeps the orientation of space where ribbons meet coupons.

## Main statements

* `RibbonGraphB.SurfaceDiagram.linearIndependent_of_mem_figure`
* `RibbonGraphB.SurfaceDiagram.exists_combination_and_det3_pos`
* `RibbonGraphB.SurfaceDiagram.det3_spaceMapCLM_pos_of_meet`
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

namespace SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The tangent vector and the framing vector at a point of the figure are independent. -/
theorem linearIndependent_of_mem_figure (D : SurfaceDiagram U A B)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    LinearIndependent ℝ ![z.2.1, z.2.2.1] := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  have ho : a * outward (D.graph.dir r) ≠ 0 :=
    mul_ne_zero ha.ne' (by cases D.graph.dir r <;> norm_num [outward])
  have h := D.framing_independent r s hs
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  obtain ⟨h1, h2⟩ := h (x * (a * outward (D.graph.dir r)) + y * c) (y * b) (by
    rw [← hxy]
    simp only [smul_add, smul_smul, add_smul]
    abel)
  have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
  subst hy
  refine ⟨(mul_eq_zero.1 ?_).resolve_right ho, rfl⟩
  simpa using h1

/-- At a point of the figure on a coupon the tangent vector lies in the plane of the coupon, and
the framing vector is on its front side. -/
theorem exists_combination_and_det3_pos (D : SurfaceDiagram U A B)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : D.plaque c q = z.1) :
    (∃ x y : ℝ, z.2.1 = x • spaceDeriv (D.plaque c) q (1, 0) +
        y • spaceDeriv (D.plaque c) q (0, 1)) ∧
      0 < det3 (spaceDeriv (D.plaque c) q (1, 0)) (spaceDeriv (D.plaque c) q (0, 1)) z.2.2.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, w, rfl⟩ := hz
  obtain ⟨e, top, hleg, rfl, hq2⟩ := D.strand_plaque r c s q hs hq h.symm
  obtain ⟨x, hx, h1, ⟨u, v, -, h2⟩, h3⟩ := D.exists_isSurfaceLegAt hleg
  obtain rfl : q = (x, level top) :=
    (D.plaque_injective c c q (x, level top) hq (Diagram.mem_unitSquare_level hx top)
      (h.trans h1)).2
  have ho : -outward e * -outward e = 1 := by cases e <;> norm_num [outward]
  have hvel : spaceDeriv (D.strand r) (level e) 1 =
      (-outward e * u) • spaceDeriv (D.plaque c) (x, level top) (1, 0) +
        (-outward e * (v * outward top)) • spaceDeriv (D.plaque c) (x, level top) (0, 1) := by
    rw [← smul_smul, ← smul_smul, ← smul_add, ← h2, smul_smul, ho, one_smul]
  refine ⟨⟨a * outward (D.graph.dir r) * (-outward e * u),
    a * outward (D.graph.dir r) * (-outward e * (v * outward top)), ?_⟩, ?_⟩
  · show (a * outward (D.graph.dir r)) • spaceDeriv (D.strand r) (level e) 1 = _
    rw [hvel, smul_add, smul_smul, smul_smul]
  · show 0 < det3 _ _ (b • D.framing r (level e) + w • spaceDeriv (D.strand r) (level e) 1)
    rw [det3_add_right, det3_smul_right, det3_smul_right, hvel, det3_combination, mul_zero,
      add_zero]
    exact mul_pos hb h3

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- A square of the figure is a coupon, as a parametrised square. -/
theorem exists_plaque_eq_of_mem_figure (D : SurfaceDiagram U A B)
    {w : (unitSquare → M × ℝ) × Arrow C} (hw : w ∈ D.figure.2) :
    ∃ c, ∀ q (hq : q ∈ unitSquare), D.plaque c q = w.1 ⟨q, hq⟩ := by
  obtain ⟨c, rfl⟩ := hw
  exact ⟨c, fun q hq => rfl⟩

variable {S E : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}

/-- A map that carries one diagram onto another carries the vectors of the figure to independent
vectors. -/
theorem linearIndependent_map_of_figure_eq (hE : E.figure = S.figure.mapSpace G)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ S.figure.1) :
    LinearIndependent ℝ ![spaceMapDeriv G z.1 z.2.1, spaceMapDeriv G z.1 z.2.2.1] := by
  have h : (G z.1, spaceMapDeriv G z.1 z.2.1, spaceMapDeriv G z.1 z.2.2.1, z.2.2.2) ∈
      E.figure.1 := by
    rw [hE]
    exact ⟨z, hz, rfl⟩
  simpa only using E.linearIndependent_of_mem_figure h

/-- A map that carries one diagram onto another carries the coupons onto coupons, with their
partial derivatives. -/
theorem exists_plaque_map_of_figure_eq (hE : E.figure = S.figure.mapSpace G)
    (c : Fin S.graph.coupons)
    (hG : ∀ q ∈ unitSquare, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G (S.plaque c q)) :
    ∃ c' : Fin E.graph.coupons, ∀ q ∈ unitSquare, E.plaque c' q = G (S.plaque c q) ∧
      ∀ v, spaceDeriv (E.plaque c') q v =
        spaceMapDeriv G (S.plaque c q) (spaceDeriv (S.plaque c) q v) := by
  have h : (G ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) ∈
      E.figure.2 := by
    rw [hE]
    exact mem_image_of_mem (fun w : (unitSquare → M × ℝ) × Arrow C => (G ∘ w.1, w.2))
      (mem_range_self c)
  obtain ⟨c', hc'⟩ := E.exists_plaque_eq_of_mem_figure h
  exact ⟨c', fun q hq => ⟨hc' q hq, spaceDeriv_eq_spaceMapDeriv_of_eqOn hq hc'
    ((S.plaque_contMDiff c).1.mdifferentiableAt (by simp))
    ((S.plaque_contMDiff c).2.differentiable (by simp) q)
    ((E.plaque_contMDiff c').1.mdifferentiableAt (by simp))
    ((E.plaque_contMDiff c').2.differentiable (by simp) q) (hG q hq).fst (hG q hq).snd⟩⟩

/-- A map that carries one diagram onto another keeps the orientation of space where the ribbons
meet the coupons. -/
theorem det3_spaceMapCLM_pos_of_meet (hE : E.figure = S.figure.mapSpace G)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ S.figure.1)
    {c : Fin S.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : S.plaque c q = z.1)
    (hG : ∀ q ∈ unitSquare, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G (S.plaque c q)) :
    0 < det3 (spaceMapCLM G z.1 (1, 0, 0)) (spaceMapCLM G z.1 (0, 1, 0))
      (spaceMapCLM G z.1 (0, 0, 1)) := by
  obtain ⟨c', hc'⟩ := exists_plaque_map_of_figure_eq hE c hG
  obtain ⟨-, h1⟩ := S.exists_combination_and_det3_pos hz hq h
  have hz' : (G z.1, spaceMapDeriv G z.1 z.2.1, spaceMapDeriv G z.1 z.2.2.1, z.2.2.2) ∈
      E.figure.1 := by
    rw [hE]
    exact ⟨z, hz, rfl⟩
  obtain ⟨-, h2⟩ := E.exists_combination_and_det3_pos hz' hq ((hc' q hq).1.trans (congrArg G h))
  simp only [(hc' q hq).2, h, ← spaceMapCLM_apply] at h2
  rw [det3_map] at h2
  exact pos_of_mul_pos_left h2 h1.le

end SurfaceDiagram

end RibbonGraphB

end
