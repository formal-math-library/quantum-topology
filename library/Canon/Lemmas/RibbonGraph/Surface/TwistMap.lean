/-
A map of the plane times the line that gives a vertical ribbon one full turn.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.TwistMap

/-!
# A full turn by one map of the plane times the line

One smooth map, fixed except inside a ball over the open square, carries the vertical ribbon over
the centre of the square onto the ribbon with a full turn.  So a deformation of the plane times the
line has to begin with the identity if it is to keep the framing.

## Main results

* `RibbonGraphB.exists_spaceMap_fullTwist`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A full turn at one stroke.** A smooth map of the plane times the line, fixed outside an open
set of heights between `0` and `1` that lies in a ball over the square, is injective on the vertical
ribbon over the centre and carries it onto the ribbon with a full turn. -/
theorem exists_spaceMap_fullTwist (X : C) (ε : Bool) :
    ∃ F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × (ℝ × ℝ) × ℝ => F z.2) ∧
      (∃ B W : Set ((ℝ × ℝ) × ℝ),
        Nonempty (B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        B ⊆ closure (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ∧ IsOpen W ∧
        W ⊆ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (0 : ℝ) 1 ∧ W ⊆ B ∧ ∀ q ∉ W, F q = q) ∧
      InjOn F (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp)
        X ε).toSurface.support ∧
      (Diagram.fullTwist X ε).toSurface.figure =
        (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp)
          X ε).toSurface.figure.mapSpace F := by
  have hT := contDiff_twistMap 1
  refine ⟨fun q => surfacePt (twistMap 1 (spacePt q)), ?_, ?_, ?_, ?_⟩
  · exact (contMDiff_plane_deformation_iff (H := fun _ q => surfacePt (twistMap 1 (spacePt q)))).2
      (contDiff_surfacePt.comp (hT.comp (contDiff_spacePt.comp contDiff_snd)))
  · obtain ⟨e⟩ := nonempty_homeomorph_cube_closedBall
    have hsub : surfacePt '' Icc 0 1 ⊆
        closure (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact (surfacePt_mem_closure_prod_iff p).2 hp
    refine ⟨surfacePt '' Icc 0 1, interior (surfacePt '' Icc 0 1),
      ⟨(surfacePtHomeomorph.image _).symm.trans e⟩, hsub, isOpen_interior, fun q hq => ?_,
      interior_subset, fun q hq => ?_⟩
    · have h := interior_mono (hsub.trans (prod_mono (subset_univ _) Subset.rfl)) hq
      rwa [interior_prod_eq, interior_univ, interior_Icc] at h
    · refine congrArg surfacePt (twistMap_eq_self 1 fun h => hq ?_)
      rw [← coe_surfacePtHomeomorph, ← surfacePtHomeomorph.image_interior]
      exact ⟨spacePt q, h, rfl⟩
  · rw [Diagram.support_toSurface]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
    rw [Diagram.injOn_twistMap_support_vertical X ε 1 hp hp' (surfacePtHomeomorph.injective e)]
  · rw [Diagram.figure_toSurface, Diagram.figure_toSurface,
      Diagram.fullTwist_figure_eq_map_twistMap X ε one_ne_zero,
      Figure.toSurface_map fun z _ => hT.differentiable (by simp) z.1]

end RibbonGraphB
