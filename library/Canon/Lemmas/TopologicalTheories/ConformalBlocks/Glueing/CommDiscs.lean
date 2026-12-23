/-
The discs of a lifted curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# Discs of lifted curves

A curve whose coordinates are lifted with their whole domains has the disc radii of the curve
below: the radius does not depend on the parameter of the plumbing.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.isDiscRadius_lift`: the radius.
-/

noncomputable section

open BordismB CFT CFT.Propagation Set Metric
open scoped Manifold

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S₁ : MarkedSurface} {m : ℕ} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Different points lie over different points. -/
theorem injective_glueingPointIndex (G : S.Glueing p q c S₁) :
    Function.Injective (glueingPointIndex (m := m) G) := by
  rintro (y | j) (y' | j') h
  · exact congrArg Sum.inl (Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 y.2).1
      ((G.mem_points_iff _).1 y'.2).1 (congrArg Subtype.val (Sum.inl_injective h))))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- **The disc radii of the curve below** are disc radii of a lifted curve. -/
theorem isDiscRadius_lift {G : S.Glueing p q c S₁} {k : PointedCurve S m}
    {k₁ : PointedCurve S₁ m}
    (hl : ∀ i, k₁.coordDomain i =
        (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (glueingPointIndex G i) ∧
      EqOn (k₁.coord i) (k.coord (glueingPointIndex G i) ∘ G.collapse) (k₁.coordDomain i) ∧
      (k₁.insertion.coord i).target = (k.insertion.coord (glueingPointIndex G i)).target)
    {r : ℝ} (hr : IsDiscRadius k.insertion r) : IsDiscRadius k₁.insertion r where
  pos := hr.pos
  subset_target j := (hr.subset_target _).trans (hl j).2.2.ge
  disjoint i j hij := by
    have hsub : ∀ i w, w ∈ closedBall (0 : ℂ) (2 * r) →
        G.collapse ((k₁.insertion.coord i).symm w) =
          (k.insertion.coord (glueingPointIndex G i)).symm w := fun i w hw => by
      have hw₁ : w ∈ (k₁.insertion.coord i).target := (hl i).2.2.ge (hr.subset_target _ hw)
      have hy : (k₁.insertion.coord i).symm w ∈ k₁.coordDomain i :=
        (k₁.insertion.coord i).map_target hw₁
      have he : k.coord (glueingPointIndex G i) (G.collapse ((k₁.insertion.coord i).symm w)) = w :=
        ((hl i).2.1 hy).symm.trans ((k₁.insertion.coord i).right_inv hw₁)
      rw [(hl i).1] at hy
      have h' := (k.insertion.coord (glueingPointIndex G i)).left_inv hy.2
      rw [show k.insertion.coord (glueingPointIndex G i)
        (G.collapse ((k₁.insertion.coord i).symm w)) = w from he] at h'
      exact h'.symm
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact (hr.disjoint _ _ ((injective_glueingPointIndex G).ne hij)).le_bot
      ⟨⟨w, hw, (hsub i w hw).symm⟩, ⟨w', hw', (hsub j w' hw').symm.trans
        (congrArg G.collapse e)⟩⟩

end FarTopology.ConformalBlocks.PointedCurve

end
