/-
The fundamental classes of a Riemann surface with boundary and of a piece of it.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.FundamentalClass

/-!
# The class of a piece of a surface

Relative to the complement of a compact set, a compact Riemann surface with boundary and a piece of
it that contains this set have one class.

## Main result

* `SkeinsOnBranes.map_eq_of_isLocallyDisc`: the statement, for a piece given by an injective
  holomorphic map.
-/

noncomputable section

open Set Metric AlgebraicTopology CategoryTheory EuclideanHalfSpace
open scoped Manifold ContDiff

namespace SkeinsOnBranes

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [BorderedRiemannSurface S']

/-- **A surface and a piece of it have one class** relative to the complement of a compact set in
the piece. -/
theorem map_eq_of_isLocallyDisc {j : C(S, S')} (hj : Function.Injective j)
    (hi : MapsTo j ((𝓡∂ 2).interior S) ((𝓡∂ 2).interior S'))
    (hd : ∀ φ : ℂ → S, φ 0 ∈ (𝓡∂ 2).interior S → ContinuousAt φ 0 →
      (∃ r > 0, DifferentiableOn ℂ
        (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) →
      ∃ r > 0, DifferentiableOn ℂ
        (toComplex ∘ chartAt (EuclideanHalfSpace 2) (j (φ 0)) ∘ j ∘ φ) (ball 0 r))
    {K : Set S'} (hK : IsCompact K) (hKj : K ⊆ j '' (𝓡∂ 2).interior S)
    (hb : MapsTo j ((𝓡∂ 2).boundary S) Kᶜ)
    (hb' : MapsTo (ContinuousMap.id S') ((𝓡∂ 2).boundary S') Kᶜ)
    {z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2}
    {z' : relativeHomology ℤ (univ : Set S') ((𝓡∂ 2).boundary S') (subset_univ _) 2}
    (hz : IsLocallyDisc z) (hz' : IsLocallyDisc z') :
    (relativeHomology.map ℤ j (subset_univ _) (subset_univ Kᶜ) (mapsTo_univ _ _) hb 2).hom z =
      (relativeHomology.map ℤ (ContinuousMap.id S') (subset_univ _) (subset_univ Kᶜ)
        (mapsTo_univ _ _) hb' 2).hom z' := by
  have hdet := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
    (fun y => ⟨_, _, (chartAt _ y).open_source, mem_chart_source _ y,
      (chartAt (EuclideanHalfSpace 2) y).isOpenEmbedding_restrict⟩) hK).2
  refine sub_eq_zero.1 (hdet _ fun y hy => ?_)
  rw [map_sub, sub_eq_zero]
  obtain ⟨x, hx, rfl⟩ := hKj hy
  obtain ⟨φ, rfl, hc, hinj, hm, hr⟩ := FurtherNotions.SkeinCountTests.exists_holomorphicDisc hx
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hx' : MapsTo (ContinuousMap.id S) ((𝓡∂ 2).boundary S) ({φ 0}ᶜ : Set S) := by
    rintro p hp rfl
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx hp
  have hy' : MapsTo (ContinuousMap.id S') ((𝓡∂ 2).boundary S') ({j (φ 0)}ᶜ : Set S') := by
    rintro p hp rfl
    exact hb' hp hy
  have hj' : MapsTo j ({φ 0}ᶜ : Set S) ({j (φ 0)}ᶜ : Set S') := fun p hp h => hp (hj h)
  have hKy : MapsTo (ContinuousMap.id S') Kᶜ ({j (φ 0)}ᶜ : Set S') := by
    rintro p hp rfl
    exact hp hy
  have hby : MapsTo j ((𝓡∂ 2).boundary S) ({j (φ 0)}ᶜ : Set S') := hj'.comp hx'
  have hsph : MapsTo φ (sphere 0 1) ({φ 0}ᶜ : Set S) := fun w hw h =>
    ne_of_mem_sphere hw one_ne_zero (hinj (sphere_subset_closedBall hw) h0 h)
  have e1 : relativeHomology.map ℤ j (subset_univ _) (subset_univ Kᶜ) (mapsTo_univ _ _) hb 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id S') (subset_univ Kᶜ)
        (subset_univ ({j (φ 0)}ᶜ : Set S')) (mapsTo_univ _ _) hKy 2 =
      relativeHomology.map ℤ j (subset_univ _) (subset_univ ({j (φ 0)}ᶜ : Set S')) (mapsTo_univ _ _)
        hby 2 :=
    (relativeHomology.map_comp ℤ j (ContinuousMap.id S') _ _ _ _ hb _ hKy 2).symm.trans
      (relativeHomology.map_congr ℤ (ContinuousMap.id_comp j) _ _ _ _ _ _ _)
  have e2 : relativeHomology.map ℤ (ContinuousMap.id S) (subset_univ _)
        (subset_univ ({φ 0}ᶜ : Set S)) (mapsTo_univ _ _) hx' 2 ≫
      relativeHomology.map ℤ j (subset_univ ({φ 0}ᶜ : Set S)) (subset_univ ({j (φ 0)}ᶜ : Set S'))
        (mapsTo_univ _ _) hj' 2 =
      relativeHomology.map ℤ j (subset_univ _) (subset_univ ({j (φ 0)}ᶜ : Set S')) (mapsTo_univ _ _)
        hby 2 :=
    (relativeHomology.map_comp ℤ (ContinuousMap.id S) j _ _ _ _ hx' _ hj' 2).symm.trans
      (relativeHomology.map_congr ℤ (ContinuousMap.comp_id j) _ _ _ _ _ _ _)
  have e3 : relativeHomology.map ℤ (ContinuousMap.id S') (subset_univ _) (subset_univ Kᶜ)
        (mapsTo_univ _ _) hb' 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id S') (subset_univ Kᶜ)
        (subset_univ ({j (φ 0)}ᶜ : Set S')) (mapsTo_univ _ _) hKy 2 =
      relativeHomology.map ℤ (ContinuousMap.id S') (subset_univ _)
        (subset_univ ({j (φ 0)}ᶜ : Set S')) (mapsTo_univ _ _) hy' 2 :=
    relativeHomology.map_id_comp_map_id ℤ _ _ _ _ _ _ _ _ _ 2
  have e4 := congrArg (fun f => f.hom z) (e1.trans e2.symm)
  have e5 := congrArg (fun f => f.hom z') e3
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e4 e5
  rw [hz φ hx' hc hinj hm hr, map_discClass' j hj' hc hsph] at e4
  rw [hz' (j ∘ φ) hy' (j.continuous.comp_continuousOn hc) (hj.comp_injOn hinj) (hi.comp hm)
    (hd φ hx (hc.continuousAt (closedBall_mem_nhds 0 one_pos)) hr)] at e5
  exact e4.trans e5.symm

end SkeinsOnBranes
