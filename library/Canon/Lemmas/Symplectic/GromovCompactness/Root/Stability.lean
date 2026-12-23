/-
Stability, or collapse, of the limit of a sequence of discs.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.DataMaps
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Ghost

/-!
# Stability of the limit

Every bubble is stable, so a limit is stable as soon as its root is.  A root that is not is a
constant with at most one point of concentration, that one inside: then the limit is collapsed at
a point of the boundary set, and the boundaries of the discs shrink to it.

## Main results

* `RootTrees.exists_eventually_mapsTo_sphere`: the boundaries shrink.
* `RootTrees.isStable_or_isCollapsed`: stable, or collapsed with shrinking boundaries.
-/

open Set Filter Metric JHolomorphic
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}
  {E₀ : ℕ → ℝ} {u : ℕ → ℂ → X} {G : ℕ → GL (Fin 2) ℂ}

/-- **The boundaries shrink.**  If the root of a limit has no energy and no point of the edge
among its points, it is constant at a point of the boundary set, at infinity as well, and the
discs eventually carry the circle into each neighbourhood of that point. -/
theorem RootTrees.exists_eventually_mapsTo_sphere (hset : IsCurveSetting L e Ω J)
    (hG : ∀ n, MapsHalfSphere (G n))
    (D : RootTrees L e Ω (J none) ħ (fun n x => reparametrise (u n) (G n) x) E₀)
    (h0 : energyOn Ω e halfPlane D.limit univ = 0) (hin : ∀ z ∈ D.points, z.1 ≠ 0) :
    ∃ p ∈ L, (∀ x ∈ halfPlane, D.limit x = p) ∧ D.limitInv 0 = p ∧
      ∀ U ∈ 𝓝 p, ∀ᶠ n in atTop, MapsTo (u n) (sphere 0 1) U := by
  have hS : IsCurveSide halfPlane := Or.inr rfl
  have h0S : (0 : ℝ × ℝ) ∈ halfPlane := by simp [halfPlane]
  have hR := D.isRootLimit
  obtain ⟨p, hp⟩ := (hset.energyOn_univ_eq_zero_iff hS.isSideSet hR.holomorphic).1 h0
  have hc : ContinuousWithinAt D.limitInv halfPlane 0 := by
    simpa using hR.holomorphic_inv.contMDiffOn.continuousOn 0 ⟨mem_univ _, h0S⟩
  refine ⟨p, hp 0 h0S ▸ hR.holomorphic.edge 0 ⟨mem_univ _, h0S⟩ (by simp [interior_halfPlane]),
    hp, apply_eq_of_planeInv_of_eqOn_const hS hR.inv_eq hc hp 0 h0S, fun U hU => ?_⟩
  filter_upwards [hR.eventually_mapsTo_boundary hset.target.isClosedEmbedding.isInducing
    (fun z hz => lt_of_le_of_ne (hR.subset hz).1 (Ne.symm (hin z hz))) hp hU] with n hn
  exact (hG n).mapsTo_sphere hn.1 hn.2

/-- **Stable, or collapsed with shrinking boundaries**, when the root has energy, or weighs three,
or has at most one point and none on the edge. -/
theorem RootTrees.isStable_or_isCollapsed (hset : IsCurveSetting L e Ω J)
    (hG : ∀ n, MapsHalfSphere (G n))
    (D : RootTrees L e Ω (J none) ħ (fun n x => reparametrise (u n) (G n) x) E₀)
    (htri : energyOn Ω e halfPlane D.limit univ ≠ 0 ∨ 3 ≤ nodeWeight D.points ∨
      D.points.card ≤ 1 ∧ ∀ z ∈ D.points, z.1 ≠ 0) :
    D.joined.toNodalDisc.IsStable ∨
      ∃ p ∈ L, D.joined.toNodalDisc.IsCollapsed p ∧
        ∀ U ∈ 𝓝 p, ∀ᶠ n in atTop, MapsTo (u n) (sphere 0 1) U := by
  by_cases h0 : energyOn Ω e halfPlane D.limit univ = 0
  · rcases htri.resolve_left (not_not.2 h0) with h3 | ⟨-, hin⟩
    · exact Or.inl (D.pointTrees.isStable_data (Or.inr h3))
    obtain ⟨p, hpL, hp, hinv, hU⟩ := D.exists_eventually_mapsTo_sphere hset hG h0 hin
    exact Or.inr ⟨p, hpL, D.pointTrees.isCollapsed_data hp hinv hin, hU⟩
  · exact Or.inl (D.pointTrees.isStable_data (Or.inl h0))

end Symplectic.GromovCompactness
