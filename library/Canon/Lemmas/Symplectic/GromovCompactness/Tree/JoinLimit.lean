/-
Holomorphy and energy of the joined components.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.DataMaps

/-!
# The joined components as a limit

Each joined component of a root with its trees is holomorphic, a disc with boundary in `L` or a
sphere, and its area is the energy of the curve it comes from.  So the total area is the limit of
the energies of the discs.

## Main results

* `RootTrees.isHolomorphic_joined`: holomorphy.
* `RootTrees.energyAt_joined`: area is energy at every vertex.
* `RootTrees.tendsto_energy_joined`: the energies of the discs tend to the total.
-/

open Set Metric Filter JHolomorphic
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X}

namespace RootTrees

variable (D : RootTrees L e Ω (J none) ħ F E₀)

/-- **Holomorphy.**  The discs have their boundaries in `L`. -/
theorem isHolomorphic_joined (hset : IsCurveSetting L e Ω J)
    (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]) :
    D.joined.toNodalDisc.IsHolomorphic (J none) L := by
  refine D.joined.isHolomorphic_toNodalDisc ?_ ?_
  · rintro (_ | ⟨z, i⟩) hd
    · exact (D.isDisc_component hset hJ hσ hΩσ).1
    · exact ((D.tree z).isDisc_component hset hJ hσ hΩσ hd).1
  · rintro (_ | ⟨z, i⟩) hd
    · exact absurd rfl hd
    · exact ((D.tree z).isSphere_component hset hJ hσ hΩσ
        (((D.tree z).isCurveSide i).resolve_right hd)).1

/-- **Area is energy** at every vertex. -/
theorem energyAt_joined (hset : IsCurveSetting L e Ω J)
    (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (v : D.joined.vertex) : D.joined.energyAt σ v = D.pointTrees.energy v := by
  classical
  rw [RootedData.energyAt]
  split_ifs with hd
  · rcases v with _ | ⟨z, i⟩
    · exact (D.isDisc_component hset hJ hσ hΩσ).2
    · exact ((D.tree z).isDisc_component hset hJ hσ hΩσ hd).2
  · rcases v with _ | ⟨z, i⟩
    · exact absurd rfl hd
    · exact ((D.tree z).isSphere_component hset hJ hσ hΩσ
        (((D.tree z).isCurveSide i).resolve_right hd)).2

/-- **Nothing is lost**: the energies of the discs tend to the energy of the nodal disc. -/
theorem tendsto_energy_joined (hset : IsCurveSetting L e Ω J)
    (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]) :
    Tendsto E₀ atTop (𝓝 (D.joined.toNodalDisc.energy σ)) := by
  classical
  let := D.joined.fintype
  rw [D.joined.energy_toNodalDisc,
    Finset.sum_congr rfl fun v _ => D.energyAt_joined hset hJ hσ hΩσ v]
  exact (D.pointTrees.sum_energy (q := D.limitInv 0) (hB := D.isRootLimit.subset)) ▸
    D.isRootLimit.tendsto_energy

end RootTrees

end Symplectic.GromovCompactness
