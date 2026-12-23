/-
The energy clause of Gromov convergence for the limit of a sequence of discs.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Root.EnergyClause
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.JoinLimit

/-!
# The energy clause for a root with its trees

For the datum of a limit, along each edge of the joined components, the areas of the discs about
the two ends of the node tend to the areas of the components in the two branches.

## Main results

* `RootTrees.data_energy`: the energy clause.
-/

open Set Metric Filter Matrix JHolomorphic MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {ħ C : ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ}
  {u : ℕ → ℂ → X} {g : ℕ → GL (Fin 2) ℂ}

namespace RootTrees

variable (D : RootTrees L e Ω (J none) ħ F E₀) (h : IsCurveSetting L e Ω J)
  (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
  (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
    Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])

include h hJ hσ hΩσ

open Classical in
/-- **The energy clause.**  Along each edge the areas about the two ends of the node tend to the
energies of the two branches. -/
theorem data_energy (hσn : ∀ n, σ.IsTamed (J (some (κ n))))
    (hu : ∀ n, IsDisc (J (some (κ n))) L (u n)) (hg : ∀ n, IsDiscAutomorphism (g n))
    (hFu : ∀ n x, F n x = reparametrise (u n) (g n * cayleyGL) x)
    (hE₀ : ∀ n, E₀ n = σ.area (u n) (closedBall 0 1)) :
    letI := D.joined.fintype
    ∀ v, v ≠ D.joined.root →
      (∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun n => σ.area (u n) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
          (D.pointTrees.param g (D.joined.parent v) n)⁻¹ • (z : OnePoint ℂ) ∈
            nodeBall (D.joined.down v) ε}) atTop (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0)
            (𝓝 (∑ x with IsBelow D.joined.parent D.joined.root v x, D.joined.energyAt σ x))) ∧
      ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun n => σ.area (u n) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
          (D.pointTrees.param g v n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.joined.up v) ε}) atTop
            (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0)
            (𝓝 (∑ x with ¬IsBelow D.joined.parent D.joined.root v x, D.joined.energyAt σ x)) := by
  let := D.joined.fintype
  have hroot := D.isRootLimit
  simp only [Finset.sum_congr rfl fun x _ => D.energyAt_joined h hJ hσ hΩσ x]
  exact D.pointTrees.energy_clause (q := D.limitInv 0) (hB := hroot.subset)
    (κ := fun n => some (κ n)) h hσn hΩσ hu hg
    (fun n y => by rw [halfReading, one_smul, hFu]) hroot.holomorphic hroot.energy_ne_top
    hroot.tendsto hroot.hasMassAt (funext hE₀ ▸ hroot.tendsto_energy)

end RootTrees

end Symplectic.GromovCompactness
