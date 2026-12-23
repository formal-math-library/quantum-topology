/-
Trees of bubbles at the points of a root limit.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleExists
import Canon.Lemmas.Symplectic.GromovCompactness.Root.BubbleSeq

/-!
# The trees at the points of the root

At each point of concentration of a root limit the translated readings have one point of
concentration, so they have a tree of bubbles along a subsequence.  One point after the other,
one subsequence has trees at all the points.

## Main results

* `Symplectic.GromovCompactness.IsCurveSetting.exists_rootTrees`: the trees at all the points.
-/

open Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The trees at all the points of the root.**  Below a positive quantum a root limit of a
sequence of discs has, along one subsequence, trees of bubbles at its points. -/
theorem IsCurveSetting.exists_rootTrees (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ)
      (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ)) (mass : ℝ × ℝ → ℝ),
      IsDiscSequence L e Ω J κ F E₀ C → IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass →
      ∃ (φ : ℕ → ℕ) (D : RootTrees L e Ω (J none) ħ (F ∘ φ) (E₀ ∘ φ)), StrictMono φ ∧
        D.limit = w ∧ D.limitInv = w' ∧ D.points = B ∧ D.mass = mass := by
  classical
  obtain ⟨ħ₀, hħ₀, htree⟩ := h.exists_quantum_bubbleTree
  refine ⟨ħ₀, hħ₀, fun ħ hħ κ F E₀ C w w' B mass hF hR => ?_⟩
  have key : ∀ s ⊆ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ s,
      Nonempty (BubbleTree L e Ω (J none) ħ (nodeSide z)
        (fun n => halfReading (F (φ n)) 1 ∘ affineMap z 1) (w ∘ affineMap z 1) (mass z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨id, strictMono_id, by simp⟩
    | @insert z s hz ihs =>
      intro hsub
      obtain ⟨φ₁, hφ₁, h1⟩ := ihs ((Finset.subset_insert z s).trans hsub)
      have hzB : z ∈ B := hsub (Finset.mem_insert_self z s)
      obtain ⟨ρ, hseq⟩ := (hR.comp hφ₁.tendsto_atTop).exists_isBubbleSeq
        (hF.comp hφ₁.tendsto_atTop) hħ.1 hzB
      obtain ⟨φ₂, hφ₂, T⟩ := htree ħ hħ _ (hF.index.comp hφ₁.tendsto_atTop) _ ρ _ _ _ hseq
        (hR.le_mass z hzB)
      refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact T
      · exact (h1 y hy).map fun T' => T'.comp hφ₂.tendsto_atTop
  obtain ⟨φ, hφ, hall⟩ := key B Subset.rfl
  exact ⟨φ,
    { limit := w
      limitInv := w'
      points := B
      mass := mass
      isRootLimit := hR.comp hφ.tendsto_atTop
      tree := fun z => (hall z z.2).some }, hφ, rfl, rfl, rfl, rfl⟩

end Symplectic.GromovCompactness
