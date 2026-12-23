/-
The ends of the spaces of rectangles between lines through the origin.
-/
import Canon.Lemmas.Published5.ConcurrentLines
import Canon.Lemmas.Published5.FamilyEnds

/-!
# Ends for lines through the origin

Four different lines through the origin of the plane are the curves.  For the complex structure all
polygons between them are constant, and the two ends of the space of rectangles are modelled on two
pairs of constant triangles.

## Main result

* `Published5.ConcurrentLines.exists_isRectangleEnd_lineClass`: the two ends.
-/

open scoped Manifold
open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis TriangleModel

noncomputable section

namespace Published5

/-- The constant maps break into constant ones. -/
theorem breaksInto_const {X : Type*} [TopologicalSpace X] (x : X) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) : BreaksInto (fun _ => ContinuousMap.const _ x) r
      (ContinuousMap.const _ x) (ContinuousMap.const _ x) := by
  refine ⟨hr, tendsto_const_nhds, tendsto_const_nhds, fun U hU => ⟨0, Eventually.of_forall
    fun n s _ t _ => ?_⟩⟩
  have hx : ∀ z, diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x) z = x :=
    fun z => by unfold diskExtension; split_ifs <;> rfl
  rw [hx] at hU ⊢
  exact mem_of_mem_nhds hU

namespace ConcurrentLines

/-- For different lines the two ends of this space are modelled on the only two broken rectangles,
which are pairs of constant triangles. -/
theorem exists_isRectangleEnd_lineClass {θ : Fin 4 → ℝ}
    (h : ∀ i j, i < j → (Complex.exp (θ j * I) / Complex.exp (θ i * I)).im ≠ 0) :
    ∃ (b b' : BrokenRectangle 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (fun i => torus (lines θ i))
        (pt 0) (pt 0) (pt 0) (pt 0))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (lineClass θ))),
      IsRectangleEnd b γ ∧ IsRectangleEnd b' (γ ∘ Neg.neg) ∧ ∀ c, c = b ∨ c = b' := by
  have ht : ∀ i j l, ContinuousMap.const _ (pt 0) ∈ holomorphicTriangles 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (torus (lines θ i))
      (torus (lines θ j)) (torus (lines θ l)) (pt 0) (pt 0) (pt 0) := fun i j l =>
    ⟨Quot.mk _ ⟨_, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => zero_mem_torus_lines θ i, fun _ _ _ _ => zero_mem_torus_lines θ j,
      fun _ _ _ _ => zero_mem_torus_lines θ l⟩⟩, _, rfl, isHolomorphicDisk_const⟩
  have hu : ∀ {i j l x y v}, i < j → holomorphicTriangles 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (torus (lines θ i))
      (torus (lines θ j)) (torus (lines θ l)) x y v ⊆ {ContinuousMap.const _ (pt 0)} := by
    rintro i j l x y v hij f ⟨ψ, ⟨hx, hy, hv, hi, hj, hl⟩, -, hf⟩
    refine eq_const_of_mem_torus_lines hf θ (fun z hz => ?_) (eq_pt_zero (h i j hij)
      (hi _ (by simp) (by simp)) (hj _ (by simp) (by simp) (by simp)))
    rcases le_total 0 (z : ℂ).re with h1 | h1
    · exact ⟨i, hi _ hz h1⟩
    rcases le_total (z : ℂ).im 0 with h2 | h2
    exacts [⟨j, hj _ hz h1 h2⟩, ⟨l, hl _ hz h1 h2⟩]
  refine exists_isRectangleEnd_of_family (u := fun _ => ContinuousMap.const _ (pt 0))
    continuous_const (rectangleModuli_lineClass θ) (fun i j x y hij => ?_)
    (f := ⟨_, ht 0 1 2⟩) (g := ⟨_, ht 0 2 3⟩) (f' := ⟨_, ht 1 2 3⟩) (g' := ⟨_, ht 0 1 3⟩)
    (fun _ => hu (by decide)) (hu (by decide)) (fun _ => hu (by decide)) (hu (by decide))
    (fun _ => breaksInto_const _) fun _ hh h0 =>
      breaksInto_const _ ((tendsto_dualHeight_iff hh).2 h0)
  refine eq_empty_of_forall_notMem ?_
  rintro v ⟨⟨φ, -, ⟨hx, hy, hi, hj⟩, -, hv⟩, z, hz⟩
  refine hz ?_
  rw [eq_const_of_mem_torus_lines hv θ (fun z hz => ?_) (eq_pt_zero (h i j hij)
    (hi _ (by simp) (by simp)) (hj _ (by simp) (by simp)))]
  · rfl
  · rcases le_total 0 (z : ℂ).re with h1 | h1
    exacts [⟨i, hi _ hz h1⟩, ⟨j, hj _ hz h1⟩]

end ConcurrentLines

end Published5

end
