/-
Bounded lifts of generators and their still fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# Bounded lifts

Finitely many lifts of generators are bounded, also after one turn about a handle. The static end of
a lift has the still field for this lift, which is unique.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.exists_forall_isEndLabel`: **finitely many lifts are
  bounded.**
* `SeibergWitten.HeegaardPlug.IsAligning.holds_stillField_eq`: **the static fields** of lifts.
-/

open HeegaardFloer Manifold SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Finitely many lifts are bounded**, before and after a turn. -/
theorem IsAligning.exists_forall_isEndLabel (hA : IsAligning F w A P ν ε δ δ₀) {I : Type*}
    [Finite I] (l : I → E.Generator × ℕ)
    {x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1)
    (j : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∀ i, IsEndLabel P n₀ (l i).1 (x i, (l i).2) ∧
      IsEndLabel P n₀ (l i).1 (Function.update (x i) (j i) (x i (j i) + w), (l i).2) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : I × (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) =>
    |x p.1 p.2| + |w|
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (l i).2
  refine ⟨max ⌈C⌉₊ k, fun n₀ hn₀ i => ?_⟩
  have h1 (h) : |x i h| + |w| ≤ n₀ := (hC (i, h)).trans ((Nat.le_ceil C).trans
    (Nat.cast_le.2 ((le_max_left _ _).trans hn₀)))
  have h2 : (l i).2 ≤ n₀ := (hk i).trans ((le_max_right _ _).trans hn₀)
  refine ⟨⟨fun h => ⟨hxl i h, (le_add_of_nonneg_right (abs_nonneg w)).trans (h1 h)⟩, h2⟩,
    fun h => ⟨hA.mem_points_update (hxl i) (j i) h, ?_⟩, h2⟩
  obtain rfl | hj := eq_or_ne h (j i)
  · simp only [Function.update_self]
    exact (abs_add_le _ _).trans (h1 _)
  · simp only [Function.update_of_ne hj]
    exact (le_add_of_nonneg_right (abs_nonneg w)).trans (h1 h)

/-- **The static field of a lift** is its only still field. -/
theorem IsAligning.holds_stillField_eq (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsForFineFields F w A P ν ε δ fun η N => ∀ u G, N.IsStill η u G → N.stillField η u = G :=
  (hA.holds_isStill_eq hw).mono fun _ N _ h u G hG =>
    h u _ _ (Classical.epsilon_spec (p := N.IsStill _ u) ⟨G, hG⟩) hG

end SeibergWitten.HeegaardPlug
