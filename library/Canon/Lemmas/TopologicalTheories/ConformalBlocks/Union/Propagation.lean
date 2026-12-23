/-
Composition of extensions of pointed curves and of propagations of vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedPropagation

/-!
# Extensions and propagations compose

An extension of pointed curves followed by another is an extension, and propagation of vacua
along the one followed by propagation along the other is propagation along the composite.

## Main results

* `FarTopology.ConformalBlocks.IsExtension.trans`: composites of extensions.
* `FarTopology.ConformalBlocks.IsPropagation.trans`: composites of propagations.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

open BordismB CFT LieAlgebra QuantumGroup

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m m' m'' : ℕ}
  {j : Fin m ↪ Fin m'} {j' : Fin m' ↪ Fin m''}

/-- A pointed curve is an extension of itself. -/
theorem IsExtension.refl (c : PointedCurve S m) :
    IsExtension (Embedding.refl (Fin m)) c c :=
  ⟨mdifferentiable_id, fun i => by
    have hi : i.map id (Embedding.refl (Fin m)) = i := by cases i <;> rfl
    rw [hi]
    exact ⟨rfl, Filter.EventuallyEq.rfl⟩⟩

/-- The composite of two extensions of pointed curves is an extension. -/
theorem IsExtension.trans {c : PointedCurve S m} {c' : PointedCurve S m'}
    {c'' : PointedCurve S m''} (h : IsExtension j c c') (h' : IsExtension j' c' c'') :
    IsExtension (j.trans j') c c'' :=
  ⟨h'.1.comp h.1, fun i => by
    have hi : i.map id (j.trans j') = (i.map id j).map id j' := by cases i <;> rfl
    obtain ⟨hp, hc⟩ := h.2 i
    obtain ⟨hp', hc'⟩ := h'.2 (i.map id j)
    rw [hp] at hc'
    rw [hi]
    exact ⟨hp'.trans hp, hc'.trans hc⟩⟩

variable (hN) in
/-- A form propagates to itself. -/
theorem IsPropagation.refl (l : S.points → Weight N K)
    (Φ : Module.Dual ℂ (StateSpace hN l m)) : IsPropagation hN (Embedding.refl (Fin m)) l Φ Φ := by
  intro u u' hp hj _
  congr 2
  funext i
  rcases i with p | k
  · exact hp p
  · exact hj k

/-- **Propagations compose.** -/
theorem IsPropagation.trans {l : S.points → Weight N K} {Φ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ' : Module.Dual ℂ (StateSpace hN l m')} {Φ'' : Module.Dual ℂ (StateSpace hN l m'')}
    (h : IsPropagation hN j l Φ Φ') (h' : IsPropagation hN j' l Φ' Φ'') :
    IsPropagation hN (j.trans j') l Φ Φ'' := by
  classical
  intro u u'' hp hj hnew
  let u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)
    | .inl p => u (.inl p)
    | .inr k => u'' (.inr (j' k))
  have h₁ := h u u' (fun _ => rfl) (fun k => hj k) fun k hk =>
    hnew (j' k) fun ⟨i, hi⟩ => hk ⟨i, j'.injective hi⟩
  have h₂ := h' u' u'' (fun p => hp p) (fun k => rfl) fun k hk =>
    hnew k fun ⟨i, hi⟩ => hk ⟨j i, hi⟩
  exact h₂.trans h₁

end FarTopology.ConformalBlocks

end
