/-
Steps between the marked shadows of two systems of curves.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic

/-!
# Steps between marked shadows

Let `p : M → F` be a map from an oriented three-manifold to a surface.  The systems of curves of
`M` that the fibred machinery moves have period `1`, and marked diagrams on `F` have period
`2π`; a marked shadow of a system `c` of period `1` is a marked shadow of the curves
`s ↦ c i (s / (2π))`.

The relation `Skein.Fibred.ShadowStep o p J c c'` says that every marked shadow of `c` is carried
to some marked shadow of `c'` by a chain of isotopies and moves.  It depends on the curves only,
and it is reflexive and transitive, so it can be followed along a family of curves piece by piece:
this is the relation that takes the place of the equality of values in the proof of invariance.

## Main definitions and results

* `Skein.Fibred.ShadowStep`: the relation.
* `Skein.Fibred.ShadowStep.refl`, `Skein.Fibred.ShadowStep.trans`: reflexivity and transitivity.
-/

open scoped Manifold ContDiff Topology

namespace Skein.Fibred

open Diagram

/-- The curves `c i`, of period `1`, run through with period `2π`. -/
noncomputable def slowCurves {M : Type*} {n : ℕ} (c : Fin n → ℝ → M) : Fin n → ℝ → M :=
  fun i s => c i (s / (2 * Real.pi))

/-- The point of the curves run through with period `2π` at a parameter. -/
theorem slowCurves_apply {M : Type*} {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n) (s : ℝ) :
    slowCurves c i s = c i (s / (2 * Real.pi)) := rfl

/-- The curves run through with period `2π`, at the parameter `2π s`. -/
theorem slowCurves_two_pi_mul {M : Type*} {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n) (s : ℝ) :
    slowCurves c i (2 * Real.pi * s) = c i s := by
  rw [slowCurves_apply, mul_div_cancel_left₀ s Real.two_pi_pos.ne']

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F}

/-- **A step between marked shadows.**  Every marked shadow of the curves `c i`, of period `1`,
is carried by a chain of isotopies of the surface and moves to a marked shadow of the curves
`c' i`. -/
def ShadowStep (o : Manifold.Orientation I M) (p : M → F) (J : ModelWithCorners ℝ E' H')
    (c c' : Fin n → ℝ → M) : Prop :=
  ∀ D : MarkedDiagram J F n, D.IsMarkedShadow o p (slowCurves c) →
    ∃ D' : MarkedDiagram J F n, D'.IsMarkedShadow o p (slowCurves c') ∧ D.MoveChain D'

/-- Every system of curves is a step away from itself. -/
theorem ShadowStep.refl (o : Manifold.Orientation I M) (p : M → F) (c : Fin n → ℝ → M) :
    ShadowStep o p J c c :=
  fun D hD => ⟨D, hD, MarkedDiagram.MoveChain.refl D⟩

/-- Steps between marked shadows can be composed. -/
theorem ShadowStep.trans {c c' c'' : Fin n → ℝ → M} (h : ShadowStep o p J c c')
    (h' : ShadowStep o p J c' c'') : ShadowStep o p J c c'' := by
  intro D hD
  obtain ⟨D', hD', hchain⟩ := h D hD
  obtain ⟨D'', hD'', hchain'⟩ := h' D' hD'
  exact ⟨D'', hD'', hchain.trans hchain'⟩

end Skein.Fibred
