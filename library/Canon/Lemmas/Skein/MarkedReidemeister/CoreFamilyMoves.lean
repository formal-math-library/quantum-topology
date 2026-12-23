/-
Marked shadows at the two ends of a family of core systems are joined by isotopies and moves.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.OneChart
import Canon.Lemmas.Skein.MarkedReidemeister.Global
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# Marked shadows along a family of core systems

Let `p : M → F` be the projection of a smooth `I`-bundle with zero section from an oriented
three-manifold to a surface, and `C u`, `0 ≤ u ≤ 1`, a smooth family of core systems of `M`, of
period `2π`.  A marked shadow of `C 0` is carried by a chain of isotopies of the surface and
moves to a marked shadow of `C 1`; and two marked shadows of `C 1` have the same or the opposite
marked corner at every vertex.

The chain is found one fibre chart at a time
(`Skein.Fibred.IsGermFamily.shadowStep_of_isLocalFamily`), and the fibre charts are put together
by the local-to-global principle for families of core systems
(`Skein.Fibred.IsCoreFamily.rel_of_forall_isLocalFamily`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

open Skein.Fibred

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

/-- **Marked shadows along a family of core systems.**  Let `p : M → F` be the projection of a
smooth `I`-bundle with zero section from an oriented three-manifold to a surface.  A marked
shadow of the start of a smooth family of core systems of period `2π` is carried by a chain of
isotopies of the surface and moves to a marked diagram which has the curves of any given marked
shadow of the end of the family and at every vertex the same or the opposite marked corner. -/
theorem exists_moveChain_of_isCoreFamily (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {C : ℝ → Fin n → ℝ → M}
    (hC : IsCoreFamily2π I C) {D₀ D₁ : MarkedDiagram J F n}
    (h₀ : D₀.IsMarkedShadow o p (C 0)) (h₁ : D₁.IsMarkedShadow o p (C 1)) :
    ∃ D₁', D₀.MoveChain D₁' ∧ D₁'.FlipEquivalent D₁ := by
  have hp : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hsec := hps.isSectioned
  have hC' : IsCoreFamily I fun u i s => C u i (2 * Real.pi * s) := hC
  have hstep : ShadowStep o p J (fun i s => C 0 i (2 * Real.pi * s))
      fun i s => C 1 i (2 * Real.pi * s) :=
    IsCoreFamily.rel_of_forall_isLocalFamily (S := ShadowStep o p J) hE hp (ShadowStep.refl o p)
      (fun _ _ _ h h' => h.trans h')
      (fun e ψ G hψ hG hloc h0 h1 => hG.shadowStep_of_isLocalFamily hE' hp hsec hψ hloc h0 h1)
      hC' (h₀.isRegularOver hsec) (h₁.isRegularOver hsec)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hslow : ∀ u, slowCurves (fun i s => C u i (2 * Real.pi * s)) = C u := fun u =>
    funext fun i => funext fun s => by
      rw [slowCurves_apply, mul_div_cancel₀ _ hpi]
  obtain ⟨D₁', hD₁', hchain⟩ := hstep D₀ (by rw [hslow]; exact h₀)
  rw [hslow] at hD₁'
  exact ⟨D₁', hchain, hD₁'.flipEquivalent h₁ (hC'.2 1 (right_mem_Icc.2 zero_le_one)) hp⟩

end MarkedDiagram

end Diagram
