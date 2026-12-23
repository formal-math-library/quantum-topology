import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphRange
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel

/-!
# Loops act on schemes of lattices

A family of loops moves the lattices of loops in a scheme of lattices to lattices of a larger level.

## Main results

* `SatakeTheory.HeckeSlices.exists_latticeAction`: the action, as a map of schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement
open LanglandsStatement.PuncturedDiscData SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsSatake (graphAct)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {ρ : MatrixRealisation k H} {N M : ℕ} {Γ : Over (Spec (CommRingCat.of k))}

/-- The point of the class of a loop is that of the loop. -/
theorem classWindow_loopTorsorClass {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) :
    classWindow (isLoopClass_loopTorsorClass.2 hg) = loopPointOver hg :=
  Over.OverMorphism.ext (classWindow_left _ hg rfl)

/-- **Loops act on schemes of lattices.** -/
theorem exists_latticeAction (i : Γ ⟶ ρ.latticeAmbient N k) {D : CommAlgCat.{u} k}
    {g : LoopGroup k H D} (hg : HasLevel ρ M g) :
    ∃ h : testScheme D ⨯ Γ ⟶ ρ.latticeAmbient (M + N) k, ∀ ⦃A : CommAlgCat.{u} k⦄ (φ : D ⟶ A)
      (y : testScheme A ⟶ Γ) {g' : LoopGroup k H A} (hg' : HasLevel ρ N g')
      (hφ : HasLevel ρ (M + N)
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g * g')),
      classWindow (isLoopClass_loopTorsorClass.2 hg') = y ≫ i →
        prod.lift (testHom φ) y ≫ h = classWindow (isLoopClass_loopTorsorClass.2 hφ) := by
  have hMN : N + M ≤ M + N := (add_comm N M).le
  refine ⟨prod.map (graphPointOver hg hMN) i ≫ graphAct ρ N (M + N), fun A φ y g' hg' hφ h => ?_⟩
  rw [classWindow_loopTorsorClass hg'] at h
  rw [classWindow_loopTorsorClass hφ, ← graphPointOver_graphAct (hg.map φ.hom) hg' hφ hMN,
    prod.lift_map_assoc, ← h, graphPointOver_pointsMap hg hMN φ]

end SatakeTheory.HeckeSlices

end
