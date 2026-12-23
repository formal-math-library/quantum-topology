/-
Loops around different punctures of a surface of negative Euler characteristic have different
classes in the skein algebra.
-/
import Canon.Lemmas.Skein.Peripheral.IsotopyEnd
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Surface.PeripheralDisc
import Canon.Lemmas.SurfaceDiagram.SmoothDisc

/-!
# Loops around punctures distinguish the punctures

Let `ι` present `S` as a closed surface `Sbar` of genus `g` with `s` points removed, and exclude
the sphere with at most two punctures (`¬ (g = 0 ∧ s ≤ 2)`): for a surface with a puncture this
is negative Euler characteristic.

On a smooth oriented surface over the half-plane, smooth loops around different punctures have
different classes in the skein algebra over every non-trivial ring
(`Skein.curveClass_ne_of_isPeripheralLoopAround`): they bound no discs
(`Surface.IsPuncturedSurface.not_boundsDisk`), curves with the same class are smoothly isotopic
(`Skein.ThreadedDiagram.curveClass_eq_iff_smoothIsotopic`), and an isotopy fixes the punctures
(`Surface.IsPeripheralLoopAround.image_isotopy`).
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}

/-- On a punctured surface over the half-plane, other than the sphere with at most two
punctures, smooth loops around different punctures have different classes in the skein algebra
over a non-trivial ring. -/
theorem curveClass_ne_of_isPeripheralLoopAround (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) (hS : IsPuncturedSurface ι g s)
    (hgs : ¬ (g = 0 ∧ s ≤ 2)) {u v : Sbar} (huv : u ≠ v) {C D : Set F}
    (hC : IsSmoothSimpleClosedCurve C) (hD : IsSmoothSimpleClosedCurve D)
    (hCu : IsPeripheralLoopAround (range ι)ᶜ u (ι '' C))
    (hDv : IsPeripheralLoopAround (range ι)ᶜ v (ι '' D)) :
    curveClass o R A C ≠ curveClass o R A D := by
  intro h
  obtain ⟨Φ, h1, h0, rfl⟩ := (ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o R A hC
    (fun hd => hS.not_boundsDisk hgs hCu hd.boundsDisk) hD
    fun hd => hS.not_boundsDisk hgs hDv hd.boundsDisk).1 h
  have := hS.1.t2Space
  have := hS.1.compactSpace
  exact huv (hS.eq_of_isPeripheralLoopAround hgs
    (hCu.image_isotopy hS.2.1 hS.2.2.1 Φ.toHomeomorph h1 h0) hDv)

end Skein
