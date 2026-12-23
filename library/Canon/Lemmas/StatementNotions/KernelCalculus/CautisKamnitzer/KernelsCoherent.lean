/-
The kernels of tangle diagrams are bounded coherent.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent

/-!
# The kernels of tangle diagrams are bounded coherent

The kernels of caps, cups and crossings are coherent sheaves in one degree up to twist, and
convolution keeps bounded coherent cohomology, so the kernel of a diagram has bounded coherent
cohomology.

## Main results

* `KernelCalculus.CautisKamnitzer.isBoundedCoherent_capKernel`, `isBoundedCoherent_cupKernel`,
  `isBoundedCoherent_crossingKernel`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits

open ZeroObject

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable (w : Fin 2 → ℤ) {N a : ℕ}

/-- A coherent sheaf in one degree, twisted, is bounded coherent. -/
theorem isBoundedCoherent_shiftedSheaf {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {M : X.Modules} (hM : IsCoherent M) (m k : ℤ) : isBoundedCoherent X (shiftedSheaf M m k) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_singleFunctor hM m) k

/-- **The kernel of a cap is bounded coherent.** -/
theorem isBoundedCoherent_capKernel (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (i : Fin (a + 1)) :
    isBoundedCoherent _ (capKernel w ha ha₂ i) :=
  isBoundedCoherent_shiftedSheaf (isCoherent_capSheaf _ _ _ _ i) _ _

/-- **The kernel of a cup is bounded coherent.** -/
theorem isBoundedCoherent_cupKernel (ha₂ : a + 2 ≤ N) (ha : a ≤ N) (i : Fin (a + 1)) :
    isBoundedCoherent _ (cupKernel w ha₂ ha i) :=
  isBoundedCoherent_shiftedSheaf (isCoherent_cupSheaf _ _ _ _ i) _ _

/-- **The kernels of the crossings are bounded coherent.** -/
theorem isBoundedCoherent_crossingKernel (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1)) :
    isBoundedCoherent _ (crossingKernel w ha₂ l i) :=
  match l with
  | 0 => isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _
  | 1 => isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _
  | 2 => isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _
  | 3 => isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _

end KernelCalculus.CautisKamnitzer
