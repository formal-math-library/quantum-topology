/-
Invariance of the kernel of a tangle from the relations in large ambient spaces.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Ambient.Diagrams
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelClasses

/-!
# Invariance of the kernel of a tangle

If the relations between elementary kernels hold in large ambient spaces, then in every ambient
space that holds all lines of the diagrams, isotopic diagrams have isomorphic kernels and the
kernel of a stack is the convolution of the kernels of its halves: both hold in some larger space,
and the transport from there respects kernels of diagrams and convolution.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_tangleKernel_iso_of_isotopic`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {w : Fin 2 → ℤ} {N : ℕ} {u m v : List Bool}

open TangleDiagram

/-- **Isotopic diagrams have isomorphic kernels in every ambient space that holds them.** -/
theorem nonempty_tangleKernel_iso_of_isotopic (R : EventualKernelRelations w)
    {D D' : TangleDiagram u v} (h : D.Isotopic D') (hD : D.width ≤ N) (hD' : D'.width ≤ N)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (tangleKernel w D N hv hu ≅ tangleKernel w D' N hv hu) := by
  obtain ⟨M, hM, hNM⟩ := ((eventually_tangleKernel_iso_of_isotopic R h).and
    (Filter.eventually_ge_atTop N)).exists
  obtain ⟨e⟩ := hM (hv.trans hNM) (hu.trans hNM)
  obtain ⟨a⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) D hD hv hu
  obtain ⟨b⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) D' hD' hv hu
  exact ⟨a.symm ≪≫ (ambientTransport w hNM hv _ hu _).mapIso e ≪≫ b⟩

end KernelCalculus.CautisKamnitzer

end
