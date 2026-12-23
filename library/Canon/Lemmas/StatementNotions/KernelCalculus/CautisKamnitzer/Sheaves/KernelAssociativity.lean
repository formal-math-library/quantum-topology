/-
Associativity of the composite of kernels between the varieties of Cautis and Kamnitzer.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.KernelComposition

/-!
# Associativity of the composite of kernels

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_kernelComp_assoc`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {he : e ≤ N} {d : ℤ}
  {w : Fin 2 → ℤ}

/-- **Kernels compose associatively.** -/
theorem nonempty_kernelComp_assoc
    (K : DerivedCategory ((chartDiagram hc d w).prod (chartDiagram he d w)).Modules)
    (L : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (M : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    Nonempty (kernelComp (kernelComp K L) M ≅ kernelComp K (kernelComp L M)) := by
  let := wordOrder b
  let := wordOrder c
  refine nonempty_iso_of_eq ?_ ?_ (Nonempty.intro (convolutionObjAssocIso (chartDiagram ha d w)
    (chartDiagram hb d w) (chartDiagram hc d w) (chartDiagram he d w) K L M).symm)
  · exact (kernelComp_eq _ _).trans (congr (congrArg (fun G => Functor.obj G)
      (congr rfl ((kernelComp_eq K L).trans (congr (congrArg (fun G => Functor.obj G)
        (congr rfl rfl)) rfl)))) rfl)
  · exact (kernelComp_eq _ _).trans (congr (congrArg (fun G => Functor.obj G) (congr rfl rfl))
      ((kernelComp_eq L M).trans (congr (congrArg (fun G => Functor.obj G) (congr rfl rfl)) rfl)))

end KernelCalculus.CautisKamnitzer

end
