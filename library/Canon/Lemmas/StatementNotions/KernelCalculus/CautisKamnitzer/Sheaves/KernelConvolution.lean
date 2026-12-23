/-
The convolution of kernels between the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionShiftTwist

/-!
# Convolution of kernels between the varieties `Y_k`

## Main definitions

* `KernelCalculus.CautisKamnitzer.kernelConvolution`: the convolution on `Y_a × Y_b × Y_c`.
* `KernelCalculus.CautisKamnitzer.kernelComp`: its value, the composite of two kernels.
* `KernelCalculus.CautisKamnitzer.kernelShiftTwistLeftIso`, `kernelShiftTwistRightIso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

/-- Isomorphic objects, each replaced by an equal one.  An equation between values of a functor is
proved by `congr`, argument by argument: the two sides of `F.obj x = G.obj y` are compared by
unfolding both functors otherwise. -/
theorem nonempty_iso_of_eq {D : Type*} [Category D] {A A' B B' : D} (hA : A' = A) (hB : B' = B)
    (h : Nonempty (A ≅ B)) : Nonempty (A' ≅ B') := by
  subst hA hB
  exact h

section

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

/-- The value of the convolution: pull back, tensor, push forward. -/
theorem convolution_obj_obj (K : DerivedCategory (Y.prod Z).Modules)
    (L : DerivedCategory (X.prod Y).Modules) :
    ((convolution X Y Z).obj K).obj L = (derivedPushforwardSnd Y (X.prod Z)).obj
      (((derivedTensor (Y.prod (X.prod Z))).obj ((derivedPullback (Map.proj₁₂ X Y Z)).obj L)).obj
        ((derivedPullback (Map.proj₂₃ X Y Z)).obj K)) := rfl

end

variable {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The convolution of a kernel on `Y_b × Y_c` with one on `Y_a × Y_b`, the charts of the middle
variety ordered as words. -/
@[reducible] def kernelConvolution :
    DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules ⥤
      DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules ⥤
        DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hc d w)).Modules :=
  letI := wordOrder b
  convolution (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w)

variable {ha hb hc d w} in
/-- The composite `K * L` of two kernels, `L` applied first. -/
@[reducible] def kernelComp
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hc d w)).Modules :=
  ((kernelConvolution ha hb hc d w).obj K).obj L

variable {ha hb hc d w} in
/-- The composite of two kernels, written out. -/
theorem kernelComp_eq
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    letI := wordOrder b
    kernelComp K L = ((convolution (chartDiagram ha d w) (chartDiagram hb d w)
      (chartDiagram hc d w)).obj K).obj L := rfl

variable {ha hb hc d w} in
/-- The composite of two kernels, written out to the end. -/
theorem kernelComp_eq_pushforward
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    letI := wordOrder b
    kernelComp K L = (derivedPushforwardSnd (chartDiagram hb d w)
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).obj
      (((derivedTensor ((chartDiagram hb d w).prod
            ((chartDiagram ha d w).prod (chartDiagram hc d w)))).obj
          ((derivedPullback (Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w)
            (chartDiagram hc d w))).obj L)).obj
        ((derivedPullback (Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w)
          (chartDiagram hc d w))).obj K)) := by
  let := wordOrder b
  refine (kernelComp_eq K L).trans ((convolution_obj_obj (chartDiagram ha d w)
    (chartDiagram hb d w) (chartDiagram hc d w) K L).trans ?_)
  exact congr rfl (congr (congrArg (fun G => Functor.obj G) (congr rfl (congr rfl rfl)))
    (congr rfl rfl))

variable (s m : ℤ) (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
  (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules)

/-- A shift and a twist of the kernel applied last come out. -/
def kernelShiftTwistLeftIso :
    kernelComp ((shiftTwist _ s m).obj K) L ≅ (shiftTwist _ s m).obj (kernelComp K L) :=
  letI := wordOrder b
  convolutionShiftTwistLeftIso _ _ _ s m K L

/-- A shift and a twist of the kernel applied first come out. -/
def kernelShiftTwistRightIso :
    kernelComp K ((shiftTwist _ s m).obj L) ≅ (shiftTwist _ s m).obj (kernelComp K L) :=
  letI := wordOrder b
  convolutionShiftTwistRightIso _ _ _ s m K L

end KernelCalculus.CautisKamnitzer

end
