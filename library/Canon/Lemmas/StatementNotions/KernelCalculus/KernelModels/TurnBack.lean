/-
A turn back as a cup and a cap, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapCupComponent

/-!
# A turn back as a cup and a cap

The sheaf of the component over the correspondence of a cap is the composite of a cup with that
cap, so the transform of a shift and twist of it is the transform of the cup followed by that of
the shifted and twisted cap.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.nonempty_turnTransform_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transform of a kernel that is a composite is the composite of the transforms. -/
theorem nonempty_transform_iso_of_comp {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {M : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hc 2 w)).Modules}
    (e : kernelComp K L ≅ M) :
    Nonempty (kernelTransform w M ≅ kernelTransform w L ⋙ kernelTransform w K) :=
  ⟨(fourierMukai _ _).mapIso e.symm ≪≫ fourierMukaiConvolutionObjIso _ _ _ K L⟩

/-- Shifts and twists of the two factors of a kernel come out of it together. -/
theorem nonempty_kernelComp_shiftTwist_iso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    {K K₀ : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L L₀ : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {M : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hc 2 w)).Modules}
    {s m m₁ m₂ k t : ℤ} (eK : K ≅ (shiftTwist _ 0 m₁).obj K₀)
    (eL : L ≅ (shiftTwist _ 0 m₂).obj L₀) (q : kernelComp K₀ L₀ ≅ (shiftTwist _ 0 0).obj M)
    (hk : m₁ + m = k) (ht : m₂ + k = t) :
    Nonempty (kernelComp ((shiftTwist _ s m).obj K) L ≅ (shiftTwist _ s t).obj M) :=
  ⟨((kernelConvolution ha hb hc 2 w).mapIso ((shiftTwist _ s m).mapIso eK ≪≫
      (shiftTwistAddIso _ (zero_add s) hk).app _)).app _ ≪≫
    ((kernelConvolution ha hb hc 2 w).obj _).mapIso eL ≪≫
    kernelShiftTwistIso (zero_add s) ht K₀ L₀ ≪≫
    (shiftTwist _ s t).mapIso (q ≪≫ (shiftTwistZeroIso _).app _)⟩

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- **A shifted and twisted turn back is a cup followed by such a cap.** -/
theorem nonempty_turnTransform_iso (i : Fin (n + 1)) {s t u : ℤ} (h : u + 1 = t) :
    Nonempty (kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i))) ≅
      cupTransform w hn₂ hn i ⋙
        kernelTransform w ((shiftTwist _ s u).obj (capKernel w hn hn₂ i))) := by
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn₂ hn 2 w i
  obtain ⟨k⟩ := nonempty_kernelComp_shiftTwist_iso w (s := s) (m := u) (t := t)
    (capKernelIso w hn₂ hn i) (cupKernelIso w hn₂ hn i) q (k := -(i.val : ℤ) + u) rfl (by omega)
  exact nonempty_transform_iso_of_comp w k

end KernelCalculus.KhovanovStudies.KernelModels

end
