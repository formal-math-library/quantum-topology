/-
Exchanges and zigzags of the transforms of caps and cups at objects.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Components
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapExchange
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.Zigzag
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.KernelComposition
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftNatural

/-!
# Exchanges and zigzags of the transforms of caps and cups at objects

The isomorphisms of composites of the kernels of caps and cups become isomorphisms of the values
of the composites of their transforms at each object, bounded coherent for the zigzags.  These are
the moves of the objects made from the point by caps alone.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_capTransform_capTransform`
* `KernelCalculus.CautisKamnitzer.nonempty_cupTransform_capTransform_left`,
  `CautisKamnitzer.nonempty_cupTransform_capTransform_right`
* `KernelCalculus.CautisKamnitzer.nonempty_cupTransform_capTransform_zigzag`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transform of the kernel of a cap. -/
@[reducible] def capTransform {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    DerivedCategory (chartDiagram hn 2 w).Modules ⥤
      DerivedCategory (chartDiagram hn₂ 2 w).Modules :=
  letI := wordOrder n
  (fourierMukai (chartDiagram hn 2 w) (chartDiagram hn₂ 2 w)).obj (capKernel w hn hn₂ i)

/-- The transform of the kernel of a cup. -/
@[reducible] def cupTransform {n : ℕ} (hn₂ : n + 2 ≤ N) (hn : n ≤ N) (i : Fin (n + 1)) :
    DerivedCategory (chartDiagram hn₂ 2 w).Modules ⥤
      DerivedCategory (chartDiagram hn 2 w).Modules :=
  letI := wordOrder (n + 2)
  (fourierMukai (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)).obj (cupKernel w hn₂ hn i)

/-- The transform of a kernel, the charts of the source ordered as words. -/
@[reducible] def kernelTransform {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    DerivedCategory (chartDiagram ha 2 w).Modules ⥤ DerivedCategory (chartDiagram hb 2 w).Modules :=
  letI := wordOrder a
  (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj K

attribute [local instance] wordOrder in
/-- The transform of a composite of kernels is the composite of their transforms. -/
theorem nonempty_kernelTransform_kernelComp_iso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    Nonempty (kernelTransform w (kernelComp K L) ≅ kernelTransform w L ⋙ kernelTransform w K) := by
  have h : Nonempty (_ ≅ _) := ⟨fourierMukaiConvolutionObjIso (chartDiagram ha 2 w)
    (chartDiagram hb 2 w) (chartDiagram hc 2 w) K L⟩
  simp -implicitDefEqProofs only [kernelComp, kernelConvolution, kernelTransform,
    ← StatementNotions.functorValue_eq] at h ⊢
  exact h

/-- Isomorphic kernels have isomorphic transforms. -/
def kernelTransformMapIso {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {K K' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (e : K ≅ K') : kernelTransform w K ≅ kernelTransform w K' :=
  letI := wordOrder a
  (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).mapIso e

/-- A shift and a twist of the object come out of the transform of a kernel. -/
def kernelTransformShiftIso {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N} (s m : ℤ)
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    ((chartDiagram ha 2 w).derivedTwist m ⋙
        shiftFunctor (DerivedCategory (chartDiagram ha 2 w).Modules) s) ⋙ kernelTransform w K ≅
      kernelTransform w K ⋙ (chartDiagram hb 2 w).derivedTwist m ⋙
        shiftFunctor (DerivedCategory (chartDiagram hb 2 w).Modules) s :=
  letI := wordOrder a
  (fourierMukaiObjectTwistShiftIso s m (chartDiagram ha 2 w) (chartDiagram hb 2 w)).appRight K

/-- Kernels with isomorphic composites have isomorphic composites of transforms. -/
theorem nonempty_kernelTransform_comp_iso {a b b' c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hb' : b' ≤ N}
    {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ kernelComp K' L')) :
    Nonempty (kernelTransform w L ⋙ kernelTransform w K ≅
      kernelTransform w L' ⋙ kernelTransform w K') := by
  obtain ⟨e⟩ := h
  obtain ⟨u⟩ := nonempty_kernelTransform_kernelComp_iso w K L
  obtain ⟨v⟩ := nonempty_kernelTransform_kernelComp_iso w K' L'
  exact ⟨u.symm ≪≫ kernelTransformMapIso w e ≪≫ v⟩

/-- Kernels with isomorphic composites have composites of transforms with isomorphic values. -/
theorem nonempty_transform_transform_iso {a b b' c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hb' : b' ≤ N}
    {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ kernelComp K' L'))
    (X : DerivedCategory (chartDiagram ha 2 w).Modules) :
    Nonempty ((kernelTransform w K).obj ((kernelTransform w L).obj X) ≅
      (kernelTransform w K').obj ((kernelTransform w L').obj X)) :=
  (nonempty_kernelTransform_comp_iso w h).map fun e => e.app X

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- **Two caps are applied in either order.** -/
theorem nonempty_capTransform_capTransform (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hij : i.val ≤ j.val) (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((capTransform w hn₂ hn₄ ⟨j.val + 2, by omega⟩).obj
        ((capTransform w hn hn₂ i).obj X) ≅
      (capTransform w hn₂ hn₄ ⟨i.val, by omega⟩).obj ((capTransform w hn hn₂ j).obj X)) :=
  nonempty_transform_transform_iso w
    ((nonempty_capKernel_capKernel hn hn₂ hn₄ w i j hij).map Iso.symm) X

/-- **A cup on the left of a cap.** -/
theorem nonempty_cupTransform_capTransform_left (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hij : i.val ≤ j.val) (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((cupTransform w hn₄ hn₂ ⟨i.val, by omega⟩).obj
        ((capTransform w hn₂ hn₄ ⟨j.val + 2, by omega⟩).obj X) ≅
      (capTransform w hn hn₂ j).obj ((cupTransform w hn₂ hn i).obj X)) :=
  nonempty_transform_transform_iso w (nonempty_cupKernel_capKernel hn hn₂ hn₄ w i j hij) X

/-- **A cup on the right of a cap.** -/
theorem nonempty_cupTransform_capTransform_right (hn₄ : n + 2 + 2 ≤ N) (i j : Fin (n + 1))
    (hji : j.val ≤ i.val) (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((cupTransform w hn₄ hn₂ ⟨i.val + 2, by omega⟩).obj
        ((capTransform w hn₂ hn₄ ⟨j.val, by omega⟩).obj X) ≅
      (capTransform w hn hn₂ j).obj ((cupTransform w hn₂ hn i).obj X)) :=
  nonempty_transform_transform_iso w
    ((nonempty_capKernel_cupKernel hn hn₂ hn₄ w j i hji).map Iso.symm) X

/-- The transform of the diagonal is the identity at bounded coherent objects. -/
theorem nonempty_kernelTransform_diagonal (X : DerivedCategory (chartDiagram hn 2 w).Modules)
    (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w ((DerivedCategory.singleFunctor
      ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)).Modules 0).obj
        (diagonalSheaf hn 2 w))).obj X ≅ X) :=
  letI := wordOrder n
  ⟨(fourierMukaiDiagonalSheafIso hn 2 w).app ⟨X, hX⟩⟩

/-- Kernels with the diagonal as composite have transforms inverse to each other on one side. -/
theorem nonempty_transform_transform_iso_self
    {K : DerivedCategory ((chartDiagram hn₂ 2 w).prod (chartDiagram hn 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn₂ 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ (DerivedCategory.singleFunctor
      ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)).Modules 0).obj (diagonalSheaf hn 2 w)))
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w K).obj ((kernelTransform w L).obj X) ≅ X) := by
  obtain ⟨e⟩ := h
  obtain ⟨u⟩ := nonempty_kernelTransform_kernelComp_iso w K L
  obtain ⟨v⟩ := nonempty_kernelTransform_diagonal w hn X hX
  exact ⟨(u.symm ≪≫ kernelTransformMapIso w e).appCompLeft X ≪≫ v⟩

/-- **Both zigzags are isomorphisms at bounded coherent objects.** -/
theorem nonempty_cupTransform_capTransform_zigzag {j : ℕ} (hj : j < n)
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) (hX : isBoundedCoherent _ X) :
    Nonempty ((cupTransform w hn₂ hn ⟨j + 1, by omega⟩).obj
        ((capTransform w hn hn₂ ⟨j, by omega⟩).obj X) ≅ X) ∧
      Nonempty ((cupTransform w hn₂ hn ⟨j, by omega⟩).obj
        ((capTransform w hn hn₂ ⟨j + 1, by omega⟩).obj X) ≅ X) := by
  obtain ⟨h₁, h₂⟩ := nonempty_cupKernel_conv_capKernel hn hn₂ w hj
  exact ⟨nonempty_transform_transform_iso_self w hn hn₂ h₂ X hX,
    nonempty_transform_transform_iso_self w hn hn₂ h₁ X hX⟩

/-- The transform of a cap keeps bounded coherent objects. -/
theorem isBoundedCoherent_capTransform (i : Fin (n + 1))
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X) :
    isBoundedCoherent _ ((capTransform w hn hn₂ i).obj X) :=
  letI := wordOrder n
  isBoundedCoherent_fourierMukai hn 2 w (isPolynomialLocalization_chartDiagram hn₂ 2 w)
    (isBoundedCoherent_capKernel w hn hn₂ i) hX

/-- Shifts and twists keep bounded coherent objects. -/
theorem isBoundedCoherent_shiftTwist_of {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {K : DerivedCategory X.Modules} (hK : isBoundedCoherent X K) (s t : ℤ) :
    isBoundedCoherent X ((shiftTwist X s t).obj K) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_shift hK s) t

/-- Shifts and twists of the structure sheaf of the point are bounded coherent. -/
theorem isBoundedCoherent_shiftTwist_unit (s t : ℤ) :
    isBoundedCoherent _ ((shiftTwist (chartDiagram (Nat.zero_le N) 2 w) s t).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (unitSheaf (chartDiagram (Nat.zero_le N) 2 w)))) :=
  isBoundedCoherent_shiftTwist_of (isBoundedCoherent_singleFunctor
    (M := unitSheaf (chartDiagram (Nat.zero_le N) 2 w))
    (Subquotient.isCoherent_toModule (Subquotient.isQuasicoherent_unit _)) 0) s t

end KernelCalculus.CautisKamnitzer

end
