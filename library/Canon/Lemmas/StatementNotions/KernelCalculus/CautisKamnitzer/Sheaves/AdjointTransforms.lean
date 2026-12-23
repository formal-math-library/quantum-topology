/-
The transforms of the kernels of a cap and of the shifted cups adjoint to it.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Amplitude.Cap
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.AdjointObjects
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.KernelComposition
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftTwist

/-!
# The transforms of the kernels of a cap and of the shifted cups adjoint to it

The transform of a cap sends a sheaf to a sheaf, that of `U[-1]{1}` a sheaf in degree `n` to degrees
`n` to `n + 2` and that of `U[1]{-1}` to degrees `n - 2` to `n`; flat sheaves, which cover all
coherent ones, miss the lowest of these degrees.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.kernelTransformCompIso`: the transform of a composite kernel.
* `KernelCalculus.CautisKamnitzer.isZero_homology_fourierMukai_capKernel`,
  `CautisKamnitzer.isZero_homology_fourierMukai_rightAdjointKernel`,
  `CautisKamnitzer.isZero_homology_fourierMukai_leftAdjointKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

attribute [local instance] wordOrder

/-- The transform of a kernel isomorphic to `K[s]{m}` has no cohomology in a degree if that of `K`
has none in the moved degree. -/
theorem isZero_homology_fourierMukai_of_shiftTwist {ι : Type} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] {P : Type} [Preorder P] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram P} {K K' : DerivedCategory (X.prod Y).Modules} {s m j k : ℤ}
    (e : K' ≅ (shiftTwist _ s m).obj K) (h : s + j = k) {A : DerivedCategory X.Modules}
    (hA : IsZero ((homologyFunctor Y.Modules k).obj (((fourierMukai X Y).obj K).obj A))) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj K').obj A)) :=
  (isZero_homology_shiftTwist h hA).of_iso ((homologyFunctor Y.Modules j).mapIso
    (((fourierMukai X Y).mapIso e).app A ≪≫ fourierMukaiShiftTwistAppIso X Y K s m A))

/-- The same for a sheaf in degree zero, with the objects given up to equality. -/
theorem isZero_homology_fourierMukai_of_eq {ι : Type} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] {P : Type} [Preorder P] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram P} {M : (X.prod Y).Modules} {K K' : DerivedCategory (X.prod Y).Modules}
    {s m j k : ℤ} {A A' : DerivedCategory X.Modules}
    (hA : IsZero ((homologyFunctor Y.Modules k).obj
      (((fourierMukai X Y).obj (shiftedSheaf M 0 0)).obj A)))
    (hK : K = (singleFunctor (X.prod Y).Modules 0).obj M) (hAA' : A = A')
    (e : K' ≅ (shiftTwist _ s m).obj K) (h : s + j = k) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj K').obj A')) := by
  subst hK hAA'
  obtain ⟨f⟩ := nonempty_shiftedSheaf_zero_iso M
  exact isZero_homology_fourierMukai_of_shiftTwist (e ≪≫ (shiftTwist _ _ _).mapIso f.symm) h hA

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- **The transform of a composite kernel is the composite of the transforms**, on bounded coherent
objects. -/
def kernelTransformCompIso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
        (fourierMukai (chartDiagram ha 2 w) (chartDiagram hc 2 w)).obj (kernelComp K L) ≅
      (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
        (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj L ⋙
          (fourierMukai (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj K :=
  eqToIso (congrArg (fun T => (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
      (fourierMukai (chartDiagram ha 2 w) (chartDiagram hc 2 w)).obj T) (kernelComp_eq K L)) ≪≫
    Functor.isoWhiskerLeft _ (fourierMukaiConvolutionObjIso _ _ _ K L)

variable {n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The kernel of the right adjoint of a cap is bounded coherent. -/
theorem isBoundedCoherent_rightAdjointKernel :
    isBoundedCoherent _ (rightAdjointKernel w hn hn' i) :=
  isBoundedCoherent_derivedTwist
    (isBoundedCoherent_shift (isBoundedCoherent_cupKernel w hn hn' i) _) _

/-- **The transform of a cap sends sheaves to sheaves.** -/
theorem isZero_homology_fourierMukai_capKernel (M : (chartDiagram hn' 2 w).Modules)
    (hM : IsCoherent M) (k j : ℤ) (hj : j ≠ k) :
    IsZero ((homologyFunctor (chartDiagram hn 2 w).Modules j).obj
      (((fourierMukai (chartDiagram hn' 2 w) (chartDiagram hn 2 w)).obj
        (capKernel w hn' hn i)).obj ((singleFunctor _ k).obj M))) := by
  exact isZero_homology_fourierMukai_of_eq
    (isZero_homology_fourierMukai_capSheaf hn' hn 2 w i M hM hj) (K := capObject hn hn' 2 w i)
    (StatementNotions.obj_eq_of_functorValue_eq rfl) (StatementNotions.obj_eq_of_functorValue_eq rfl)
    (capKernelIso w hn hn' i) (zero_add j)

end KernelCalculus.CautisKamnitzer

end
