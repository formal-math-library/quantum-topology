/-
The kernels of crossings of all types moved past distant caps and cups.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingCupExchange
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingRelations
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelAssociativity

/-!
# The kernels of crossings moved past distant caps and cups

`O_Z` moves past a distant cap and cup.  The normalised twisted kernel `T` is its inverse, by the
second Reidemeister move, so it moves past them as well, and so do the shifts and twists of both
that are the kernels of the four types of crossings.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_exchange_of_inverse`
* `KernelCalculus.CautisKamnitzer.nonempty_crossingKernel_exchange_capKernel`
* `KernelCalculus.CautisKamnitzer.nonempty_cupKernel_exchange_crossingKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N : ℕ} {w : Fin 2 → ℤ}
  (kink : ∀ {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (l : Fin 4) (i : Fin (n + 1)),
    l = 2 ∨ l = 3 →
      Nonempty (kernelComp (crossingKernel w hn₂ l i) (capKernel w hn hn₂ i) ≅
        capKernel w hn hn₂ i))

/-- **A kernel moved past another takes its inverse with it.** -/
theorem nonempty_exchange_of_inverse {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {C : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {Z T : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram ha 2 w)).Modules}
    {Z' T' : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hb 2 w)).Modules}
    {D : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram ha 2 w)).Modules}
    {D' : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hb 2 w)).Modules}
    (oneC : Nonempty (kernelComp D' C ≅ C)) (Cone : Nonempty (kernelComp C D ≅ C))
    (h : Nonempty (kernelComp Z' C ≅ kernelComp C Z)) (hT : Nonempty (kernelComp Z T ≅ D))
    (hT' : Nonempty (kernelComp T' Z' ≅ D')) :
    Nonempty (kernelComp T' C ≅ kernelComp C T) :=
  ⟨((kernelConvolution ha hb hb 2 w).obj T').mapIso (Cone.some.symm ≪≫
      ((kernelConvolution ha ha hb 2 w).obj C).mapIso hT.some.symm ≪≫
      (nonempty_kernelComp_assoc C Z T).some.symm ≪≫
      ((kernelConvolution ha ha hb 2 w).mapIso h.some.symm).app T ≪≫
      (nonempty_kernelComp_assoc Z' C T).some) ≪≫
    (nonempty_kernelComp_assoc T' Z' _).some.symm ≪≫
    ((kernelConvolution ha hb hb 2 w).mapIso hT'.some).app _ ≪≫
    (nonempty_kernelComp_assoc D' C T).some.symm ≪≫
    ((kernelConvolution ha ha hb 2 w).mapIso oneC.some).app T⟩

/-- Shifts and twists of kernels moved past each other move past each other. -/
theorem nonempty_exchange_of_forms {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N} {s m s' m' : ℤ}
    {C : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {A : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hb 2 w)).Modules}
    {B : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram ha 2 w)).Modules}
    (h : Nonempty (kernelComp A C ≅ kernelComp C B))
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hb 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram ha 2 w)).Modules}
    (k : K ≅ (shiftTwist _ s m).obj A) (l : L ≅ (shiftTwist _ s' m').obj C)
    (k' : K' ≅ (shiftTwist _ s m).obj B) :
    Nonempty (kernelComp K L ≅ kernelComp L K') :=
  ⟨((kernelConvolution ha hb hb 2 w).mapIso k).app L ≪≫
    ((kernelConvolution ha hb hb 2 w).obj _).mapIso l ≪≫ kernelShiftTwistIso rfl rfl _ _ ≪≫
    (shiftTwist _ _ _).mapIso h.some ≪≫
    (kernelShiftTwistIso (add_comm s s') (add_comm m m') _ _).symm ≪≫
    ((kernelConvolution ha ha hb 2 w).obj _).mapIso k'.symm ≪≫
    ((kernelConvolution ha ha hb 2 w).mapIso l.symm).app _⟩

variable {n : ℕ} (hn₂ : n + 2 ≤ N) (hn₄ : n + 2 + 2 ≤ N)
  {a : Fin (n + 1)} {a' b : Fin (n + 2 + 1)} (hab : IsShiftedPlace a a' b)

/-- **The kernel of the identity composed with a bounded coherent kernel** is the kernel. -/
theorem nonempty_diagonalObject_kernelComp {m : ℕ} (hm : m + 2 ≤ N) {a : ℕ} {ha : a ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hm 2 w)).Modules)
    (hK : isBoundedCoherent _ K) : Nonempty (kernelComp (diagonalObject hm 2 w) K ≅ K) :=
  (congrArg (fun D => Nonempty (kernelComp D K ≅ K)) (inDegreeZero_eq hm 2 w _)).mpr
    (nonempty_kernelComp_diagonalSheaf_left hm 2 w K hK)

/-- **A bounded coherent kernel composed with the kernel of the identity** is the kernel. -/
theorem nonempty_kernelComp_diagonalObject {m : ℕ} (hm : m + 2 ≤ N) {b : ℕ} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hb 2 w)).Modules)
    (hK : isBoundedCoherent _ K) : Nonempty (kernelComp K (diagonalObject hm 2 w) ≅ K) :=
  (congrArg (fun D => Nonempty (kernelComp K D ≅ K)) (inDegreeZero_eq hm 2 w _)).mpr
    (nonempty_kernelComp_diagonalSheaf_right hm 2 w K hK)

include kink in
/-- `T` and `Z` are inverse to each other, from the kinks. -/
theorem nonempty_inverse_of_kink {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    Nonempty (kernelComp (twistedObject hn₂ 2 w i) (crossingObject hn₂ 2 w i) ≅
        diagonalObject hn₂ 2 w) ∧
      Nonempty (kernelComp (crossingObject hn₂ 2 w i) (twistedObject hn₂ 2 w i) ≅
        diagonalObject hn₂ 2 w) :=
  nonempty_twistedObject_inverse (e := 0) (hn' := hn) nonempty_kernelComp_assoc
    (fun K hK => nonempty_kernelComp_diagonalObject hn₂ K hK)
    (fun j => nonempty_capObject_conv_cupObject hn₂ hn 2 w j)
    (fun j => kink hn hn₂ 2 j (Or.inl rfl)) (fun j => kink hn hn₂ 3 j (Or.inr rfl)) i

include kink hab in
/-- **A crossing of any type moved past a distant cap.** -/
theorem nonempty_crossingKernel_exchange_capKernel (l : Fin 4) :
    Nonempty (kernelComp (crossingKernel w hn₄ l a') (capKernel w hn₂ hn₄ b) ≅
      kernelComp (capKernel w hn₂ hn₄ b) (crossingKernel w hn₂ l a)) := by
  have hC : isBoundedCoherent _ (capObject hn₄ hn₂ 2 w b) :=
    isBoundedCoherent_singleFunctor (isCoherent_capSheaf _ _ _ _ b) 0
  have hZ := nonempty_crossingObject_exchange_capObject hn₂ hn₄ 2 w a a' b hab
  have hT : Nonempty (kernelComp (twistedObject hn₄ 2 w a') (capObject hn₄ hn₂ 2 w b) ≅
      kernelComp (capObject hn₄ hn₂ 2 w b) (twistedObject hn₂ 2 w a)) :=
    nonempty_exchange_of_inverse (nonempty_diagonalObject_kernelComp hn₄ _ hC)
      (nonempty_kernelComp_diagonalObject hn₂ _ hC) hZ
      (nonempty_inverse_of_kink kink (by omega) hn₂ a).2
      (nonempty_inverse_of_kink kink hn₂ hn₄ a').1
  let c := capKernelIso w hn₄ hn₂ b
  match l with
  | 0 =>
    exact nonempty_exchange_of_forms hZ (crossingKernelZeroIso w hn₄ a') c
      (crossingKernelZeroIso w hn₂ a)
  | 1 =>
    exact nonempty_exchange_of_forms hT (crossingKernelOneIso w hn₄ a') c
      (crossingKernelOneIso w hn₂ a)
  | 2 =>
    exact nonempty_exchange_of_forms hZ (crossingKernelTwoIso w hn₄ a') c
      (crossingKernelTwoIso w hn₂ a)
  | 3 =>
    exact nonempty_exchange_of_forms hT (crossingKernelThreeIso w hn₄ a') c
      (crossingKernelThreeIso w hn₂ a)

include kink hab in
/-- **A cup moved past a distant crossing of any type.** -/
theorem nonempty_cupKernel_exchange_crossingKernel (l : Fin 4) :
    Nonempty (kernelComp (cupKernel w hn₄ hn₂ b) (crossingKernel w hn₄ l a') ≅
      kernelComp (crossingKernel w hn₂ l a) (cupKernel w hn₄ hn₂ b)) := by
  have hU : isBoundedCoherent _ (cupObject hn₄ hn₂ 2 w b) :=
    isBoundedCoherent_singleFunctor (isCoherent_cupSheaf _ _ _ _ b) 0
  have hZ := (nonempty_cupObject_exchange_crossingObject hn₂ hn₄ 2 w a a' b hab).map Iso.symm
  have hT : Nonempty (kernelComp (twistedObject hn₂ 2 w a) (cupObject hn₄ hn₂ 2 w b) ≅
      kernelComp (cupObject hn₄ hn₂ 2 w b) (twistedObject hn₄ 2 w a')) :=
    nonempty_exchange_of_inverse (nonempty_diagonalObject_kernelComp hn₂ _ hU)
      (nonempty_kernelComp_diagonalObject hn₄ _ hU) hZ
      (nonempty_inverse_of_kink kink hn₂ hn₄ a').2
      (nonempty_inverse_of_kink kink (by omega) hn₂ a).1
  let c := cupKernelIso w hn₄ hn₂ b
  refine Nonempty.map Iso.symm ?_
  match l with
  | 0 =>
    exact nonempty_exchange_of_forms hZ (crossingKernelZeroIso w hn₂ a) c
      (crossingKernelZeroIso w hn₄ a')
  | 1 =>
    exact nonempty_exchange_of_forms hT (crossingKernelOneIso w hn₂ a) c
      (crossingKernelOneIso w hn₄ a')
  | 2 =>
    exact nonempty_exchange_of_forms hZ (crossingKernelTwoIso w hn₂ a) c
      (crossingKernelTwoIso w hn₄ a')
  | 3 =>
    exact nonempty_exchange_of_forms hT (crossingKernelThreeIso w hn₂ a) c
      (crossingKernelThreeIso w hn₄ a')

end KernelCalculus.CautisKamnitzer

end
