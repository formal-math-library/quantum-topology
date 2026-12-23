/-
The elementary kernels as shifts and twists of sheaves in degree zero.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingConjugation

/-!
# The elementary kernels as shifts and twists of sheaves in degree zero

With `T = (O_Z ⊗ E^∨ ⊗ E'){2}` and `Z = O_Z` the kernels of the crossings of the types 1 to 4 are
`Z[1]{-1}`, `T[-1]{1}`, `Z[-1]{2}` and `T[1]{-2}`, that of a cap is `C{-i}` and that of a cup
`U{i+1}`.  So relations between the elementary kernels become relations between these sheaves.

## Main results

* `KernelCalculus.CautisKamnitzer.crossingKernelZeroIso`, `crossingKernelOneIso`,
  `crossingKernelTwoIso`, `crossingKernelThreeIso`, `capKernelIso`, `cupKernelIso`
* `KernelCalculus.CautisKamnitzer.nonempty_iso_of_shiftTwist_iso`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

/-- An isomorphism of shifted and twisted objects moves the shift and the twist to one side. -/
theorem nonempty_iso_of_shiftTwist_iso {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {s m s' m' t k : ℤ} (ht : t + s = s') (hk : k + m = m') {A B : DerivedCategory X.Modules}
    (h : Nonempty ((X.shiftTwist s m).obj A ≅ (X.shiftTwist s' m').obj B)) :
    Nonempty (A ≅ (X.shiftTwist t k).obj B) :=
  ⟨((X.shiftTwistAddIso (add_neg_cancel s) (add_neg_cancel m)).app A ≪≫
      X.shiftTwistZeroIso.app A).symm ≪≫ (X.shiftTwist (-s) (-m)).mapIso h.some ≪≫
    (X.shiftTwistAddIso (show s' + -s = t by omega) (show m' + -m = k by omega)).app B⟩

/-- A sheaf in one degree with a twist, the diagram of its variety named. -/
def sheafInDegree {P : Type} [Preorder P] (X : GradedRingDiagram P) (M : X.Modules) (n m : ℤ) :
    DerivedCategory X.Modules :=
  shiftedSheaf M n m

/-- It is that in degree zero, shifted and twisted. -/
def sheafInDegreeIso {P : Type} [Preorder P] (X : GradedRingDiagram P) (M : X.Modules) (n m : ℤ) :
    sheafInDegree X M n m ≅
      (X.shiftTwist (-n) m).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) :=
  derivedTwistSingleShiftIso X M n m

/-- It is a twist of the sheaf in degree zero, shifted and twisted. -/
def sheafInDegreeTwistIso {P : Type} [Preorder P] (X : GradedRingDiagram P) (M : X.Modules)
    {M' : X.Modules} {A : DerivedCategory X.Modules} (k n m : ℤ) (hM : M' = (X.twist k).obj M)
    (hA : A = (DerivedCategory.singleFunctor X.Modules 0).obj M') :
    sheafInDegree X M n m ≅ (X.shiftTwist (-n) (m - k)).obj A :=
  derivedTwistSingleShiftIso X M n m ≪≫
    ((shiftTwistAddIso X (zero_add (-n)) (show k + (m - k) = m by omega)).app _).symm ≪≫
    (shiftTwist _ (-n) (m - k)).mapIso
      ((X.derivedTwist k).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫
        (derivedTwistSingleIso X k 0).app _ ≪≫ eqToIso (by rw [hA, hM]; rfl))

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The crossing of type 1 is a sheaf in one degree. -/
theorem crossingKernel_zero : crossingKernel w hn 0 i =
    sheafInDegree ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)) (crossingSheaf 2 w hn i)
      (-1) (-1) := rfl

/-- The crossing of type 3 is a sheaf in one degree. -/
theorem crossingKernel_two : crossingKernel w hn 2 i =
    sheafInDegree ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)) (crossingSheaf 2 w hn i)
      1 2 := rfl

/-- The crossing of type 1. -/
def crossingKernelZeroIso :
    crossingKernel w hn 0 i ≅ (shiftTwist _ 1 (-1)).obj (crossingObject hn 2 w i) :=
  eqToIso (crossingKernel_zero w hn i) ≪≫
    sheafInDegreeIso (crossingProduct hn 2 w) (crossingSheaf 2 w hn i) (-1) (-1)

/-- The crossing of type 3. -/
def crossingKernelTwoIso :
    crossingKernel w hn 2 i ≅ (shiftTwist _ (-1) 2).obj (crossingObject hn 2 w i) :=
  eqToIso (crossingKernel_two w hn i) ≪≫
    sheafInDegreeIso (crossingProduct hn 2 w) (crossingSheaf 2 w hn i) 1 2

/-- The sheaf of the twisted kernel in one degree, the diagram named. -/
theorem shiftedSheaf_twistedCrossingSheaf (n' m : ℤ) :
    shiftedSheaf (twistedCrossingSheaf 2 w hn i) n' m =
      sheafInDegree ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w))
        (twistedCrossingSheaf 2 w hn i) n' m := rfl

/-- A twisted sheaf in one degree, by the normalised sheaf. -/
def twistedCrossingKernelIso (n' m : ℤ) :
    shiftedSheaf (twistedCrossingSheaf 2 w hn i) n' m ≅
      (shiftTwist _ (-n') (m - 2)).obj (twistedObject hn 2 w i) :=
  eqToIso (shiftedSheaf_twistedCrossingSheaf w hn i n' m) ≪≫
    sheafInDegreeTwistIso (crossingProduct hn 2 w) (twistedCrossingSheaf 2 w hn i)
      (M' := normalisedTwistedCrossing hn 2 w i) 2 n' m rfl rfl

/-- The crossing of type 2. -/
def crossingKernelOneIso :
    crossingKernel w hn 1 i ≅ (shiftTwist _ (-1) 1).obj (twistedObject hn 2 w i) :=
  twistedCrossingKernelIso w hn i 1 3

/-- The crossing of type 4. -/
def crossingKernelThreeIso :
    crossingKernel w hn 3 i ≅ (shiftTwist _ 1 (-2)).obj (twistedObject hn 2 w i) :=
  twistedCrossingKernelIso w hn i (-1) 0

/-- The cap. -/
def capKernelIso :
    capKernel w hn' hn i ≅ (shiftTwist _ 0 (-(i.val : ℤ))).obj (capObject hn hn' 2 w i) :=
  derivedTwistSingleShiftIso ((chartDiagram hn' 2 w).prod (chartDiagram hn 2 w))
    (capSheaf hn' 2 w hn i) 0 _

/-- The cup. -/
def cupKernelIso :
    cupKernel w hn hn' i ≅ (shiftTwist _ 0 ((i.val : ℤ) + 1)).obj (cupObject hn hn' 2 w i) :=
  derivedTwistSingleShiftIso ((chartDiagram hn 2 w).prod (chartDiagram hn' 2 w))
    (cupSheaf hn' 2 w hn i) 0 _

end KernelCalculus.CautisKamnitzer

end
