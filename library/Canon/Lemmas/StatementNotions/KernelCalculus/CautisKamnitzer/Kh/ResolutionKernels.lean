/-
The kernels of the two resolutions of a crossing.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.Unoriented
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.AdjointObjects
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The kernels of the resolutions of a crossing

The vertical resolution has the diagonal as kernel and the turn back the component o the cap
twisted by one; at height one in the cube a kernel is shifted by one and twisted by minus one.
Then the unoriented kernel of a crossing, shifted by one, is the cone of a morphism from the
resolution at height zero to that at height one.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.resolutionKernel`
* `KernelCalculus.CautisKamnitzer.exists_distTriang_resolution`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

section Triangles

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Two twists of a sheaf in degree zero, one before and one after it is put there. -/
def twistSingleIso (M : X.Modules) {a b c : ℤ} (h : a + b = c) :
    (X.derivedTwist b).obj ((DerivedCategory.singleFunctor X.Modules 0).obj ((X.twist a).obj M)) ≅
      shiftedSheaf M 0 c :=
  (derivedTwistSingleIso X b 0).appComp ((X.twist a).obj M) ≪≫
    (DerivedCategory.singleFunctor X.Modules 0).mapIso ((twistAddIso h).appCompLeft M) ≪≫
    ((derivedTwistSingleIso X c 0).appComp M).symm

/-- The twist by one of a complex, shifted by one and twisted back. -/
def shiftTwistTwistIso (K : DerivedCategory X.Modules) :
    (shiftTwist X 1 (-1)).obj ((X.derivedTwist 1).obj K) ≅ K⟦(1 : ℤ)⟧ :=
  ((X.derivedTwist (-1)).commShiftIso (1 : ℤ)).appComp ((X.derivedTwist 1).obj K) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((derivedTwistAddIso X (show (1 : ℤ) + -1 = 0 by norm_num)).appCompLeft K ≪≫
        (derivedTwistZeroIso X).appSelf K)

/-- A shifted sheaf does not depend on how its diagram is written. -/
theorem shiftedSheaf_heq {Y : GradedRingDiagram P} (h : X = Y) {M : X.Modules} {M' : Y.Modules}
    (hM : HEq M M') (m k : ℤ) : HEq (shiftedSheaf M m k) (shiftedSheaf M' m k) := by
  subst h
  cases hM
  rfl

/-- There is a triangle on three sheaves in degree zero. -/
def HasTriangle (A B D : X.Modules) : Prop :=
  ∃ (f : (DerivedCategory.singleFunctor X.Modules 0).obj A ⟶
        (DerivedCategory.singleFunctor X.Modules 0).obj B)
      (g : (DerivedCategory.singleFunctor X.Modules 0).obj B ⟶
        (DerivedCategory.singleFunctor X.Modules 0).obj D)
      (h : (DerivedCategory.singleFunctor X.Modules 0).obj D ⟶
        ((DerivedCategory.singleFunctor X.Modules 0).obj A)⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang _

/-- The third object, shifted by one, is a cone of a morphism between the first two. -/
def IsShiftedCone (A B K : DerivedCategory X.Modules) : Prop :=
  ∃ (δ : A ⟶ B) (j : B ⟶ K⟦(1 : ℤ)⟧) (p : K⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧), Triangle.mk δ j p ∈ distTriang _

/-- The triangle `D → Z{2} → Q{2}`, rotated and twisted. -/
theorem HasTriangle.twisted {D Z Q Z' Q' : X.Modules} (h : HasTriangle D Z' Q')
    (hZ : Z' = (X.twist 2).obj Z) (hQ : Q' = (X.twist 2).obj Q) :
    IsShiftedCone (shiftedSheaf Q 0 1)
      ((shiftTwist X 1 (-1)).obj ((DerivedCategory.singleFunctor X.Modules 0).obj D))
      (shiftedSheaf Z 0 1) := by
  subst hZ hQ
  obtain ⟨ι, π, δ, hT⟩ := h
  exact exists_distTriang_of_isos
    (rot_of_distTriang _ (rot_of_distTriang _ ((X.derivedTwist (-1)).map_distinguished _ hT)))
    (twistSingleIso Q (show (2 : ℤ) + -1 = 1 by norm_num)).symm
    (((X.derivedTwist (-1)).commShiftIso (1 : ℤ)).appComp _)
    ((shiftFunctor _ (1 : ℤ)).mapIso (twistSingleIso Z (show (2 : ℤ) + -1 = 1 by norm_num)).symm)

/-- The triangle `Q → Z → D`, rotated. -/
theorem HasTriangle.untwisted {D Z Q : X.Modules} (h : HasTriangle Q Z D) :
    IsShiftedCone ((DerivedCategory.singleFunctor X.Modules 0).obj D)
      ((shiftTwist X 1 (-1)).obj (shiftedSheaf Q 0 1)) (shiftedSheaf Z 0 0) := by
  obtain ⟨j, p, δ, hT⟩ := h
  exact exists_distTriang_of_isos (rot_of_distTriang _ (rot_of_distTriang _ hT)) (Iso.refl _)
    (shiftTwistTwistIso _) ((shiftFunctor _ (1 : ℤ)).mapIso ((derivedTwistZeroIso X).appSelf _))

end Triangles

variable (w : Fin 2 → ℤ) {N a : ℕ} (ha₂ : a + 2 ≤ N)

/-- The kernel of a resolution: `turn` is the turn back, `height` the height in the cube. -/
def resolutionKernel (turn height : Bool) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
  let K := bif turn then shiftedSheaf (capComponentSheaf ha₂ 2 w i) 0 1
    else (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha₂ 2 w)
  bif height then (shiftTwist _ 1 (-1)).obj K else K

theorem resolutionKernel_height (turn : Bool) (i : Fin (a + 1)) :
    resolutionKernel w ha₂ turn true i =
      (shiftTwist _ 1 (-1)).obj (resolutionKernel w ha₂ turn false i) :=
  rfl

/-- The unoriented kernel of a crossing depends on the strand above alone. -/
theorem unorientedCrossingKernel_crossingType (x y o : Bool) (i : Fin (a + 1)) :
    unorientedCrossingKernel w ha₂ (crossingType x y o) i =
      bif o then shiftedSheaf (crossingSheaf 2 w ha₂ i) 0 0
        else shiftedSheaf (twistedCrossingSheaf 2 w ha₂ i) 0 1 := by
  cases x <;> cases y <;> cases o <;> rfl

/-- **The kernel of a crossing is a cone between those of its resolutions.**  The resolution of
height `s` turns back exactly if `s = o`. -/
theorem exists_distTriang_resolution (x y o : Bool) (i : Fin (a + 1)) :
    ∃ (δ : resolutionKernel w ha₂ (!o) false i ⟶ resolutionKernel w ha₂ o true i)
      (j : resolutionKernel w ha₂ o true i ⟶
        (unorientedCrossingKernel w ha₂ (crossingType x y o) i)⟦(1 : ℤ)⟧)
      (p : (unorientedCrossingKernel w ha₂ (crossingType x y o) i)⟦(1 : ℤ)⟧ ⟶
        (resolutionKernel w ha₂ (!o) false i)⟦(1 : ℤ)⟧),
      Triangle.mk δ j p ∈ distTriang _ := by
  have hK (M : (crossingProduct ha₂ 2 w).Modules) (m : ℤ) :
      shiftedSheaf (X := (chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)) M 0 m =
        shiftedSheaf (X := crossingProduct ha₂ 2 w) M 0 m :=
    eq_of_heq (shiftedSheaf_heq (X := (chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w))
      (Y := crossingProduct ha₂ 2 w) rfl HEq.rfl 0 m)
  rw [unorientedCrossingKernel_crossingType]
  cases o
  · have h : HasTriangle (X := crossingProduct ha₂ 2 w) (diagonalSheaf ha₂ 2 w)
        (normalisedTwistedCrossing ha₂ 2 w i) (normalisedCapComponent ha₂ 2 w i) :=
      exists_distTriang_twistedCrossing ha₂ 2 w i
    have h' : IsShiftedCone (X := crossingProduct ha₂ 2 w)
        (resolutionKernel w ha₂ (!false) false i) (resolutionKernel w ha₂ false true i)
        (shiftedSheaf (X := crossingProduct ha₂ 2 w) (twistedCrossingSheaf 2 w ha₂ i) 0 1) :=
      h.twisted rfl rfl
    rw [cond_false, hK]
    exact h'
  · have h : HasTriangle (X := crossingProduct ha₂ 2 w) (capComponentSheaf ha₂ 2 w i)
        (crossingSheaf 2 w ha₂ i) (diagonalSheaf ha₂ 2 w) :=
      exists_distTriang_crossing ha₂ 2 w i
    have h' : IsShiftedCone (X := crossingProduct ha₂ 2 w)
        (resolutionKernel w ha₂ (!true) false i) (resolutionKernel w ha₂ true true i)
        (shiftedSheaf (X := crossingProduct ha₂ 2 w) (crossingSheaf 2 w ha₂ i) 0 0) :=
      h.untwisted
    rw [cond_true, hK]
    exact h'

end KernelCalculus.CautisKamnitzer

end
