/-
The second Reidemeister move for the kernels of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapComponentNonzero
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution

/-!
# The kernels of the two crossings are inverse to each other

Let `C` and `U` be the sheaves of the cap and the cup at a place, so that `C * U` is a twist of the
sheaf `Q`.  A kernel that takes `C` to a shift and twist of it does the same to `Q`.  For the
kernels `O_Z` and `(O_Z ⊗ E^∨ ⊗ E'){d}` these are `C[1]{-d}` and `C[-1]{d}` (a crossing on top of a
cap at the same place is a curl), and convolution with `C` separates the two possible values of the
composite.  So the two kernels are inverse to each other, given units and associativity on these
objects: the second Reidemeister move of Cautis and Kamnitzer.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_conv_capComponent_iso`
* `KernelCalculus.CautisKamnitzer.nonempty_conv_twisted_crossing_iso_diagonal`,
  `CautisKamnitzer.nonempty_conv_crossing_twisted_iso_diagonal`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

/-- A shifted and twisted object is zero only if the object is. -/
theorem isZero_of_isZero_shiftTwist {P : Type} [Preorder P] {X : GradedRingDiagram P} {s m : ℤ}
    {K : DerivedCategory X.Modules} (h : IsZero ((X.shiftTwist s m).obj K)) : IsZero K :=
  ((X.shiftTwist (-s) (-m)).map_isZero h).of_iso
    ((((X.shiftTwistAddIso (add_neg_cancel s) (add_neg_cancel m)).app K) ≪≫
      X.shiftTwistZeroIso.app K).symm)

/-- There is no morphism from a sheaf to a twist of its shift by minus one. -/
theorem hom_shiftTwist_neg_one_eq_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    (M : X.Modules) (m : ℤ)
    (f : (DerivedCategory.singleFunctor _ 0).obj M ⟶
      (X.shiftTwist (-1) m).obj ((DerivedCategory.singleFunctor _ 0).obj M)) : f = 0 := by
  let e := ((X.derivedTwist m).commShiftIso (-1 : ℤ)).app
      ((DerivedCategory.singleFunctor _ 0).obj M) ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((derivedTwistSingleIso X m 0).app M)
  rw [← cancel_mono e.hom, zero_comp]
  exact DerivedCategory.single_hom_shift_eq_zero (by omega) _

/-- There is no morphism from a twist of the shift by one of a sheaf to the sheaf. -/
theorem hom_shiftTwist_one_eq_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    (M : X.Modules) (m : ℤ)
    (f : (X.shiftTwist 1 m).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (DerivedCategory.singleFunctor _ 0).obj M) : f = 0 := by
  let e := ((X.derivedTwist m).commShiftIso (1 : ℤ)).app
      ((DerivedCategory.singleFunctor _ 0).obj M) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((derivedTwistSingleIso X m 0).app M)
  rw [← cancel_epi e.inv, comp_zero]
  refine (shiftFunctor (DerivedCategory X.Modules) (-1 : ℤ)).map_injective ?_
  rw [Functor.map_zero,
    ← cancel_epi ((shiftFunctorCompIsoId (DerivedCategory X.Modules) (1 : ℤ) (-1)
      (add_neg_cancel 1)).inv.app ((DerivedCategory.singleFunctor _ 0).obj ((X.twist m).obj M))),
    comp_zero]
  exact DerivedCategory.single_hom_shift_eq_zero (M := M) (show (-1 : ℤ) < 0 by omega) _

/-- The twist of a sheaf in degree zero is the twisted sheaf in degree zero, the objects named. -/
def shiftTwistZeroSingleIso {P : Type} [Preorder P] (X : GradedRingDiagram P) (M : X.Modules)
    {M' : X.Modules} {A B : DerivedCategory X.Modules} (m : ℤ) (hM : M' = (X.twist m).obj M)
    (hA : A = (DerivedCategory.singleFunctor X.Modules 0).obj M)
    (hB : B = (DerivedCategory.singleFunctor X.Modules 0).obj M') : (X.shiftTwist 0 m).obj A ≅ B :=
  (X.derivedTwist m).mapIso ((shiftFunctorZero _ ℤ).app _ ≪≫ eqToIso hA) ≪≫
    (derivedTwistSingleIso X m 0).app _ ≪≫ eqToIso (by rw [hB, hM]; rfl)

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The sheaf of the cap at `i`, in degree zero. -/
@[reducible]
def capObject : DerivedCategory ((chartDiagram hn' d w).prod (chartDiagram hn d w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn' d w hn i)

/-- The sheaf of the cup at `i`, in degree zero. -/
@[reducible]
def cupObject : DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hn' d w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn' d w hn i)

/-- The sheaf of the cap in degree zero, written out. -/
theorem capObject_eq : capObject hn hn' d w i =
    (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn' d w hn i) := rfl

/-- The sheaf of the cup in degree zero, written out. -/
theorem cupObject_eq : cupObject hn hn' d w i =
    (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn' d w hn i) := rfl

variable {hn hn' d w i} {e : ℤ}
  (hQ : Nonempty (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i) ≅
    (shiftTwist _ 0 e).obj (inDegreeZero hn d w (capComponentSheaf hn d w i))))

include hQ in
/-- The sheaf of the cap is not zero. -/
theorem not_isZero_capObject : ¬ IsZero (capObject hn hn' d w i) := fun h =>
  not_isZero_single_capComponentSheaf hn d w i (isZero_of_isZero_shiftTwist (m := e)
    ((((kernelConvolution hn hn' hn d w).flip.obj (cupObject hn hn' d w i)).map_isZero h).of_iso
      hQ.some.symm))

include hQ in
/-- **A kernel with a known value on the sheaf of the cap has that value on `Q`.** -/
theorem nonempty_conv_capComponent_iso
    {K : DerivedCategory (crossingProduct hn d w).Modules} {s m : ℤ}
    (hK : Nonempty (kernelComp K (capObject hn hn' d w i) ≅ (shiftTwist _ s m).obj
        (capObject hn hn' d w i)))
    (assoc : Nonempty (kernelComp (kernelComp K (capObject hn hn' d w i)) (cupObject hn hn' d w i) ≅
      kernelComp K (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i)))) :
    Nonempty (kernelComp K (inDegreeZero hn d w (capComponentSheaf hn d w i)) ≅
      (shiftTwist _ s m).obj (inDegreeZero hn d w (capComponentSheaf hn d w i))) := by
  obtain ⟨q⟩ := hQ
  obtain ⟨k⟩ := hK
  obtain ⟨a⟩ := assoc
  let X := crossingProduct hn d w
  let q' : inDegreeZero hn d w (capComponentSheaf hn d w i) ≅
      (X.shiftTwist 0 (-e)).obj (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i)) :=
    ((X.shiftTwistAddIso (add_zero 0) (add_neg_cancel e)).app _ ≪≫
      X.shiftTwistZeroIso.app _).symm ≪≫ (X.shiftTwist 0 (-e)).mapIso q.symm
  exact ⟨((kernelConvolution hn hn hn d w).obj K).mapIso q' ≪≫
    kernelShiftTwistRightIso hn hn hn d w 0 (-e) K _ ≪≫
    (X.shiftTwist 0 (-e)).mapIso (a.symm ≪≫
      ((kernelConvolution hn hn' hn d w).mapIso k).app _ ≪≫
      kernelShiftTwistLeftIso hn hn' hn d w s m _ _ ≪≫ (X.shiftTwist s m).mapIso q) ≪≫
    (X.shiftTwist 0 (-e)).mapIso ((X.shiftTwistAddIso (zero_add s) rfl).app _) ≪≫
    (X.shiftTwistAddIso (add_zero s) (show e + m + -e = m by omega)).app _⟩

variable
  (hZ : Nonempty (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (capObject hn hn' d w i) ≅
    (shiftTwist _ 1 (-d)).obj (capObject hn hn' d w i)))
  (hT : Nonempty (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (capObject hn hn' d w i) ≅
    (shiftTwist _ (-1) d).obj (capObject hn hn' d w i)))

include hQ hZ hT in
/-- **The twisted kernel after `O_Z` is the identity.** -/
theorem nonempty_conv_twisted_crossing_iso_diagonal
    (unit : Nonempty (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (inDegreeZero hn d w (diagonalSheaf hn d w)) ≅
      inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)))
    (assocQ : Nonempty (kernelComp (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d
        w i))
      (capObject hn hn' d w i))
      (cupObject hn hn' d w i) ≅
      kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i))))
    (assocC : Nonempty (kernelComp (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d
        w i))
      (inDegreeZero hn d w (crossingSheaf d w hn i)))
      (capObject hn hn' d w i) ≅
      kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i)) (capObject hn hn' d w i)))) :
    Nonempty (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (inDegreeZero hn d w (crossingSheaf d w hn i)) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w)) := by
  obtain ⟨k⟩ := nonempty_conv_capComponent_iso hQ hT assocQ
  obtain ⟨u⟩ := unit
  obtain ⟨a⟩ := assocC
  obtain ⟨z⟩ := hZ
  obtain ⟨t⟩ := hT
  let X := crossingProduct hn d w
  let Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)
  let := wordOrder (n + 2)
  refine nonempty_obj_crossing_iso_diagonal hn d w i
    ((kernelConvolution hn hn hn d w).obj _)
    ((kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i))
    u
    ((shiftFunctor _ (1 : ℤ)).mapIso k ≪≫
      (X.shiftTwistShiftIso 1).symm.app _ ≪≫
      (X.shiftTwistAddIso (neg_add_cancel 1) (add_zero d)).app _ ≪≫
      shiftTwistZeroSingleIso X (capComponentSheaf hn d w i)
        (M' := normalisedCapComponent hn d w i) d rfl rfl rfl)
    (fun h => not_isZero_capObject hQ (isZero_of_isZero_shiftTwist (h.of_iso t.symm)))
    fun f => ?_
  let α : kernelComp (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (inDegreeZero hn d w (crossingSheaf d w hn i)))
      (capObject hn hn' d w i) ≅
        capObject hn hn' d w i :=
    a ≪≫ ((kernelConvolution hn' hn hn d w).obj _).mapIso z ≪≫
      kernelShiftTwistRightIso hn' hn hn d w 1 (-d) _ _ ≪≫ (Y.shiftTwist 1 (-d)).mapIso t ≪≫
      (Y.shiftTwistAddIso (neg_add_cancel 1) (add_neg_cancel d)).app _ ≪≫
      Y.shiftTwistZeroIso.app _
  rw [← cancel_epi α.inv, comp_zero, ← cancel_mono t.hom, zero_comp]
  exact hom_shiftTwist_neg_one_eq_zero _ _ _

include hQ hZ hT in
/-- **`O_Z` after the twisted kernel is the identity.** -/
theorem nonempty_conv_crossing_twisted_iso_diagonal
    (unit : Nonempty (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (inDegreeZero hn d w (diagonalSheaf hn d w)) ≅
      inDegreeZero hn d w (crossingSheaf d w hn i)))
    (assocQ : Nonempty (kernelComp (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (capObject hn hn' d w i))
      (cupObject hn hn' d w i) ≅
      kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i))))
    (assocC : Nonempty (kernelComp (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)))
      (capObject hn hn' d w i) ≅
      kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) (capObject hn hn' d w
          i)))) :
    Nonempty (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w)) := by
  obtain ⟨k⟩ := nonempty_conv_capComponent_iso hQ hZ assocQ
  obtain ⟨u⟩ := unit
  obtain ⟨a⟩ := assocC
  obtain ⟨z⟩ := hZ
  obtain ⟨t⟩ := hT
  let X := crossingProduct hn d w
  let Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)
  let := wordOrder (n + 2)
  refine nonempty_obj_twistedCrossing_iso_diagonal hn d w i
    ((kernelConvolution hn hn hn d w).obj _)
    ((kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i))
    u
    (((kernelConvolution hn hn hn d w).obj _).mapIso
        (shiftTwistZeroSingleIso X (capComponentSheaf hn d w i)
          (M' := normalisedCapComponent hn d w i)
          (A := inDegreeZero hn d w (capComponentSheaf hn d w i))
          (B := inDegreeZero hn d w (normalisedCapComponent hn d w i)) d rfl rfl rfl).symm ≪≫
      kernelShiftTwistRightIso hn hn hn d w 0 d _ _ ≪≫ (X.shiftTwist 0 d).mapIso k ≪≫
      (X.shiftTwistAddIso (add_zero 1) (neg_add_cancel d)).app _ ≪≫
      (X.shiftTwistShiftIso 1).app _)
    (fun h => not_isZero_capObject hQ (isZero_of_isZero_shiftTwist (h.of_iso z.symm)))
    fun f => ?_
  let α : kernelComp (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
      (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)))
      (capObject hn hn' d w i) ≅
        capObject hn hn' d w i :=
    a ≪≫ ((kernelConvolution hn' hn hn d w).obj _).mapIso t ≪≫
      kernelShiftTwistRightIso hn' hn hn d w (-1) d _ _ ≪≫ (Y.shiftTwist (-1) d).mapIso z ≪≫
      (Y.shiftTwistAddIso (add_neg_cancel 1) (neg_add_cancel d)).app _ ≪≫
      Y.shiftTwistZeroIso.app _
  rw [← cancel_epi z.inv, comp_zero, ← cancel_mono α.hom, zero_comp]
  exact hom_shiftTwist_one_eq_zero _ _ _

end KernelCalculus.CautisKamnitzer

end
