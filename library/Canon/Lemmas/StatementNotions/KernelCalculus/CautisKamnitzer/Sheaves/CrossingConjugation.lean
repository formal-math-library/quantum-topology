/-
The third Reidemeister move for the kernels of two crossings.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingBraid
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingInverse

/-!
# Conjugation of one crossing by two

Let `T` and `Z` be the normalised twisted kernel and `O_Z` at one place, `T'` and `Z'` those at a
second one, each pair inverse.  If `T'` moves the cap at the first place to `Z` applied to the cap
at the second, up to a twist, and dually for the cups, then conjugation by `T * T'` fixes the
kernel of the identity and takes `Q{d}` at the first place to `Q{d}` at the second, so it takes `T`
to `T'`: this is the third Reidemeister move of Cautis and Kamnitzer, and that of `Z` and `Z'`
follows by taking inverses.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_conj_iso`
* `KernelCalculus.CautisKamnitzer.nonempty_braid_twisted_iso`,
  `KernelCalculus.CautisKamnitzer.nonempty_braid_crossing_iso` -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

section Objects

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The kernel of the identity of `Y_{n+2}`. -/
@[reducible] def diagonalObject : DerivedCategory (crossingProduct hn d w).Modules :=
  inDegreeZero hn d w (diagonalSheaf hn d w)

/-- The normalised twisted kernel at `i`, in degree zero. -/
@[reducible]
def twistedObject (i : Fin (n + 1)) : DerivedCategory (crossingProduct hn d w).Modules :=
  inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)

/-- The kernel `O_Z` at `i`, in degree zero. -/
@[reducible]
def crossingObject (i : Fin (n + 1)) : DerivedCategory (crossingProduct hn d w).Modules :=
  inDegreeZero hn d w (crossingSheaf d w hn i)

end Objects

variable {N n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {d : ℤ} {w : Fin 2 → ℤ}

variable
  (assoc : ∀ {a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {he : e ≤ N}
    (K : DerivedCategory ((chartDiagram hc d w).prod (chartDiagram he d w)).Modules)
    (L : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (M : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules),
      Nonempty (kernelComp (kernelComp K L) M ≅ kernelComp K (kernelComp L M)))

section Invertible

variable {A A' X X' Y Y' : DerivedCategory (crossingProduct hn d w).Modules}

include assoc in
/-- Conjugates multiply. -/
theorem nonempty_conj_conv_conj (hA : Nonempty (kernelComp A' A ≅ diagonalObject hn d w))
    (one : Nonempty (kernelComp (diagonalObject hn d w) X' ≅ X')) :
    Nonempty (kernelComp (kernelComp A (kernelComp X A')) (kernelComp A (kernelComp X' A')) ≅
        kernelComp A (kernelComp (kernelComp X X') A')) :=
  ⟨(assoc A _ _).some ≪≫ ((kernelConvolution hn hn hn d w).obj A).mapIso ((assoc X A' _).some ≪≫
    ((kernelConvolution hn hn hn d w).obj X).mapIso ((assoc A' A _).some.symm ≪≫
      ((kernelConvolution hn hn hn d w).mapIso hA.some).app _ ≪≫ (assoc _ X' A').some.symm ≪≫
      ((kernelConvolution hn hn hn d w).mapIso one.some).app _) ≪≫ (assoc X X' A').some.symm)⟩

include assoc in
/-- A composite of invertible kernels is invertible. -/
theorem nonempty_comp_conv_comp (h : Nonempty (kernelComp X Y ≅ diagonalObject hn d w))
    (h' : Nonempty (kernelComp X' Y' ≅ diagonalObject hn d w))
    (one : Nonempty (kernelComp (diagonalObject hn d w) Y ≅ Y)) :
    Nonempty (kernelComp (kernelComp X X') (kernelComp Y' Y) ≅ diagonalObject hn d w) :=
  ⟨(assoc _ _ _).some ≪≫ ((kernelConvolution hn hn hn d w).obj _).mapIso
    ((assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso h'.some).app _ ≪≫
      one.some) ≪≫ h.some⟩

include assoc in
/-- A kernel with a left inverse kills no object fixed by the identity. -/
theorem isZero_of_isZero_conv {a : ℕ} {ha : a ≤ N}
    (hY : Nonempty (kernelComp Y X ≅ diagonalObject hn d w))
    {K : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hn d w)).Modules}
    (one : Nonempty (kernelComp (diagonalObject hn d w) K ≅ K)) (h : IsZero (kernelComp X K)) :
        IsZero K :=
  (((kernelConvolution ha hn hn d w).obj Y).map_isZero h).of_iso
    (one.some.symm ≪≫ ((kernelConvolution ha hn hn d w).mapIso hY.some.symm).app K ≪≫
      (assoc Y X K).some)

include assoc in
/-- A left inverse of a kernel is any right inverse. -/
theorem nonempty_iso_of_inverses (h : Nonempty (kernelComp Y X ≅ diagonalObject hn d w))
    (h' : Nonempty (kernelComp X A ≅ diagonalObject hn d w))
    (one : Nonempty (kernelComp Y (diagonalObject hn d w) ≅ Y))
    (one' : Nonempty (kernelComp (diagonalObject hn d w) A ≅ A)) : Nonempty (Y ≅ A) :=
  ⟨one.some.symm ≪≫ ((kernelConvolution hn hn hn d w).obj Y).mapIso h'.some.symm ≪≫
    (assoc Y X A).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso h.some).app A ≪≫
    one'.some⟩

end Invertible

/-- `Q{d}` as a twist of `Q`. -/
def shiftTwistZeroNormalisedIso (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1)) :
    ((crossingProduct hn d w).shiftTwist 0 d).obj
        (inDegreeZero hn d w (capComponentSheaf hn d w i)) ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w i) :=
  shiftTwistZeroSingleIso (crossingProduct hn d w) (capComponentSheaf hn d w i)
    (M' := normalisedCapComponent hn d w i)
    (A := inDegreeZero hn d w (capComponentSheaf hn d w i))
    (B := inDegreeZero hn d w (normalisedCapComponent hn d w i)) d rfl rfl rfl

/-- `Q{d}` is not zero. -/
theorem not_isZero_normalisedCapComponent (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
    (i : Fin (n + 1)) : ¬ IsZero (inDegreeZero hn d w (normalisedCapComponent hn d w i)) :=
  fun h => not_isZero_single_capComponentSheaf hn d w i (isZero_of_isZero_shiftTwist (s := 0)
    (m := d) (h.of_iso (shiftTwistZeroNormalisedIso hn d w i)))

/-- `Q{d}` as a twist of the composite of the cap and the cup. -/
def normalisedCapComponentIso {i : Fin (n + 1)} {e : ℤ}
    (q : kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i) ≅
      (shiftTwist _ 0 e).obj (inDegreeZero hn d w (capComponentSheaf hn d w i))) :
    inDegreeZero hn d w (normalisedCapComponent hn d w i) ≅
      (shiftTwist _ 0 (d - e)).obj (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i)) :=
  (shiftTwistZeroNormalisedIso hn d w i).symm ≪≫
    (((crossingProduct hn d w).shiftTwistAddIso (add_zero 0)
      (show e + (d - e) = d by ring)).app _).symm ≪≫
    (shiftTwist _ 0 (d - e)).mapIso q.symm

variable {i i' : Fin (n + 1)} {e f : ℤ}
  (hQ : ∀ j, Nonempty (kernelComp (capObject hn hn' d w j) (cupObject hn hn' d w j) ≅
    (shiftTwist _ 0 e).obj (inDegreeZero hn d w (capComponentSheaf hn d w j))))
  (inv : ∀ j, Nonempty (kernelComp (twistedObject hn d w j) (crossingObject hn d w j) ≅
      diagonalObject hn d w))
  (inv' : ∀ j, Nonempty (kernelComp (crossingObject hn d w j) (twistedObject hn d w j) ≅
      diagonalObject hn d w))
  (oneT : ∀ j, Nonempty (kernelComp (diagonalObject hn d w) (twistedObject hn d w j) ≅
      twistedObject hn d w j))
  (oneZ : ∀ j, Nonempty (kernelComp (diagonalObject hn d w) (crossingObject hn d w j) ≅
      crossingObject hn d w j))
  (oneC : ∀ j, Nonempty (kernelComp (diagonalObject hn d w) (capObject hn hn' d w j) ≅ capObject hn
      hn' d w j))
  (oneΔ : Nonempty (kernelComp (diagonalObject hn d w) (diagonalObject hn d w) ≅ diagonalObject hn
      d w))
  (Tone : ∀ j, Nonempty (kernelComp (twistedObject hn d w j) (diagonalObject hn d w) ≅
      twistedObject hn d w j))
  (Uone : ∀ j, Nonempty (kernelComp (cupObject hn hn' d w j) (diagonalObject hn d w) ≅ cupObject hn
      hn' d w j))
  (hP : Nonempty (kernelComp (twistedObject hn d w i') (capObject hn hn' d w i) ≅
    (shiftTwist _ 0 f).obj (kernelComp (crossingObject hn d w i) (capObject hn hn' d w i'))))
  (hP' : Nonempty (kernelComp (cupObject hn hn' d w i) (crossingObject hn d w i') ≅
    (shiftTwist _ 0 (-f)).obj (kernelComp (cupObject hn hn' d w i') (twistedObject hn d w i))))

include assoc oneC hQ in
/-- The identity fixes `Q{d}`. -/
theorem nonempty_diagonal_conv_capComponent (j : Fin (n + 1)) :
    Nonempty (kernelComp (diagonalObject hn d w)
        (inDegreeZero hn d w (normalisedCapComponent hn d w j)) ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w j)) :=
  ⟨((kernelConvolution hn hn hn d w).obj _).mapIso (normalisedCapComponentIso (hQ j).some) ≪≫
    kernelShiftTwistRightIso hn hn hn d w 0 (d - e) _ _ ≪≫
    (shiftTwist _ 0 (d - e)).mapIso ((assoc _ _ _).some.symm ≪≫
      ((kernelConvolution hn hn' hn d w).mapIso (oneC j).some).app _) ≪≫
    (normalisedCapComponentIso (hQ j).some).symm⟩

include assoc inv oneC hP in
/-- The first conjugating kernel moves the cap. -/
theorem nonempty_pair_conv_cap :
    Nonempty (kernelComp (kernelComp (twistedObject hn d w i) (twistedObject hn d w i'))
        (capObject hn hn' d w i) ≅
      (shiftTwist _ 0 f).obj (capObject hn hn' d w i')) :=
  ⟨(assoc _ _ _).some ≪≫ ((kernelConvolution hn' hn hn d w).obj _).mapIso hP.some ≪≫
    kernelShiftTwistRightIso hn' hn hn d w 0 f _ _ ≪≫
    (shiftTwist _ 0 f).mapIso ((assoc _ _ _).some.symm ≪≫
      ((kernelConvolution hn' hn hn d w).mapIso (inv i).some).app _ ≪≫ (oneC i').some)⟩

include assoc inv Uone hP' in
/-- The second conjugating kernel moves the cup. -/
theorem nonempty_cup_conv_pair :
    Nonempty (kernelComp (cupObject hn hn' d w i)
        (kernelComp (crossingObject hn d w i') (crossingObject hn d w i)) ≅
      (shiftTwist _ 0 (-f)).obj (cupObject hn hn' d w i')) :=
  ⟨(assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn' d w).mapIso hP'.some).app _ ≪≫
    kernelShiftTwistLeftIso hn hn hn' d w 0 (-f) _ _ ≪≫
    (shiftTwist _ 0 (-f)).mapIso ((assoc _ _ _).some ≪≫
      ((kernelConvolution hn hn hn' d w).obj _).mapIso (inv i).some ≪≫ (Uone i').some)⟩

include assoc hQ inv oneC Uone hP hP' in
/-- **Conjugation takes `Q{d}` at one place to `Q{d}` at the other.** -/
theorem nonempty_conj_capComponent_iso :
    Nonempty (kernelComp (kernelComp (twistedObject hn d w i) (twistedObject hn d w i'))
      (kernelComp (inDegreeZero hn d w (normalisedCapComponent hn d w i))
      (kernelComp (crossingObject hn d w i') (crossingObject hn d w i))) ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w i')) := by
  obtain ⟨c⟩ := nonempty_pair_conv_cap assoc inv oneC hP
  obtain ⟨u⟩ := nonempty_cup_conv_pair assoc inv Uone hP'
  let X := crossingProduct hn d w
  exact ⟨((kernelConvolution hn hn hn d w).obj _).mapIso
      (((kernelConvolution hn hn hn d w).mapIso
          (normalisedCapComponentIso (hQ i).some)).app _ ≪≫
        kernelShiftTwistLeftIso hn hn hn d w 0 (d - e) _ _ ≪≫
        (X.shiftTwist 0 (d - e)).mapIso ((assoc _ _ _).some ≪≫
          ((kernelConvolution hn hn' hn d w).obj _).mapIso u ≪≫
          kernelShiftTwistRightIso hn hn' hn d w 0 (-f) _ _)) ≪≫
    kernelShiftTwistRightIso hn hn hn d w 0 (d - e) _ _ ≪≫
    (X.shiftTwist 0 (d - e)).mapIso (kernelShiftTwistRightIso hn hn hn d w 0 (-f) _ _ ≪≫
      (X.shiftTwist 0 (-f)).mapIso ((assoc _ _ _).some.symm ≪≫
        ((kernelConvolution hn hn' hn d w).mapIso c).app _ ≪≫
        kernelShiftTwistLeftIso hn hn' hn d w 0 f _ _) ≪≫
      (X.shiftTwistAddIso (add_zero 0) (add_neg_cancel f)).app _ ≪≫
      X.shiftTwistZeroIso.app _) ≪≫ (normalisedCapComponentIso (hQ i').some).symm⟩

include assoc hQ inv inv' oneT oneZ oneC oneΔ Uone hP hP' in
/-- **Conjugation by `T * T'` takes `T` to `T'`.** -/
theorem nonempty_conj_iso :
    Nonempty (kernelComp (kernelComp (twistedObject hn d w i) (twistedObject hn d w i'))
      (kernelComp (twistedObject hn d w i) (kernelComp (crossingObject hn d w i')
          (crossingObject hn d w i))) ≅
      twistedObject hn d w i') := by
  let := wordOrder (n + 2)
  let A := kernelComp (twistedObject hn d w i) (twistedObject hn d w i')
  let A' := kernelComp (crossingObject hn d w i') (crossingObject hn d w i)
  have hA := nonempty_comp_conv_comp assoc (inv i) (inv i') (oneZ i)
  have hA' := nonempty_comp_conv_comp assoc (inv' i') (inv' i) (oneT i')
  have oneA' : Nonempty (kernelComp (diagonalObject hn d w) A' ≅ A') :=
    ⟨(assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso (oneZ i').some).app _⟩
  have conj {X X' : DerivedCategory (crossingProduct hn d w).Modules}
      (one : Nonempty (kernelComp (diagonalObject hn d w) X' ≅ X'))
      (h : Nonempty (kernelComp X X' ≅ diagonalObject hn d w)) :
      Nonempty (kernelComp (kernelComp A (kernelComp X A')) (kernelComp A (kernelComp X' A')) ≅
          diagonalObject hn d w) :=
    ⟨(nonempty_conj_conv_conj assoc hA' one).some ≪≫
      ((kernelConvolution hn hn hn d w).obj A).mapIso
        (((kernelConvolution hn hn hn d w).mapIso h.some).app A' ≪≫ oneA'.some) ≪≫ hA.some⟩
  have hΔ : ¬ IsZero (diagonalObject hn d w) := fun h => not_isZero_capObject (hQ i)
    ((((kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i)).map_isZero h).of_iso
      (oneC i).some.symm)
  have hQd := not_isZero_normalisedCapComponent hn d w
  exact nonempty_obj_normalisedTwistedCrossing_iso hn d w i i'
    ((kernelConvolution hn hn hn d w).flip.obj A' ⋙ (kernelConvolution hn hn hn d w).obj A)
    ((kernelConvolution hn hn hn d w).obj (kernelComp A (kernelComp (crossingObject hn d w i) A')))
    ((kernelConvolution hn hn hn d w).obj (crossingObject hn d w i'))
    (((kernelConvolution hn hn hn d w).obj A).mapIso oneA'.some ≪≫ hA.some)
    (nonempty_conj_capComponent_iso assoc hQ inv oneC Uone hP hP').some
    (conj (oneT i) (inv' i)).some (inv' i').some
    (fun h => hΔ (isZero_of_isZero_conv assoc (conj (oneZ i) (inv i)) oneΔ h))
    (fun h => hΔ (isZero_of_isZero_conv assoc (inv i') oneΔ h))
    (fun h => hQd i' (isZero_of_isZero_conv assoc (conj (oneZ i) (inv i))
      (nonempty_diagonal_conv_capComponent assoc hQ oneC i') h))
    (fun h => hQd i' (isZero_of_isZero_conv assoc (inv i')
      (nonempty_diagonal_conv_capComponent assoc hQ oneC i') h))

include assoc hQ inv inv' oneT oneZ oneC oneΔ Tone Uone hP hP' in
/-- **The third Reidemeister move for the twisted kernels.** -/
theorem nonempty_braid_twisted_iso :
    Nonempty (kernelComp (kernelComp (twistedObject hn d w i) (twistedObject hn d w i'))
        (twistedObject hn d w i) ≅
      kernelComp (kernelComp (twistedObject hn d w i') (twistedObject hn d w i)) (twistedObject hn
          d w i')) := by
  obtain ⟨c⟩ := nonempty_conj_iso assoc hQ inv inv' oneT oneZ oneC oneΔ Uone hP hP'
  obtain ⟨a⟩ := nonempty_comp_conv_comp assoc (inv' i') (inv' i) (oneT i')
  exact ⟨((kernelConvolution hn hn hn d w).obj _).mapIso ((Tone i).some.symm ≪≫
      ((kernelConvolution hn hn hn d w).obj _).mapIso a.symm ≪≫ (assoc _ _ _).some.symm) ≪≫
    (assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso c).app _ ≪≫
    (assoc _ _ _).some.symm⟩

include assoc hQ inv inv' oneT oneZ oneC oneΔ Tone Uone hP hP' in
/-- **The third Reidemeister move for the kernels `O_Z`**, the inverses of the twisted ones. -/
theorem nonempty_braid_crossing_iso
    (Zone : ∀ j, Nonempty (kernelComp (crossingObject hn d w j) (diagonalObject hn d w) ≅
      crossingObject hn d w j)) :
    Nonempty (kernelComp (kernelComp (crossingObject hn d w i) (crossingObject hn d w i'))
        (crossingObject hn d w i) ≅
      kernelComp (kernelComp (crossingObject hn d w i') (crossingObject hn d w i)) (crossingObject
          hn d w i')) := by
  obtain ⟨b⟩ := nonempty_braid_twisted_iso assoc hQ inv inv' oneT oneZ oneC oneΔ Tone Uone hP hP'
  -- a left inverse of one side of the twisted move and a right inverse of the other
  have hl := nonempty_comp_conv_comp assoc
    (nonempty_comp_conv_comp assoc (inv' i) (inv' i') (oneT i)) (inv' i)
    ⟨(assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso (oneT i').some).app _⟩
  have hr := nonempty_comp_conv_comp assoc
    (nonempty_comp_conv_comp assoc (inv i') (inv i) (oneZ i')) (inv i')
    ⟨(assoc _ _ _).some.symm ≪≫ ((kernelConvolution hn hn hn d w).mapIso (oneZ i).some).app _⟩
  exact ⟨(nonempty_iso_of_inverses assoc
    ⟨((kernelConvolution hn hn hn d w).obj _).mapIso (assoc _ _ _).some ≪≫ hl.some⟩
    ⟨((kernelConvolution hn hn hn d w).mapIso b).app _ ≪≫ hr.some⟩
    ⟨(assoc _ _ _).some ≪≫ ((kernelConvolution hn hn hn d w).obj _).mapIso (Zone i).some⟩
    ⟨(assoc _ _ _).some.symm ≪≫
      ((kernelConvolution hn hn hn d w).mapIso (oneZ i').some).app _⟩).some ≪≫
    (assoc _ _ _).some.symm⟩

end KernelCalculus.CautisKamnitzer

end
