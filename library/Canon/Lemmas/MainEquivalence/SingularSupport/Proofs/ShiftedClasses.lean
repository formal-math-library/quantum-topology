import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.BaseChangeSuspensions
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Classes of maps of modules as shifted maps

A class of maps of degree `-n` between semifree modules is a map of degree `n` between their objects
in the triangulated category of modules, and every such map comes from one class. This respects
composition and base change.

## Main definition and results

* `DerivedGeometry.shiftedClass`: the shifted map of a class.
* `DerivedGeometry.shiftedClass_bijective`, `DerivedGeometry.shiftedClass_homComp`.
* `DerivedGeometry.map_shiftedClass`: base change.
-/

universe u

open CategoryTheory InfinityCat InfinityFoundations
open SatakeTheory (StableHomotopy)

noncomputable section

namespace DerivedGeometry

open SemifreeModule DGModule

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q T : SemifreeModule R.1.obj}

/-- The shift of modules, as a map of degree one. -/
abbrev suspensionHom (P : SemifreeModule R.1.obj) :
    ShiftedHom (stableObject (P.shift 1)) (stableObject P) (1 : ℤ) :=
  shiftConnecting P

/-- The shifted map of a class of maps of modules. -/
def shiftedClass (n : ℕ) {Q : SemifreeModule R.1.obj}
    (z : homHomology P.toDGModule Q.toDGModule (-n)) :
    ShiftedHom (stableObject P) (stableObject Q) (n : ℤ) :=
  match n with
  | 0 => ShiftedHom.mk₀ _ rfl (stableClass z)
  | n + 1 => (shiftedClass n (homComp (by simp) (shiftClass Q) z)).comp (suspensionHom Q)
      (by simp [add_comm])

/-- The shifted map of a class of degree zero. -/
theorem shiftedClass_zero (z : homHomology P.toDGModule Q.toDGModule (-(0 : ℕ))) :
    shiftedClass 0 z = ShiftedHom.mk₀ _ rfl (stableClass z) :=
  rfl

/-- The shifted map of a class, by that of its suspension. -/
theorem shiftedClass_succ {n : ℕ} (z : homHomology P.toDGModule Q.toDGModule (-(n + 1 : ℕ)))
    (h : -((n + 1 : ℕ) : ℤ) + 1 = -n) (h' : (1 : ℤ) + n = (n + 1 : ℕ)) :
    shiftedClass (n + 1) z =
      (shiftedClass n (homComp h (shiftClass Q) z)).comp (suspensionHom Q) h' :=
  rfl

omit [CharZero k] in
/-- The class of a map, shifted by one. -/
theorem exists_shift_class (g : homHomology P.toDGModule Q.toDGModule 0) :
    ∃ g' : homHomology (P.shift 1).toDGModule (Q.shift 1).toDGModule 0,
      homComp (add_zero 1) g' (shiftClass P) = homComp (zero_add 1) (shiftClass Q) g := by
  obtain ⟨t, ht, -⟩ := exists_shiftClass_inverse P
  refine ⟨homComp (neg_add_cancel 1) (homComp (zero_add 1) (shiftClass Q) g) t, ?_⟩
  refine (homComp_assoc (add_neg_cancel 1) (neg_add_cancel 1) (zero_add 1) (add_zero 1)
    _ t _).symm.trans ?_
  rw [ht]
  exact DG.homComp_homId_right _

/-- Shifted maps respect maps of degree zero on the target. -/
theorem shiftedClass_homComp_zero (n : ℕ) {Q T : SemifreeModule R.1.obj}
    (g : homHomology Q.toDGModule T.toDGModule 0) (z : homHomology P.toDGModule Q.toDGModule (-n)) :
    shiftedClass n (homComp (add_zero _) g z) =
      (shiftedClass n z).comp (ShiftedHom.mk₀ (0 : ℤ) rfl (stableClass g)) (zero_add _) := by
  induction n generalizing Q T with
  | zero =>
    exact (congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) (stableClass_homComp g z)).trans
      (ShiftedHom.mk₀_comp_mk₀ (stableClass z) (stableClass g) (zero_add _) rfl rfl).symm
  | succ n ih =>
    obtain ⟨g', hg'⟩ := exists_shift_class g
    have h₁ : -((n + 1 : ℕ) : ℤ) + 1 = -n := by simp
    have h₂ : (1 : ℤ) + n = (n + 1 : ℕ) := by simp [add_comm]
    have h₃ : homComp h₁ (shiftClass T) (homComp (add_zero _) g z) =
        homComp (add_zero _) g' (homComp h₁ (shiftClass Q) z) := by
      refine (homComp_assoc (add_zero _) (zero_add 1) h₁ h₁ _ g z).trans ?_
      rw [← hg']
      exact (homComp_assoc h₁ (add_zero 1) (add_zero _) h₁ g' _ z).symm
    rw [shiftedClass_succ _ h₁ h₂, shiftedClass_succ _ h₁ h₂, h₃, ih]
    refine (ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero _) (by simp [add_comm])).trans ?_
    refine Eq.trans ?_ (ShiftedHom.comp_assoc _ _ _ h₂ (zero_add _) (by simp [add_comm])).symm
    refine congrArg (fun w => ShiftedHom.comp _ w h₂) ?_
    exact (ShiftedHom.mk₀_comp _ _ _ _).trans ((stableClass_comp_shiftConnecting Q g g' hg').trans
      (ShiftedHom.comp_mk₀ _ _ _ _).symm)

/-- **Shifted maps respect composition.** -/
theorem shiftedClass_homComp {n m l : ℕ} (hl : n + m = l)
    (g : homHomology Q.toDGModule T.toDGModule (-m))
    (f : homHomology P.toDGModule Q.toDGModule (-n)) (h : -(n : ℤ) + -m = -l)
    (h' : (m : ℤ) + n = l) :
    shiftedClass l (homComp h g f) = (shiftedClass n f).comp (shiftedClass m g) h' := by
  subst hl
  induction m generalizing T with
  | zero => exact shiftedClass_homComp_zero n g f
  | succ m ih =>
    have h₁ : -((m + 1 : ℕ) : ℤ) + 1 = -m := by simp
    have h₂ : (1 : ℤ) + m = (m + 1 : ℕ) := by simp [add_comm]
    have h₃ : -((n + m + 1 : ℕ) : ℤ) + 1 = -(n + m : ℕ) := by simp
    have h₄ : (1 : ℤ) + (n + m : ℕ) = (n + m + 1 : ℕ) := by simp [add_comm]
    have h₅ : -(n : ℤ) + -m = -(n + m : ℕ) := by simp [add_comm]
    have h₆ : (m : ℤ) + n = (n + m : ℕ) := by simp [add_comm]
    refine (shiftedClass_succ (homComp h g f) h₃ h₄).trans ?_
    rw [shiftedClass_succ g h₁ h₂, homComp_assoc h h₁ h₃ h₅]
    refine (congrArg (fun w => ShiftedHom.comp w (suspensionHom T) h₄) (ih _ h₅ h₆)).trans ?_
    exact ShiftedHom.comp_assoc _ _ _ h₆ h₂ (by omega)

/-- Composition with an isomorphism of shifted objects is bijective. -/
theorem bijective_comp_shiftedHom {C : Type*} [Category* C] [HasShift C ℤ] {X Y Z : C} {a b c : ℤ}
    (g : ShiftedHom Y Z b) [IsIso g] (h : b + a = c) :
    Function.Bijective fun f : ShiftedHom X Y a => f.comp g h :=
  (Iso.homToEquiv (asIso (g⟦a⟧' ≫ (shiftFunctorAdd' C b a c h).inv.app Z))).bijective

/-- **Every shifted map between modules has one class.** -/
theorem shiftedClass_bijective (n : ℕ) : Function.Bijective (shiftedClass (P := P) (Q := Q) n) := by
  induction n generalizing Q with
  | zero => exact (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective.comp stableClass_bijective
  | succ n ih =>
    obtain ⟨t, h₁, h₂⟩ := exists_shiftClass_inverse Q
    exact (bijective_comp_shiftedHom (suspensionHom Q) _).comp
      (ih.comp (homComp_bijective_of_inverse h₁ h₂ _))

/-- The map of the zero class. -/
theorem stableClass_zero : stableClass (0 : homHomology P.toDGModule Q.toDGModule 0) = 0 :=
  @hoClass_zero k _ _ R P Q
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_moduleCategory R))))

/-- The shifted map of the zero class. -/
theorem shiftedClass_zero_right (n : ℕ) : shiftedClass (P := P) (Q := Q) n 0 = 0 := by
  induction n generalizing Q with
  | zero =>
    exact (congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) stableClass_zero).trans
      (ShiftedHom.mk₀_zero _ _ _ _)
  | succ n ih =>
    have h₁ : -((n + 1 : ℕ) : ℤ) + 1 = -n := by simp
    have h₂ : (1 : ℤ) + n = (n + 1 : ℕ) := by simp [add_comm]
    rw [shiftedClass_succ _ h₁ h₂, map_zero, ih, ShiftedHom.zero_comp]

/-- A class vanishes if its shifted map does. -/
theorem shiftedClass_eq_zero_iff {n : ℕ} {z : homHomology P.toDGModule Q.toDGModule (-n)} :
    shiftedClass n z = 0 ↔ z = 0 :=
  ⟨fun h => (shiftedClass_bijective n).1 (h.trans (shiftedClass_zero_right n).symm),
    fun h => h ▸ shiftedClass_zero_right n⟩

section BaseChange

variable (φ : R.1 ⟶ S.1)

omit [CharZero k] in
/-- The base change of a shift is the shift of the base change. -/
theorem exists_baseChange_shift_class (M : SemifreeModule R.1.obj) :
    ∃ d : homHomology ((M.shift 1).baseChange φ.hom).toDGModule
        ((M.baseChange φ.hom).shift 1).toDGModule 0,
      homComp (add_zero 1) d (baseChangeHomHomology φ M (M.shift 1) 1 (shiftClass M)) =
        shiftClass (M.baseChange φ.hom) := by
  obtain ⟨t, ht, -⟩ := exists_shiftClass_inverse M
  refine ⟨homComp (neg_add_cancel 1) (shiftClass _) (baseChangeHomHomology φ _ _ _ t), ?_⟩
  refine (homComp_assoc (add_neg_cancel 1) (neg_add_cancel 1) (zero_add 1) (add_zero 1)
    _ _ _).symm.trans ?_
  rw [← baseChangeHomHomology_homComp, ht, baseChangeHomHomology_homId]
  exact DG.homComp_homId_right _

/-- **Base change of shifted maps is base change of classes.** -/
theorem map_shiftedClass (n : ℕ) (z : homHomology P.toDGModule Q.toDGModule (-n)) :
    ((shiftedClass n z).map (stableModuleBaseChange φ)).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl (stableBaseChange φ Q).hom) (zero_add _) =
      (ShiftedHom.mk₀ (0 : ℤ) rfl (stableBaseChange φ P).hom).comp
        (shiftedClass n (baseChangeHomHomology φ P Q (-n) z)) (add_zero _) := by
  induction n generalizing Q with
  | zero =>
    refine (congrArg (fun w => ShiftedHom.comp w _ _) (ShiftedHom.map_mk₀ _ _ _ _)).trans ?_
    refine (ShiftedHom.mk₀_comp_mk₀ _ _ (zero_add _) rfl rfl).trans (Eq.trans ?_
      (ShiftedHom.mk₀_comp_mk₀ _ _ (zero_add _) rfl rfl).symm)
    exact congrArg (ShiftedHom.mk₀ (0 : ℤ) rfl) (map_stableClass φ z)
  | succ n ih =>
    have h₁ : -((n + 1 : ℕ) : ℤ) + 1 = -n := by simp
    have h₂ : (1 : ℤ) + n = (n + 1 : ℕ) := by simp [add_comm]
    obtain ⟨d, hd⟩ := exists_baseChange_shift_class φ Q
    have hσ : ((suspensionHom Q).map (stableModuleBaseChange φ)).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl (stableBaseChange φ Q).hom) (zero_add 1) =
          (ShiftedHom.mk₀ (0 : ℤ) rfl (stableBaseChange φ (Q.shift 1)).hom).comp
            ((ShiftedHom.mk₀ (0 : ℤ) rfl (stableClass d)).comp (suspensionHom (Q.baseChange φ.hom))
              (add_zero 1)) (add_zero 1) := by
      rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp]
      exact (Category.assoc _ _ _).trans (map_shiftConnecting φ Q hd)
    have hz : homComp (add_zero _) d (baseChangeHomHomology φ P (Q.shift 1) (-n)
        (homComp h₁ (shiftClass Q) z)) = homComp h₁ (shiftClass (Q.baseChange φ.hom))
          (baseChangeHomHomology φ P Q (-(n + 1 : ℕ)) z) := by
      rw [baseChangeHomHomology_homComp, ← hd]
      exact homComp_assoc h₁ (add_zero 1) (add_zero _) h₁ d _ _
    rw [shiftedClass_succ z h₁ h₂, ShiftedHom.map_comp]
    refine (ShiftedHom.comp_assoc _ _ _ h₂ (zero_add 1) (by omega)).trans ?_
    rw [hσ]
    refine (ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero 1) (by omega)).symm.trans ?_
    rw [ih]
    refine (ShiftedHom.comp_assoc _ _ _ (add_zero _) h₂ (by omega)).trans ?_
    refine congrArg (fun w => ShiftedHom.comp _ w _) ?_
    rw [shiftedClass_succ _ h₁ h₂, ← hz, shiftedClass_homComp_zero]
    exact (ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero 1) (by omega)).symm

end BaseChange

end DerivedGeometry

end
