import Canon.LanglandsStatement.TotalPushforward

/-!
# Cup product on one component

A class whose product with one component of a de Rham class is non-zero takes the class to a
non-zero one in the sum of all degrees.

## Main results

* `LanglandsSatake.pointPushforwardCup_lof_ne_zero`: from a component to the total pushforward.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- The value of cup product in integer degrees. -/
theorem cupInDegree_apply_add {k : Type u} [Field k] [CharZero k]
    {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {a : ℕ}
    {O M : SheafOfModules.{u} (differentialOperatorSheaf Z)} (c : Ext O O a) {i j : ℤ}
    (h : i + a = j) (x : IntExt O M i) (l : { l : ℕ // (l : ℤ) = i }) (m : { m : ℕ // (m : ℤ) = j })
    (hm : m.1 = a + l.1) :
    cupInDegree Z (k := k) c i j h M x m = c.comp (x l) hm.symm := by
  obtain ⟨m, hmj⟩ := m
  dsimp only at hm
  subst hm
  rw [cupInDegree, LinearMap.pi_apply, dif_pos (Nat.le_add_right a l.1), LinearMap.comp_apply,
    LinearMap.proj_apply]
  obtain ⟨l, hl⟩ := l
  have key : ∀ (l' : ℕ) (hl' : (l' : ℤ) = i) (hal : a + l' = a + l), l' = l →
      c.precompOfLinear k M hal (x ⟨l', hl'⟩) = c.comp (x ⟨l, hl⟩) rfl := by
    rintro l' hl' hal rfl
    rfl
  exact key _ _ _ (Nat.add_sub_cancel_left a l)

section Abstract

variable {R : Type u} [CommRing R]

/-- A shifted sum of natural maps is non-zero at a class of one degree when its component there is. -/
theorem integerSumShift_lof_ne_zero {C : Type*} [Category C] {F : ℤ → C ⥤ ModuleCat.{u} R}
    (a : ℤ) (η : ∀ e, F e ⟶ F (e + a)) {M : C} {e : ℤ} (w : (F e).obj M)
    (h : ((η e).app M).hom w ≠ 0) :
    ((Functor.integerSumShift a η).app M).hom
      (DirectSum.lof R ℤ (fun e => ((F e).obj M : Type u)) e w) ≠ 0 := fun h0 => by
  exact h ((DirectSum.component.lof_self R (M := fun e => ((F e).obj M : Type u)) (e + a)
      _).symm.trans
    ((congrArg (DirectSum.component R ℤ (fun e => ((F e).obj M : Type u)) (e + a))
      ((Functor.integerSumShiftApp_lof a η M e w).symm.trans h0)).trans (map_zero _)))

end Abstract

/-- A class whose product with a component of `w` is non-zero does not kill `w`. -/
theorem pointPushforwardCup_lof_ne_zero {k : Type u} [Field k] [CharZero k]
    {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {a : ℕ}
    (c : Ext (structureModule Z) (structureModule Z) a)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} {e : ℤ}
    (w : (pointPushforward Z e).obj M) {n : ℕ} (m : { l : ℕ // (l : ℤ) = n + e })
    (h : (classOfDim Z c n).comp (w n m) (rfl : a + m.1 = a + m.1) ≠ 0) :
    ((pointPushforwardCup Z c).app M).hom
      (DirectSum.lof k ℤ (fun e => ((pointPushforward Z e).obj M : Type u)) e w) ≠ 0 := by
  have key : (fun n : ℕ => cupInDegree Z (classOfDim Z c n) (n + e) (n + (e + a)) (by omega) M
      (w n)) ≠ 0 := fun h0 => h <|
    (cupInDegree_apply_add (classOfDim Z c n) (by omega) (w n) m
      ⟨a + m.1, by have := m.2; omega⟩ rfl).symm.trans (congrFun (congrFun h0 n) _)
  exact integerSumShift_lof_ne_zero (F := pointPushforward Z) (a : ℤ) _ w key

end SatakePackage.LanglandsSatake

end
