/-
Modules over the linear category with one arrow between two objects.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Constant
import Canon.Lemmas.StatementNotions.ChainPairing.Additive
import Canon.Lemmas.StatementNotions.ChainPairing.DegreeZero

/-!
# The linear category with one arrow

The linear category with two objects and one arrow from the first to the second is an A∞
`1`-category.  It has a right module that vanishes on the second object and a left module that
vanishes on the first.

## Main definitions

* `PLBlob.ArrowCategory.ind V p`: the unit object of `V` if `p` holds, and else zero.
* `PLBlob.ArrowCategory.mul p q r`: the multiplication of such objects.

## Main results

* `PLBlob.ArrowCategory.exists_modules`: the category and the two modules.
-/

open CategoryTheory MonoidalCategory Limits
open scoped ZeroObject

universe w v u

noncomputable section

namespace PLBlob.ArrowCategory

section Indicator

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasZeroObject V]

/-- The unit object if `p` holds, and else zero. -/
def ind (p : Prop) : V := open scoped Classical in if p then 𝟙_ V else 0

variable {V}

/-- It is the unit object if `p` holds. -/
def isoUnit {p : Prop} (h : p) : ind V p ≅ 𝟙_ V := eqToIso (if_pos h)

theorem isZero_ind {p : Prop} (h : ¬p) : IsZero (ind V p) := by
  rw [ind, if_neg h]
  exact isZero_zero V

variable [Preadditive V]

/-- The multiplication of unit objects. -/
def mul (p q r : Prop) : ind V p ⊗ ind V q ⟶ ind V r := open scoped Classical in
  if h : p ∧ q ∧ r then
    ((isoUnit h.1).hom ⊗ₘ (isoUnit h.2.1).hom) ≫ (λ_ _).hom ≫ (isoUnit h.2.2).inv
  else 0

theorem mul_eq {p q r : Prop} (hp : p) (hq : q) (hr : r) : mul (V := V) p q r =
    ((isoUnit hp).hom ⊗ₘ (isoUnit hq).hom) ≫ (λ_ _).hom ≫ (isoUnit hr).inv :=
  dif_pos ⟨hp, hq, hr⟩

theorem mul_eq_zero {p q r : Prop} (h : ¬r) : mul (V := V) p q r = 0 := dif_neg fun h' => h h'.2.2

theorem one_mul {p q : Prop} (h : p) :
    (λ_ _).inv ≫ (isoUnit h).inv ▷ ind V q ≫ mul p q q = 𝟙 _ := by
  by_cases hq : q
  · rw [mul_eq h hq hq, whiskerRight_comp_tensorHom_assoc, Iso.inv_hom_id]
    simp
  · exact (isZero_ind hq).eq_of_src _ _

theorem mul_one {p q : Prop} (h : p) :
    (ρ_ _).inv ≫ ind V q ◁ (isoUnit h).inv ≫ mul q p q = 𝟙 _ := by
  by_cases hq : q
  · rw [mul_eq hq h hq, whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
      unitors_equal, rightUnitor_naturality_assoc]
    simp
  · exact (isZero_ind hq).eq_of_src _ _

variable [MonoidalPreadditive V]

omit [HasZeroObject V] in
theorem isZero_tensor_left {X Y : V} (h : IsZero X) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← id_whiskerRight, h.eq_of_src (𝟙 X) 0]; simp)

omit [HasZeroObject V] in
theorem isZero_tensor_right {X Y : V} (h : IsZero Y) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2
    (by rw [← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 Y) 0]; simp)

/-- Multiplying three unit objects in either order gives the same result if both orders pass through
the unit object or neither does. -/
theorem mul_assoc {p q s a b t : Prop} (h : p → q → s → t → (a ↔ b)) :
    mul (V := V) p q a ▷ ind V s ≫ mul a s t =
      (α_ _ _ _).hom ≫ ind V p ◁ mul q s b ≫ mul p b t := by
  by_cases hp : p
  on_goal 2 => exact (isZero_tensor_left (isZero_tensor_left (isZero_ind hp))).eq_of_src _ _
  by_cases hq : q
  on_goal 2 => exact (isZero_tensor_left (isZero_tensor_right (isZero_ind hq))).eq_of_src _ _
  by_cases hs : s
  on_goal 2 => exact (isZero_tensor_right (isZero_ind hs)).eq_of_src _ _
  by_cases ht : t
  on_goal 2 => exact (isZero_ind ht).eq_of_tgt _ _
  by_cases ha : a
  · have hb := (h hp hq hs ht).1 ha
    have key {P Q R : V} (f : P ⟶ 𝟙_ V) (g : Q ⟶ 𝟙_ V) (k : R ⟶ 𝟙_ V) :
        (((f ⊗ₘ g) ≫ (λ_ _).hom) ⊗ₘ k) ≫ (λ_ _).hom =
          (α_ _ _ _).hom ≫ (f ⊗ₘ ((g ⊗ₘ k) ≫ (λ_ _).hom)) ≫ (λ_ _).hom := by
      monoidal
    rw [mul_eq hp hq ha, mul_eq ha hs ht, mul_eq hq hs hb, mul_eq hp hb ht]
    simp only [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, reassoc_of% key]
  · rw [mul_eq_zero ha, mul_eq_zero (mt (h hp hq hs ht).2 ha)]
    simp

end Indicator

variable (K : Type w) [CommRing K]

/-- These objects are concentrated in degree zero. -/
theorem isZero_ind_X (p : Prop) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((ind (ChainComplex (ModuleCat.{w} K) ℕ) p).X n) := by
  by_cases hp : p
  · exact (StatementNotions.ChainPairing.isZero_unit_X K hn).of_iso
      ((HomologicalComplex.eval _ _ n).mapIso (isoUnit hp))
  · exact (HomologicalComplex.eval _ _ n).map_isZero (isZero_ind hp)

/-- The category with one arrow, a right module on its first and a left module on its second
object. -/
theorem exists_modules : ∃ (A : AInfinityCategory fun x y : Bool =>
      (Functor.const OneBall).obj (ind (ChainComplex (ModuleCat.{w} K) ℕ) (x ≤ y)))
    (M : A.RightModule fun x => (Functor.const OneBall).obj (ind _ (x = false)))
    (N : A.LeftModule fun x => (Functor.const OneBall).obj (ind _ (x = true))),
    (A.comp = fun x y z _ _ _ _ _ => mul (x ≤ y) (y ≤ z) (x ≤ z)) ∧
      (M.act = fun x y _ _ _ _ _ => mul (x = false) (x ≤ y) (y = false)) ∧
        N.act = fun x y _ _ _ _ _ => mul (x ≤ y) (y = true) (x = true) := by
  have := StatementNotions.ChainPairing.monoidalPreadditive (R := K)
  obtain ⟨A, hA, hA'⟩ := AInfinityCategory.exists_const (K := K) (Obj := Bool)
    (hom := fun x y => ind _ (x ≤ y)) (comp := fun x y z => mul (x ≤ y) (y ≤ z) (x ≤ z))
    (one := fun x => (isoUnit le_rfl).inv)
    (fun x y z t => mul_assoc fun h h' h'' _ => iff_of_true (h.trans h') (h'.trans h''))
    (fun x y => one_mul le_rfl) fun x y => mul_one le_rfl
  obtain ⟨M, hM⟩ := AInfinityCategory.exists_rightModule_const hA hA'
    (P := fun x => ind _ (x = false)) (fun x y => mul (x = false) (x ≤ y) (y = false))
    (fun x y z => mul_assoc fun h h' h'' h₃ =>
      iff_of_true (Bool.eq_false_of_le_false (h''.trans_eq h₃)) (h'.trans h''))
    fun x => mul_one le_rfl
  obtain ⟨N, hN⟩ := AInfinityCategory.exists_leftModule_const hA hA'
    (P := fun x => ind _ (x = true)) (fun x y => mul (x ≤ y) (y = true) (x = true))
    (fun x y z => mul_assoc fun h h' h'' h₃ =>
      iff_of_true (h.trans h') (Bool.eq_true_of_true_le (h₃.symm.trans_le h)))
    fun x => one_mul le_rfl
  exact ⟨A, M, N, hA, hM, hN⟩

end PLBlob.ArrowCategory

end
