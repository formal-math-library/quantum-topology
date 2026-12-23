/-
Tensor products of lists of morphisms.
-/
import Canon.Lemmas.Autonomous.ListTensor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor products of lists of morphisms

For two families `o o' : L → D` of objects of a monoidal category and a family of morphisms
`g x : o x ⟶ o' x`, `Autonomous.listMap g l` is the tensor product of the morphisms `g x` for `x`
in the list `l`, a morphism between the right-nested tensor products `Autonomous.listObj o l` and
`Autonomous.listObj o' l`.

## Main results

* `Autonomous.listMap_id`, `Autonomous.listMap_comp`: `listMap` is functorial in the family.
* `Autonomous.listMap_congr`: it only depends on the morphisms at the members of the list.
* `Autonomous.listMap_append`: it is compatible with the comparison `Autonomous.appIso` for a
  concatenation of lists.
* `Autonomous.listMap_update_add`, `Autonomous.listMap_update_smul`: in a monoidal preadditive
  (linear) category it is additive (linear) in the morphism at each member of a list without
  repetitions.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D]

section Functor

variable {o o' o'' : L → D}

/-- The tensor product of the morphisms `g x`, for `x` in a list. -/
def listMap (g : ∀ x, o x ⟶ o' x) : (l : List L) → (listObj o l ⟶ listObj o' l)
  | [] => 𝟙 (𝟙_ D)
  | x :: l => g x ⊗ₘ listMap g l

/-- The tensor product of an empty list of morphisms is the identity of the unit object. -/
@[simp] theorem listMap_nil (g : ∀ x, o x ⟶ o' x) : listMap g [] = 𝟙 (𝟙_ D) := rfl

/-- The recursion for `listMap`: the first morphism tensored with the product of the others. -/
@[simp] theorem listMap_cons (g : ∀ x, o x ⟶ o' x) (x : L) (l : List L) :
    listMap g (x :: l) = g x ⊗ₘ listMap g l := rfl

/-- The tensor product of identities is the identity. -/
@[simp] theorem listMap_id (l : List L) : listMap (fun x => 𝟙 (o x)) l = 𝟙 (listObj o l) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [listMap_cons, ih, id_tensorHom_id]

/-- The tensor product of composites is the composite of the tensor products. -/
theorem listMap_comp (g : ∀ x, o x ⟶ o' x) (h : ∀ x, o' x ⟶ o'' x) (l : List L) :
    listMap (fun x => g x ≫ h x) l = listMap g l ≫ listMap h l := by
  induction l with
  | nil => exact (Category.id_comp _).symm
  | cons x l ih => rw [listMap_cons, ih, listMap_cons, listMap_cons, tensorHom_comp_tensorHom]

/-- The tensor product over a list only depends on the morphisms at the members of the list. -/
theorem listMap_congr {g g' : ∀ x, o x ⟶ o' x} {l : List L} (h : ∀ x ∈ l, g x = g' x) :
    listMap g l = listMap g' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [listMap_cons, listMap_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- Changing the morphism at an element that is not in the list does not change the tensor
product over the list. -/
theorem listMap_update_of_notMem [DecidableEq L] (g : ∀ x, o x ⟶ o' x) {x : L} (a : o x ⟶ o' x)
    {l : List L} (hx : x ∉ l) : listMap (Function.update g x a) l = listMap g l :=
  listMap_congr fun y hy => Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) _ _

/-- The tensor product over a concatenation of two lists is the tensor product of the two
tensor products, through the comparison isomorphisms. -/
@[reassoc]
theorem listMap_append (g : ∀ x, o x ⟶ o' x) (l l' : List L) :
    listMap g (l ++ l') ≫ (appIso o' l l').hom =
      (appIso o l l').hom ≫ (listMap g l ⊗ₘ listMap g l') := by
  induction l with
  | nil =>
    simp only [List.nil_append, appIso_nil_hom, listMap_nil]
    rw [leftUnitor_inv_naturality, id_tensorHom]
  | cons x l ih =>
    simp only [List.cons_append, listMap_cons, appIso_cons_hom, Category.assoc]
    rw [← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ih, Category.comp_id,
      Category.id_comp]

/-- The tensor product of a list of morphisms commutes with the transport along an equality of
lists. -/
@[reassoc]
theorem castIso_hom_listMap (g : ∀ x, o x ⟶ o' x) {X Y : List L} (h : X = Y) :
    (castIso o h).hom ≫ listMap g Y = listMap g X ≫ (castIso o' h).hom := by
  subst h
  simp

end Functor

section Additive

variable [Preadditive D] [MonoidalPreadditive D] [DecidableEq L] {o o' : L → D}

/-- The tensor product over a list without repetitions is additive in the morphism at each
member of the list. -/
theorem listMap_update_add (g : ∀ x, o x ⟶ o' x) (x : L) (a b : o x ⟶ o' x) {l : List L}
    (hl : l.Nodup) (hx : x ∈ l) :
    listMap (Function.update g x (a + b)) l =
      listMap (Function.update g x a) l + listMap (Function.update g x b) l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    by_cases hxy : y = x
    · subst hxy
      simp only [listMap_cons, Function.update_self, listMap_update_of_notMem _ _ hl.1]
      exact MonoidalPreadditive.add_tensor _ _ _
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
      simp only [listMap_cons, Function.update_of_ne hxy, ih hl.2 hx']
      exact MonoidalPreadditive.tensor_add _ _ _

variable {k : Type*} [Semiring k] [Linear k D] [MonoidalLinear k D]

/-- The tensor product over a list without repetitions is homogeneous in the morphism at each
member of the list. -/
theorem listMap_update_smul (g : ∀ x, o x ⟶ o' x) (x : L) (c : k) (a : o x ⟶ o' x) {l : List L}
    (hl : l.Nodup) (hx : x ∈ l) :
    listMap (Function.update g x (c • a)) l = c • listMap (Function.update g x a) l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    by_cases hxy : y = x
    · subst hxy
      simp only [listMap_cons, Function.update_self, listMap_update_of_notMem _ _ hl.1]
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
      simp only [listMap_cons, Function.update_of_ne hxy, ih hl.2 hx']
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

end Additive

end Autonomous
