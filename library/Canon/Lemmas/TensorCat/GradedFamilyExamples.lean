/-
Families of classes of objects indexed by a group: the standard examples.
-/
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Group.Basic

/-!
# Examples of group-indexed families of classes of objects

This file checks, in Mathlib's terms alone, the conditions that make a family
`P : G → ObjectProperty C` a decomposition of a monoidal preadditive category compatible
with the tensor product, on two families:

* `TensorCat.GradedFamily.trivialFamily G C`: every object in degree `1`, only the zero
  objects in the other degrees;
* `TensorCat.GradedFamily.pointedFamily k G`: on the skeletal pointed category
  `PointedSkel k G` of a group `G`, the object with label `g` in degree `g`.

It also holds the two one-step decompositions used with them: an object is the direct sum
of the one-member family consisting of itself, and a zero object is the direct sum of the
empty family.
-/

namespace TensorCat

namespace GradedFamily

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Decomposition

variable {G : Type w} {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object of a class `P g` is the direct sum of a one-member family of objects of the
classes. -/
theorem exists_decomposition_of_mem (P : G → ObjectProperty C) {g : G} {X : C} (hX : P g X) :
    ∃ (n : ℕ) (d : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (d i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  let b : Bicone (fun _ : Fin 1 => X) :=
    { pt := X
      π := fun _ => 𝟙 X
      ι := fun _ => 𝟙 X
      ι_π := fun i j => by
        have : i = j := Subsingleton.elim _ _
        subst this
        simp }
  exact ⟨1, fun _ => g, fun _ => X, b, fun _ => hX, ⟨isBilimitOfTotal b (by simp [b])⟩,
    ⟨Iso.refl _⟩⟩

/-- A zero object is the direct sum of the empty family, whatever the classes are. -/
theorem exists_decomposition_of_isZero (P : G → ObjectProperty C) {X : C} (hX : IsZero X) :
    ∃ (n : ℕ) (d : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (d i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  let b : Bicone (fun i : Fin 0 => (i.elim0 : C)) :=
    { pt := X
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 }
  exact ⟨0, fun i => i.elim0, fun i => i.elim0, b, fun i => i.elim0,
    ⟨isBilimitOfTotal b (by simpa using (hX.eq_of_src _ _))⟩, ⟨Iso.refl _⟩⟩

/-- A direct sum of finitely many zero objects is a zero object. -/
theorem isZero_pt_of_isBilimit {n : ℕ} {Y : Fin n → C} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, IsZero (Y i)) : IsZero b.pt := by
  rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(hY i).eq_of_tgt (b.π i) 0, zero_comp]

end Decomposition

section Trivial

variable (G : Type w) [Group G] (C : Type u) [Category.{v} C] [Preadditive C]

/-- The family with every object in degree `1` and only the zero objects in the other
degrees. -/
def trivialFamily : G → ObjectProperty C := fun g X => g = 1 ∨ IsZero X

variable {G C}

/-- For the trivial family, there is no non-zero morphism between objects of different
degrees. -/
theorem trivialFamily_eq_zero_of_ne {g h : G} (hgh : g ≠ h) {X Y : C}
    (hX : trivialFamily G C g X) (hY : trivialFamily G C h Y) (f : X ⟶ Y) : f = 0 := by
  rcases hX with rfl | hX
  · rcases hY with rfl | hY
    · exact absurd rfl hgh
    · exact hY.eq_of_tgt _ _
  · exact hX.eq_of_src _ _

/-- Every object is a one-member direct sum of an object of the trivial family. -/
theorem trivialFamily_exists_decomposition (X : C) :
    ∃ (n : ℕ) (d : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, trivialFamily G C (d i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  exists_decomposition_of_mem (trivialFamily G C) (g := 1) (Or.inl rfl)

/-- Each class of the trivial family is closed under finite direct sums. -/
theorem trivialFamily_biproduct_mem (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y)
    (hb : b.IsBilimit) (hY : ∀ i, trivialFamily G C g (Y i)) : trivialFamily G C g b.pt := by
  by_cases hg : g = 1
  · exact Or.inl hg
  · exact Or.inr (isZero_pt_of_isBilimit b hb fun i => (hY i).resolve_left hg)

variable [MonoidalCategory C]

omit [Preadditive C] in
/-- The unit object lies in degree `1` of the trivial family. -/
theorem trivialFamily_unit_mem : trivialFamily G C 1 (𝟙_ C) := Or.inl rfl

variable [MonoidalPreadditive C]

/-- When the tensor product is additive, the tensor product of a zero object with any
object is a zero object. -/
theorem isZero_tensor_of_isZero_left {X : C} (hX : IsZero X) (Y : C) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero X).1 hX,
    MonoidalPreadditive.zero_whiskerRight]

/-- When the tensor product is additive, the tensor product of any object with a zero
object is a zero object. -/
theorem isZero_tensor_of_isZero_right (X : C) {Y : C} (hY : IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero Y).1 hY,
    MonoidalPreadditive.whiskerLeft_zero]

/-- When the tensor product is additive, the trivial family is compatible with the tensor
product. -/
theorem trivialFamily_tensor_mem {g h : G} {X Y : C} (hX : trivialFamily G C g X)
    (hY : trivialFamily G C h Y) : trivialFamily G C (g * h) (X ⊗ Y) := by
  rcases hX with rfl | hX
  · rcases hY with rfl | hY
    · exact Or.inl (mul_one 1)
    · exact Or.inr (isZero_tensor_of_isZero_right X hY)
  · exact Or.inr (isZero_tensor_of_isZero_left hX Y)

end Trivial

section Pointed

variable (k : Type w) [CommRing k] (G : Type u)

/-- On the skeletal pointed category of a group, the family with the object of label `g` in
degree `g`. -/
def pointedFamily : G → ObjectProperty (PointedSkel k G) := fun g X => X.as = g

variable {k G}

/-- There is no non-zero morphism between objects of different labels. -/
theorem pointedFamily_eq_zero_of_ne {g h : G} (hgh : g ≠ h) {X Y : PointedSkel k G}
    (hX : pointedFamily k G g X) (hY : pointedFamily k G h Y) (f : X ⟶ Y) : f = 0 :=
  PointedSkel.hom_ext (PointedSkel.val_eq_zero f (by rw [hX, hY]; exact hgh))

/-- Every object of the skeletal pointed category is homogeneous. -/
theorem pointedFamily_exists_decomposition (X : PointedSkel k G) :
    ∃ (n : ℕ) (d : Fin n → G) (Y : Fin n → PointedSkel k G) (b : Bicone Y),
      (∀ i, pointedFamily k G (d i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  exists_decomposition_of_mem (pointedFamily k G) (g := X.as) rfl

/-- Over a non-trivial ring of scalars, a direct sum of objects of label `g` has label
`g`. -/
theorem pointedFamily_biproduct_mem [Nontrivial k] (g : G) {n : ℕ}
    {Y : Fin n → PointedSkel k G} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, pointedFamily k G g (Y i)) : pointedFamily k G g b.pt := by
  obtain ⟨i, hi⟩ := PointedSkel.exists_as_eq_of_isBilimit b hb
  exact hi.symm.trans (hY i)

variable [Group G]

/-- The tensor product of the objects of labels `g` and `h` has label `g * h`. -/
theorem pointedFamily_tensor_mem {g h : G} {X Y : PointedSkel k G}
    (hX : pointedFamily k G g X) (hY : pointedFamily k G h Y) :
    pointedFamily k G (g * h) (X ⊗ Y) := by
  change X.as * Y.as = g * h
  rw [hX, hY]

/-- The unit object has label `1`. -/
theorem pointedFamily_unit_mem : pointedFamily k G 1 (𝟙_ (PointedSkel k G)) := rfl

end Pointed

end GradedFamily

end TensorCat
