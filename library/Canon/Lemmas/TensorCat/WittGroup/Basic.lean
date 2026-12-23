import Canon.TensorCat.WittGroup

/-!
# The elements and the product of the Witt group

* `TensorCat.WittGroup.mk_eq_mk_iff`: `[C] = [D]` exactly when `C` and `D` are Witt equivalent.
* `TensorCat.WittGroup.mk_eq_mul`: `[P] = [C] · [D]` for every Deligne product `P` of `C` and `D`.
* `TensorCat.WittGroup.mk_eq_one_iff`: `[C]` is neutral exactly when `C` is the Drinfeld centre of
  a fusion category.
* `TensorCat.WittGroup.lift`: the universal property.
-/

universe w v

noncomputable section

namespace TensorCat.WittGroup

open NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]
  {C D P : NondegenerateBraidedFusionCat.{w, v} k}

/-- Every element of the Witt group is the class of a category. -/
theorem mk_surjective : Function.Surjective (mk.{w, v} (k := k)) :=
  Quotient.mk_surjective

/-- Two categories have the same class exactly when they are Witt equivalent. -/
theorem mk_eq_mk_iff : mk C = mk D ↔ IsWittEquivalent k C.Obj D.Obj :=
  Quotient.eq (r := wittSetoid k)

/-- The class of a Deligne product is the product of the classes. -/
theorem mk_eq_mul (h : IsProduct C D P) : mk P = mk C * mk D :=
  Quotient.sound (isProduct_congr ((wittSetoid k).refl C) ((wittSetoid k).refl D) h
    (exists_isProduct C D).choose_spec)

/-- The class of a category is neutral exactly when the category is the Drinfeld centre of a fusion
category. -/
theorem mk_eq_one_iff : mk C = 1 ↔ IsCenter C := by
  rw [← wittClass_eq_one_iff, ← wittClass_eq_one_iff.2 (exists_isCenter k).choose_spec,
    wittClass_eq_iff_isWittEquivalent]
  exact mk_eq_mk_iff

/-- The class of a category with the reversed braiding is the inverse class. -/
theorem mk_reverse (C : NondegenerateBraidedFusionCat.{w, v} k) : mk C.reverse = (mk C)⁻¹ :=
  rfl

/-- A function on the non-degenerate braided fusion categories with values in a group that is
constant on the Witt classes and multiplicative on Deligne products, as a homomorphism. -/
def lift {G : Type*} [Group G] (f : NondegenerateBraidedFusionCat.{w, v} k → G)
    (hW : ∀ C D, IsWittEquivalent k C.Obj D.Obj → f C = f D)
    (hP : ∀ C D P, IsProduct C D P → f P = f C * f D) : WittGroup.{w, v} k →* G :=
  MonoidHom.mk' (Quot.lift f hW) <| by
    rintro ⟨C⟩ ⟨D⟩
    exact hP C D _ (exists_isProduct C D).choose_spec

end TensorCat.WittGroup
