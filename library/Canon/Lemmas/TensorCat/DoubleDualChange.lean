/-
The double duals of two choices of right duals of a monoidal category.
-/
import Canon.Lemmas.TensorCat.DoubleDualMonoidal

/-!
# The double dual for two choices of right duals

A structure of right duals on a monoidal category `C` chooses a right dual of every object,
and the double dual `Y ↦ Yᘁᘁ`, `f ↦ fᘁᘁ` is a monoidal functor for every such choice.  Two
choices `r₁` and `r₂` give double duals of an object `Y` that are compared by the double mate
of the identity of `Y`, from the pairings of `r₁` to the pairings of `r₂`:

* `CategoryTheory.RightRigidCategory.doubleDualChange r₁ r₂ Y`: the comparison morphism from
  the double dual of `Y` for `r₁` to the double dual of `Y` for `r₂`, and
  `CategoryTheory.RightRigidCategory.doubleDualChangeIso r₁ r₂ Y`: the same as an isomorphism,
  whose inverse is the comparison from `r₂` to `r₁`;
* `CategoryTheory.RightRigidCategory.doubleDualChange_naturality`: the comparison is natural;
* `CategoryTheory.RightRigidCategory.doubleDualChange_tensor`: it is compatible with the
  comparisons `CategoryTheory.doubleDualTensorHom` of the double duals of a tensor product.

So the double dual functors of two choices of right duals are isomorphic as monoidal
functors.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RightRigidCategory

/-- The right dual of an object `Y` chosen by the structure `r` of right duals. -/
abbrev dual (r : RightRigidCategory C) (Y : C) : C :=
  @HasRightDual.rightDual C _ _ Y (@RightRigidCategory.rightDual C _ _ r Y)

/-- The pairing of an object `Y` with the right dual chosen by the structure `r` of right
duals. -/
abbrev pairing (r : RightRigidCategory C) (Y : C) : ExactPairing Y (r.dual Y) :=
  @HasRightDual.exact C _ _ Y (@RightRigidCategory.rightDual C _ _ r Y)

/-- The double dual `fᘁᘁ` of a morphism `f`, for the right duals chosen by the structure
`r`. -/
abbrev doubleDualMap (r : RightRigidCategory C) {Y Z : C} (f : Y ⟶ Z) :
    r.dual (r.dual Y) ⟶ r.dual (r.dual Z) :=
  letI := r
  (fᘁ)ᘁ

variable (r₁ r₂ r₃ : RightRigidCategory C)

/-- The comparison of the double duals of an object `Y` for two structures `r₁` and `r₂` of
right duals: the double mate of the identity of `Y`, from the pairings of `r₁` to the pairings
of `r₂`. -/
def doubleDualChange (Y : C) : r₁.dual (r₁.dual Y) ⟶ r₂.dual (r₂.dual Y) :=
  @doubleMate C _ _ Y (r₁.dual Y) (r₁.dual (r₁.dual Y)) Y (r₂.dual Y) (r₂.dual (r₂.dual Y))
    (r₁.pairing Y) (r₁.pairing (r₁.dual Y)) (r₂.pairing Y) (r₂.pairing (r₂.dual Y)) (𝟙 Y)

/-- The comparison of the double duals for one and the same structure of right duals is the
identity. -/
theorem doubleDualChange_self (Y : C) : doubleDualChange r₁ r₁ Y = 𝟙 _ :=
  @doubleMate_id C _ _ Y (r₁.dual Y) (r₁.dual (r₁.dual Y)) (r₁.pairing Y) (r₁.pairing (r₁.dual Y))

/-- The comparisons of the double duals for three structures of right duals compose. -/
theorem doubleDualChange_comp (Y : C) :
    doubleDualChange r₁ r₂ Y ≫ doubleDualChange r₂ r₃ Y = doubleDualChange r₁ r₃ Y := by
  unfold doubleDualChange
  rw [← doubleMate_comp, Category.id_comp]

/-- The comparison of the double duals of an object for two structures of right duals, as an
isomorphism: its inverse is the comparison in the other direction. -/
@[simps]
def doubleDualChangeIso (Y : C) : r₁.dual (r₁.dual Y) ≅ r₂.dual (r₂.dual Y) where
  hom := doubleDualChange r₁ r₂ Y
  inv := doubleDualChange r₂ r₁ Y
  hom_inv_id := by rw [doubleDualChange_comp, doubleDualChange_self]
  inv_hom_id := by rw [doubleDualChange_comp, doubleDualChange_self]

/-- The comparison of the double duals for two structures of right duals is natural: it
intertwines the double duals of a morphism. -/
theorem doubleDualChange_naturality {Y Z : C} (f : Y ⟶ Z) :
    r₁.doubleDualMap f ≫ doubleDualChange r₁ r₂ Z =
      doubleDualChange r₁ r₂ Y ≫ r₂.doubleDualMap f := by
  unfold doubleDualChange
  change @doubleMate C _ _ Y (r₁.dual Y) (r₁.dual (r₁.dual Y)) Z (r₁.dual Z)
      (r₁.dual (r₁.dual Z)) (r₁.pairing Y) (r₁.pairing (r₁.dual Y)) (r₁.pairing Z)
      (r₁.pairing (r₁.dual Z)) f ≫ _ =
    _ ≫ @doubleMate C _ _ Y (r₂.dual Y) (r₂.dual (r₂.dual Y)) Z (r₂.dual Z)
      (r₂.dual (r₂.dual Z)) (r₂.pairing Y) (r₂.pairing (r₂.dual Y)) (r₂.pairing Z)
      (r₂.pairing (r₂.dual Z)) f
  rw [← doubleMate_comp, ← doubleMate_comp, Category.comp_id, Category.id_comp]

/-- The comparison of the double duals for two structures of right duals is compatible with
the tensor product: the comparison `(Y ⊗ Z)ᘁᘁ ⟶ Yᘁᘁ ⊗ Zᘁᘁ` of the first structure followed by
the tensor product of the comparisons at `Y` and at `Z` is the comparison at `Y ⊗ Z` followed
by the comparison `(Y ⊗ Z)ᘁᘁ ⟶ Yᘁᘁ ⊗ Zᘁᘁ` of the second structure. -/
theorem doubleDualChange_tensor (Y Z : C) :
    @doubleDualTensorHom C _ _ r₁ Y Z ≫
        (doubleDualChange r₁ r₂ Y ⊗ₘ doubleDualChange r₁ r₂ Z) =
      doubleDualChange r₁ r₂ (Y ⊗ Z) ≫ @doubleDualTensorHom C _ _ r₂ Y Z := by
  unfold doubleDualChange
  rw [@doubleDualTensorHom_eq_doubleMate C _ _ r₁ Y Z,
    @doubleDualTensorHom_eq_doubleMate C _ _ r₂ Y Z, ← doubleMate_tensorHom, ← doubleMate_comp,
    ← doubleMate_comp]
  simp

/-- The compatibility of the comparison of the double duals with the tensor product, written
with the inverses of the comparisons `(Y ⊗ Z)ᘁᘁ ⟶ Yᘁᘁ ⊗ Zᘁᘁ`. -/
theorem inv_doubleDualTensorHom_comp_doubleDualChange (Y Z : C) :
    inv (@doubleDualTensorHom C _ _ r₁ Y Z) ≫ doubleDualChange r₁ r₂ (Y ⊗ Z) =
      (doubleDualChange r₁ r₂ Y ⊗ₘ doubleDualChange r₁ r₂ Z) ≫
        inv (@doubleDualTensorHom C _ _ r₂ Y Z) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact (doubleDualChange_tensor r₁ r₂ Y Z).symm

end RightRigidCategory

end CategoryTheory
