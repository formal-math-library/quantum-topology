import Canon.Models.TangleStacking.TangleMonoidalCS

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The interchange law of stacking and juxtaposition, up to isotopy with compact support: if
`AB` is a juxtaposition of `A` and `B`, `A'B'` one of `A'` and `B'`, `L` a stacking of `AB` and
`A'B'`, `AA'` a stacking of `A` and `A'`, `BB'` one of `B` and `B'`, and `R` a juxtaposition of
`AA'` and `BB'` (all ends as recorded), then `L` and `R` are isotopic through an isotopy with
compact support. -/
def InterchangeCS (Lab : Type w) : Prop :=
  ∀ (A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab),
    A.target = A'.source → B.target = B'.source →
    AB.source = A.source ++ B.source → AB.target = A.target ++ B.target →
    A.IsJuxtaposition B AB →
    A'B'.source = A'.source ++ B'.source → A'B'.target = A'.target ++ B'.target →
    A'.IsJuxtaposition B' A'B' →
    L.source = AB.source → L.target = A'B'.target → AB.IsStacking A'B' L →
    AA'.source = A.source → AA'.target = A'.target → A.IsStacking A' AA' →
    BB'.source = B.source → BB'.target = B'.target → B.IsStacking B' BB' →
    R.source = AA'.source ++ BB'.source → R.target = AA'.target ++ BB'.target →
    AA'.IsJuxtaposition BB' R →
    IsotopicCS L R

variable {Lab : Type w}

/-- Given the interchange law, the tensor product of classes respects composition:
`(f₁ ⊗ f₂) ≫ (g₁ ⊗ g₂) = (f₁ ≫ g₁) ⊗ (f₂ ≫ g₂)`. -/
theorem tensorHomCS_comp_tensorHomCS (hI : InterchangeCS Lab)
    {x₁ y₁ z₁ x₂ y₂ z₂ : TangObjCS Lab} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) (g₁ : y₁ ⟶ z₁)
    (g₂ : y₂ ⟶ z₂) : (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  induction f₁ using Quot.ind with
  | mk A =>
  induction f₂ using Quot.ind with
  | mk B =>
  induction g₁ using Quot.ind with
  | mk A' =>
  induction g₂ using Quot.ind with
  | mk B' =>
    show TangHomCS.mk (stackOnCS (juxtOnCS A B) (juxtOnCS A' B')) =
      TangHomCS.mk (juxtOnCS (stackOnCS A A') (stackOnCS B B'))
    exact Quot.sound (hI A.1 B.1 A'.1 B'.1 (juxt A.1 B.1) (juxt A'.1 B'.1)
      (stackOnCS (juxtOnCS A B) (juxtOnCS A' B')).1 (stackOnCS A A').1 (stackOnCS B B').1
      (juxtOnCS (stackOnCS A A') (stackOnCS B B')).1
      (A.2.2.trans A'.2.1.symm) (B.2.2.trans B'.2.1.symm)
      rfl rfl (isJuxtaposition_juxt _ _) rfl rfl (isJuxtaposition_juxt _ _)
      rfl rfl (isStacking_stackOnCS _ _) rfl rfl (isStacking_stackOnCS _ _)
      rfl rfl (isStacking_stackOnCS _ _) rfl rfl (isJuxtaposition_juxt _ _))

/-- The monoidal category of ribbon tangles up to isotopy with compact support, given the
interchange law of stacking and juxtaposition (`InterchangeCS`) as a hypothesis: words are
concatenated, classes of tangles juxtaposed, the unit is the empty word, and the associator and
unitors are `eqToIso` along the equalities of concatenated words. -/
@[instance_reducible]
def monoidalCategoryCS (hI : InterchangeCS Lab) : MonoidalCategory (TangObjCS Lab) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := id_tensorHom_id_CS)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHomCS_comp_tensorHomCS hI)
    (associator_naturality := associator_naturality_CS)
    (leftUnitor_naturality := leftUnitor_naturality_CS)
    (rightUnitor_naturality := rightUnitor_naturality_CS)
    (pentagon := pentagon_CS) (triangle := triangle_CS)

end TangleStacking

end
