import Canon.Lemmas.StringNet.WordPairing
import Canon.StringNet.SphereEvaluation

/-!
# The pairing of the colours of the empty graph

A word of strands coloured by the unit object has the colour of the empty graph, and this colour
pairs with itself to one.

## Main results

* `StringNet.unitWord_pairing`: the pairing is one.
* `StringNet.heq_unitWordIso_map`: the colour of the image of a word.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {D : Type t}

/-- The colour of the empty graph at a word with a last letter. -/
theorem unitWordIso_append_singleton (s : D → Bool) (x : D) : ∀ R : List D,
    (unitWordIso (C := C) s (R ++ [x])).inv ≫
        (appIso (fun d => signed (s d) (𝟙_ C)) R [x]).hom ≫
          listObj (fun d => signed (s d) (𝟙_ C)) R ◁ (ρ_ (signed (s x) (𝟙_ C))).hom =
      (λ_ (𝟙_ C)).inv ≫ ((unitWordIso (C := C) s R).inv ⊗ₘ (signedUnitIso (s x)).inv)
  | [] => by
    change ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s x)).inv ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (λ_ (signed (s x) (𝟙_ C) ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (signed (s x) (𝟙_ C))).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (signedUnitIso (s x)).inv)
    monoidal
  | y :: R => by
    rw [appIso_cons_hom]
    change ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
      (unitWordIso (C := C) s (R ++ [x])).inv)) ≫
      (signed (s y) (𝟙_ C) ◁ (appIso (fun d => signed (s d) (𝟙_ C)) R [x]).hom ≫ (α_ _ _ _).inv) ≫
        (signed (s y) (𝟙_ C) ⊗ listObj (fun d => signed (s d) (𝟙_ C)) R) ◁
          (ρ_ (signed (s x) (𝟙_ C))).hom =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
        (unitWordIso (C := C) s R).inv)) ⊗ₘ (signedUnitIso (s x)).inv)
    have ih := unitWordIso_append_singleton s x R
    have h : ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
        (unitWordIso (C := C) s (R ++ [x])).inv)) ≫
        (signed (s y) (𝟙_ C) ◁ (appIso (fun d => signed (s d) (𝟙_ C)) R [x]).hom ≫
          (α_ _ _ _).inv) ≫ (signed (s y) (𝟙_ C) ⊗ listObj (fun d => signed (s d) (𝟙_ C)) R) ◁
            (ρ_ (signed (s x) (𝟙_ C))).hom =
      ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s y)).inv ⊗ₘ
        ((unitWordIso (C := C) s (R ++ [x])).inv ≫
          (appIso (fun d => signed (s d) (𝟙_ C)) R [x]).hom ≫
            listObj (fun d => signed (s d) (𝟙_ C)) R ◁ (ρ_ (signed (s x) (𝟙_ C))).hom))) ≫
        (α_ _ _ _).inv := by
      simp only [tensorHom_def]
      monoidal
    rw [h, ih]
    monoidal

omit [RightRigidCategory C] in
/-- Nested trivial caps are the trivial cap. -/
theorem nestCap_unit :
    ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ nestCap (ρ_ (𝟙_ C)).hom (ρ_ (𝟙_ C)).hom =
      (ρ_ (𝟙_ C)).hom := by
  simp only [nestCap]
  monoidal

variable [PivotalCategoryB C]

/-- The cap of a signed strand coloured by the unit object is trivial. -/
theorem signedDuality_unit : ∀ b : Bool,
    ((signedUnitIso (C := C) (!b)).inv ⊗ₘ (signedUnitIso b).inv) ≫
      (signedDuality b (𝟙_ C)).evaluation = (ρ_ (𝟙_ C)).hom
  | true => by
    change ((unitDualIso C).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ε_ (𝟙_ C) (unitDual C) = _
    rw [← unitDualIso_hom_whiskerRight_comp, tensorHom_id, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  | false => by
    change (𝟙 (𝟙_ C) ⊗ₘ (unitDualIso C).inv) ≫ pivotalEvaluation (𝟙_ C) = _
    rw [id_tensorHom, pivotalEvaluation_unit, leftUnitor_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id, unitors_equal]

/-- **The colour of the empty graph pairs with itself to one.** -/
theorem unitWord_pairing_eq (s : D → Bool) : ∀ w : List D,
    ((unitWordIso (C := C) (fun d => !s d) w.reverse).inv ⊗ₘ (unitWordIso (C := C) s w).inv) ≫
      wordEval (fun d => signed (s d) (𝟙_ C)) (fun d => signed (!s d) (𝟙_ C))
        (fun d => signedDuality (s d) (𝟙_ C)) w = (ρ_ (𝟙_ C)).hom
  | [] => by
    change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (𝟙_ C)).hom = _
    simp
  | x :: w => by
    have key : ∀ {T S : List D} (h : T = S),
        (unitWordIso (C := C) (fun d => !s d) T).inv ≫
          (castIso (fun d => signed (!s d) (𝟙_ C)) h).hom =
          (unitWordIso (C := C) (fun d => !s d) S).inv := by
      rintro T _ rfl
      simp
    have hr : (unitWordIso (C := C) (fun d => !s d) (x :: w).reverse).inv ≫
        (listObjReverseCons (fun d => signed (!s d) (𝟙_ C)) x w).hom =
        (λ_ (𝟙_ C)).inv ≫ ((unitWordIso (C := C) (fun d => !s d) w.reverse).inv ⊗ₘ
          (signedUnitIso (!s x)).inv) := by
      simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom]
      rw [← unitWordIso_append_singleton (fun d => !s d) x w.reverse,
        ← key (List.reverse_cons (a := x) (as := w)), Category.assoc]
    rw [wordEval_cons, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hr, Category.comp_id]
    change (((λ_ (𝟙_ C)).inv ≫ _) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ _)) ≫ _ = _
    rw [← tensorHom_comp_tensorHom, Category.assoc, tensorIso_inv, tensorHom_nestCap, signedDuality_unit,
      unitWord_pairing_eq s w, nestCap_unit]

/-- The scalar of the pairing of the colours of the empty graph is one. -/
theorem unitWord_pairing (s : D → Bool) (w : List D) :
    (λ_ (𝟙_ C)).inv ≫ ((unitWordIso (C := C) (fun d => !s d) w.reverse).inv ⊗ₘ
      (unitWordIso (C := C) s w).inv) ≫ wordEval (fun d => signed (s d) (𝟙_ C))
        (fun d => signed (!s d) (𝟙_ C)) (fun d => signedDuality (s d) (𝟙_ C)) w = 𝟙 (𝟙_ C) := by
  rw [unitWord_pairing_eq, ← unitors_equal, Iso.inv_hom_id]

omit [PivotalCategoryB C] in
/-- The colour of the empty graph at the image of a word. -/
theorem heq_unitWordIso_map {D' : Type*} (φ : D → D') (s : D' → Bool) : ∀ w : List D,
    HEq (unitWordIso (C := C) s (w.map φ)).inv (unitWordIso (C := C) (fun d => s (φ d)) w).inv
  | [] => HEq.rfl
  | x :: w => by
    have ih := heq_unitWordIso_map φ s w
    have key : ∀ {T T' : C} (h : T = T') {a : 𝟙_ C ⟶ T} {a' : 𝟙_ C ⟶ T'}, HEq a a' →
        HEq ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) (s (φ x))).inv ⊗ₘ a))
          ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) (s (φ x))).inv ⊗ₘ a')) := by
      rintro T T' rfl a a' h
      rw [eq_of_heq h]
    exact key (listObj_map _ _ w) ih

end StringNet
