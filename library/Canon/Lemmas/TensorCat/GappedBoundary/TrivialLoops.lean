/-
Trivial loops at the vertices of a lattice with a boundary.
-/
import Canon.Lemmas.TensorCat.GappedBoundary.VertexInsert

/-!
# Loops coloured by objects equal to the unit

Where all colours around a vertex equal the unit object, inserting loops and resolving each edge
by the unitors gives back the morphism at the vertex. The colours are equal to `𝟙_ C` only
propositionally, as they are for a colouring that is trivial away from one plaquette.

* `TensorCat.GappedBoundary.bulkUnitAt`, `TensorCat.GappedBoundary.bdryUnitAt`: the unitors.
* `TensorCat.GappedBoundary.splitAt_unitAt`, `mergeAt_unitAt`, `inAt_unitAt`, `outAt_unitAt`: the
  four kinds of vertex.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.GappedBoundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

/-- An edge between plaquettes whose colours equal the unit object keeps its label. -/
def bulkUnitAt {s t : C} (hs : s = 𝟙_ C) (ht : t = 𝟙_ C) (X : C) : bulkEdge s t X ≅ X :=
  eqToIso (by rw [hs, ht]) ≪≫ bulkUnit X

/-- A boundary edge next to a plaquette whose colour equals the unit object keeps its label. -/
def bdryUnitAt {s : C} (hs : s = 𝟙_ C) (m : M) : s ⊙ₗ m ≅ m :=
  eqToIso (by rw [hs]) ≪≫ λₗ m

/-- Trivial loops resolved by the unitors leave a splitting vertex alone. -/
theorem splitAt_unitAt {a b sM sR q r : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (hM : sM = 𝟙_ C)
    (hR : sR = 𝟙_ C) (hq : q = 𝟙_ C) (hr : r = 𝟙_ C) (e₁ : a = b) (e₂ : q = sM) (e₃ : r = sR)
    {A B D : C} (φ : A ⟶ B ⊗ D) :
    (bulkUnitAt ha hR A).inv ≫ (splitInsert a sM sR φ ≫
      (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D))) ≫
        ((bulkUnitAt hb hq B).hom ⊗ₘ (bulkUnitAt hM hr D).hom) = φ := by
  subst ha hb hM hR hq hr
  simp only [bulkUnitAt, eqToIso_refl, Iso.refl_trans, eqToHom_refl, bulkMap_id, id_tensorHom_id,
    Category.comp_id]
  rw [splitInsert_unit, Iso.inv_hom_id_assoc]

omit [PivotalCategoryB C] in
/-- Trivial loops resolved by the unitors leave a merging vertex alone. -/
theorem mergeAt_unitAt {a b sM sR q r : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (hM : sM = 𝟙_ C)
    (hR : sR = 𝟙_ C) (hq : q = 𝟙_ C) (hr : r = 𝟙_ C) (e₁ : b = a) (e₂ : sM = q) (e₃ : sR = r)
    {A B D : C} (φ : B ⊗ D ⟶ A) :
    ((bulkUnitAt hb hq B).inv ⊗ₘ (bulkUnitAt hM hr D).inv) ≫
      ((bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D)) ≫
        mergeInsert a sM sR φ) ≫ (bulkUnitAt ha hR A).hom = φ := by
  subst ha hb hM hR hq hr
  simp only [bulkUnitAt, eqToIso_refl, Iso.refl_trans, eqToHom_refl, bulkMap_id, id_tensorHom_id,
    Category.id_comp]
  rw [mergeInsert_unit, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]

omit [PivotalCategoryB C] in
/-- Trivial loops resolved by the unitors leave a vertex alone where a bulk edge enters. -/
theorem inAt_unitAt {p q A B : C} (hp : p = 𝟙_ C) (hq : q = 𝟙_ C) (hA : A = 𝟙_ C)
    (hB : B = 𝟙_ C) (e₁ : p = A) (e₂ : B = q) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    ((bulkUnitAt hp hq x).inv ⊙ₗₘ (bdryUnitAt hB m).inv) ≫
      ((bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (B ⊙ₗ m)) ≫ inInsert A B φ) ≫
        (bdryUnitAt hA n).hom = φ := by
  subst hp hq hA hB
  simp only [bulkUnitAt, bdryUnitAt, eqToIso_refl, Iso.refl_trans]
  rw [inAt_unit, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← actionHom_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id, actionHom_id, id_actionHomLeft,
    Category.id_comp]

/-- Trivial loops resolved by the unitors leave a vertex alone where a bulk edge leaves. -/
theorem outAt_unitAt {p q A B : C} (hp : p = 𝟙_ C) (hq : q = 𝟙_ C) (hA : A = 𝟙_ C)
    (hB : B = 𝟙_ C) (e₁ : B = p) (e₂ : q = A) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    (bdryUnitAt hB m).inv ≫ (outInsert B A φ ≫
      (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (A ⊙ₗ n))) ≫
        ((bulkUnitAt hp hq x).hom ⊙ₗₘ (bdryUnitAt hA n).hom) = φ := by
  subst hp hq hA hB
  simp only [bulkUnitAt, bdryUnitAt, eqToIso_refl, Iso.refl_trans]
  rw [outAt_unit, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← actionHom_comp,
    Iso.inv_hom_id, Iso.inv_hom_id, actionHom_id, id_actionHomLeft, Category.comp_id]

end TensorCat.GappedBoundary
