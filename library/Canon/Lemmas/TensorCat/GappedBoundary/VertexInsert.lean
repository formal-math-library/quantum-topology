/-
Insertions at a vertex whose colours are given on the edges.
-/
import Canon.Lemmas.TensorCat.GappedBoundary.CornerNaturality

/-!
# Insertions at a vertex of a lattice

At a vertex of a lattice the colours of the plaquettes are read from the edges, where they agree
by an equation. The laws of the insertions are transported along such equations.

* `TensorCat.GappedBoundary.splitAt_naturality`, `mergeAt_naturality`, `inAt_naturality`,
  `outAt_naturality`: morphisms of the labels pass through an insertion.
* `TensorCat.GappedBoundary.splitAt_comp`, `mergeAt_comp`, `inAt_comp`, `outAt_comp`: two
  insertions are one.
* `TensorCat.GappedBoundary.splitAt_unit`, `mergeAt_unit`, `inAt_unit`, `outAt_unit`: loops
  coloured by the unit object do nothing.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.GappedBoundary

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

/-- Morphisms of the labels pass through an insertion at a splitting vertex whose colours are
given on the edges. -/
theorem splitAt_naturality {a b sM q r : C} (e₁ : a = b) (e₂ : q = sM) {sR : C} (e₃ : r = sR)
    {A A' B B' D D' : C} (hA : A' ⟶ A) (hB : B ⟶ B') (hD : D ⟶ D') (φ : A ⟶ B ⊗ D) :
    splitInsert a sM sR (hA ≫ φ ≫ (hB ⊗ₘ hD)) ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B') ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D')) =
      bulkMap (𝟙 a) (𝟙 sR) hA ≫ (splitInsert a sM sR φ ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D))) ≫
          (bulkMap (𝟙 b) (𝟙 q) hB ⊗ₘ bulkMap (𝟙 sM) (𝟙 r) hD) := by
  subst e₁ e₂ e₃
  have h := splitInsert_naturality (φ := φ) (φ' := φ ≫ (hB ⊗ₘ hD)) (𝟙 a) (𝟙 q) (𝟙 q) (𝟙 r)
    (𝟙 A) hB hD (Category.id_comp _).symm
  have h' := splitInsert_naturality (φ := hA ≫ φ ≫ (hB ⊗ₘ hD)) (φ' := φ ≫ (hB ⊗ₘ hD))
    (𝟙 a) (𝟙 q) (𝟙 q) (𝟙 r) hA (𝟙 B') (𝟙 D') (by rw [id_tensorHom_id, Category.comp_id])
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id, Category.id_comp]
    at h h' ⊢
  rw [h', h]

omit [PivotalCategoryB C] in
/-- Morphisms of the labels pass through an insertion at a merging vertex whose colours are given
on the edges. -/
theorem mergeAt_naturality {a b sM q r : C} (e₁ : b = a) (e₂ : sM = q) {sR : C} (e₃ : sR = r)
    {A A' B B' D D' : C} (hB : B' ⟶ B) (hD : D' ⟶ D) (hA : A ⟶ A') (φ : B ⊗ D ⟶ A) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B') ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D')) ≫
        mergeInsert a sM sR ((hB ⊗ₘ hD) ≫ φ ≫ hA) =
      (bulkMap (𝟙 b) (𝟙 q) hB ⊗ₘ bulkMap (𝟙 sM) (𝟙 r) hD) ≫
        ((bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 D)) ≫
          mergeInsert a sM sR φ) ≫ bulkMap (𝟙 a) (𝟙 sR) hA := by
  subst e₁ e₂ e₃
  have h := mergeInsert_naturality (φ := (hB ⊗ₘ hD) ≫ φ) (φ' := φ) (𝟙 b) (𝟙 sM) (𝟙 sM) (𝟙 sR)
    (𝟙 A) hB hD (Category.comp_id _).symm
  have h' := mergeInsert_naturality (φ := (hB ⊗ₘ hD) ≫ φ) (φ' := (hB ⊗ₘ hD) ≫ φ ≫ hA)
    (𝟙 b) (𝟙 sM) (𝟙 sM) (𝟙 sR) hA (𝟙 B') (𝟙 D')
    (by rw [id_tensorHom_id, Category.id_comp, Category.assoc])
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id, Category.id_comp]
    at h h' ⊢
  rw [h', ← Category.assoc, h]

omit [PivotalCategoryB C] in
/-- Morphisms of the labels pass through an insertion where a bulk edge enters. -/
theorem inAt_naturality {p q A B : C} (e₁ : p = A) (e₂ : B = q) {x x' : C} {m m' n n' : M}
    (hx : x' ⟶ x) (hm : m' ⟶ m) (hn : n ⟶ n') (φ : x ⊙ₗ m ⟶ n) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x') ⊙ₗₘ 𝟙 (B ⊙ₗ m')) ≫
        inInsert A B ((hx ⊙ₗₘ hm) ≫ φ ≫ hn) =
      (bulkMap (𝟙 p) (𝟙 q) hx ⊙ₗₘ B ⊴ₗ hm) ≫
        ((bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (B ⊙ₗ m)) ≫ inInsert A B φ) ≫
          A ⊴ₗ hn := by
  subst e₁ e₂
  have h := inInsert_naturality (φ := (hx ⊙ₗₘ hm) ≫ φ) (φ' := φ) (𝟙 p) (𝟙 B) (𝟙 B) hx hm (𝟙 n)
    (Category.comp_id _).symm
  have h' := inInsert_naturality (φ := (hx ⊙ₗₘ hm) ≫ φ) (φ' := (hx ⊙ₗₘ hm) ≫ φ ≫ hn)
    (𝟙 p) (𝟙 B) (𝟙 B) (𝟙 x') (𝟙 m') hn (by simp)
  simp only [eqToHom_refl, bulkMap_id, Category.id_comp, Category.comp_id, id_actionHom,
    actionHom_id, actionHomRight_id, id_actionHomLeft] at h h' ⊢
  rw [h', ← Category.assoc, h]

/-- Morphisms of the labels pass through an insertion where a bulk edge leaves. -/
theorem outAt_naturality {p q A B : C} (e₁ : B = p) (e₂ : q = A) {x x' : C} {m m' n n' : M}
    (hm : m' ⟶ m) (hx : x ⟶ x') (hn : n ⟶ n') (φ : m ⟶ x ⊙ₗ n) :
    outInsert B A (hm ≫ φ ≫ (hx ⊙ₗₘ hn)) ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x') ⊙ₗₘ 𝟙 (A ⊙ₗ n')) =
      B ⊴ₗ hm ≫ (outInsert B A φ ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (A ⊙ₗ n))) ≫
          (bulkMap (𝟙 p) (𝟙 q) hx ⊙ₗₘ A ⊴ₗ hn) := by
  subst e₁ e₂
  have h := outInsert_naturality (φ := φ) (φ' := φ ≫ (hx ⊙ₗₘ hn)) (𝟙 B) (𝟙 q) (𝟙 q) hx (𝟙 m) hn
    (Category.id_comp _).symm
  have h' := outInsert_naturality (φ := hm ≫ φ ≫ (hx ⊙ₗₘ hn)) (φ' := φ ≫ (hx ⊙ₗₘ hn))
    (𝟙 B) (𝟙 q) (𝟙 q) (𝟙 x') hm (𝟙 n') (by simp)
  simp only [eqToHom_refl, bulkMap_id, Category.id_comp, Category.comp_id, id_actionHom,
    actionHom_id, actionHomRight_id, id_actionHomLeft] at h h' ⊢
  rw [h', h]

/-- Two insertions at a splitting vertex whose colours are given on the edges are one. -/
theorem splitAt_comp {a b sM q r sR a' b' sM' q' r' sR' : C} (e₁ : a = b) (e₂ : q = sM)
    (e₃ : r = sR) (f₁ : a' = b') (f₂ : q' = sM') (f₃ : r' = sR') {A B D : C} (φ : A ⟶ B ⊗ D) :
    splitInsert a sM sR (splitInsert a' sM' sR' φ ≫
        (bulkMap (eqToHom f₁) (eqToHom f₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 sM') (eqToHom f₃) (𝟙 D))) ≫
      (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 _) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 _)) =
    (bulkComp a a' sR sR' A).hom ≫ (splitInsert (a ⊗ a') (sM ⊗ sM') (sR ⊗ sR') φ ≫
      (bulkMap (eqToHom (congrArg₂ (· ⊗ ·) e₁ f₁)) (eqToHom (congrArg₂ (· ⊗ ·) e₂ f₂)) (𝟙 B) ⊗ₘ
        bulkMap (𝟙 (sM ⊗ sM')) (eqToHom (congrArg₂ (· ⊗ ·) e₃ f₃)) (𝟙 D))) ≫
      ((bulkComp b b' q q' B).inv ⊗ₘ (bulkComp sM sM' r r' D).inv) := by
  subst e₁ e₂ e₃ f₁ f₂ f₃
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id]
  rw [← reassoc_of% splitInsert_comp, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- Two insertions at a merging vertex whose colours are given on the edges are one. -/
theorem mergeAt_comp {a b sM q r sR a' b' sM' q' r' sR' : C} (e₁ : b = a) (e₂ : sM = q)
    (e₃ : sR = r) (f₁ : b' = a') (f₂ : sM' = q') (f₃ : sR' = r') {A B D : C}
    (φ : B ⊗ D ⟶ A) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 _) ⊗ₘ bulkMap (𝟙 sM) (eqToHom e₃) (𝟙 _)) ≫
      mergeInsert a sM sR ((bulkMap (eqToHom f₁) (eqToHom f₂) (𝟙 B) ⊗ₘ
        bulkMap (𝟙 sM') (eqToHom f₃) (𝟙 D)) ≫ mergeInsert a' sM' sR' φ) =
    ((bulkComp b b' q q' B).hom ⊗ₘ (bulkComp sM sM' r r' D).hom) ≫
      ((bulkMap (eqToHom (congrArg₂ (· ⊗ ·) e₁ f₁)) (eqToHom (congrArg₂ (· ⊗ ·) e₂ f₂)) (𝟙 B) ⊗ₘ
          bulkMap (𝟙 (sM ⊗ sM')) (eqToHom (congrArg₂ (· ⊗ ·) e₃ f₃)) (𝟙 D)) ≫
        mergeInsert (a ⊗ a') (sM ⊗ sM') (sR ⊗ sR') φ) ≫ (bulkComp a a' sR sR' A).inv := by
  subst e₁ e₂ e₃ f₁ f₂ f₃
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← mergeInsert_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- Two insertions where a bulk edge enters are one. -/
theorem inAt_comp {p q A B p' q' A' B' : C} (e₁ : p = A) (e₂ : B = q) (f₁ : p' = A')
    (f₂ : B' = q') {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 _) ⊙ₗₘ 𝟙 (B ⊙ₗ B' ⊙ₗ m)) ≫
      inInsert A B ((bulkMap (eqToHom f₁) (eqToHom f₂) (𝟙 x) ⊙ₗₘ 𝟙 (B' ⊙ₗ m)) ≫
        inInsert A' B' φ) =
    ((bulkComp p p' q q' x).hom ⊙ₗₘ (αₗ B B' m).inv) ≫
      ((bulkMap (eqToHom (congrArg₂ (· ⊗ ·) e₁ f₁)) (eqToHom (congrArg₂ (· ⊗ ·) e₂ f₂)) (𝟙 x)
          ⊙ₗₘ 𝟙 ((B ⊗ B') ⊙ₗ m)) ≫ inInsert (A ⊗ A') (B ⊗ B') φ) ≫ (αₗ A A' n).hom := by
  subst e₁ e₂ f₁ f₂
  simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.id_comp]
  rw [actionHom_def, Category.assoc, ← reassoc_of% inInsert_comp, Iso.inv_hom_id, Category.comp_id]

/-- Two insertions where a bulk edge leaves are one. -/
theorem outAt_comp {p q A B p' q' A' B' : C} (e₁ : B = p) (e₂ : q = A) (f₁ : B' = p')
    (f₂ : q' = A') {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    outInsert B A (outInsert B' A' φ ≫
        (bulkMap (eqToHom f₁) (eqToHom f₂) (𝟙 x) ⊙ₗₘ 𝟙 (A' ⊙ₗ n))) ≫
      (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 _) ⊙ₗₘ 𝟙 (A ⊙ₗ A' ⊙ₗ n)) =
    (αₗ B B' m).inv ≫ (outInsert (B ⊗ B') (A ⊗ A') φ ≫
      (bulkMap (eqToHom (congrArg₂ (· ⊗ ·) e₁ f₁)) (eqToHom (congrArg₂ (· ⊗ ·) e₂ f₂)) (𝟙 x)
          ⊙ₗₘ 𝟙 ((A ⊗ A') ⊙ₗ n))) ≫
      ((bulkComp p p' q q' x).inv ⊙ₗₘ (αₗ A A' n).hom) := by
  subst e₁ e₂ f₁ f₂
  simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.comp_id]
  rw [← reassoc_of% outInsert_comp, actionHom_def', ← actionHomRight_comp_assoc, Iso.inv_hom_id,
    actionHomRight_id, Category.id_comp, hom_inv_actionHomLeft, Category.comp_id]

/-- Loops coloured by the unit object do nothing at a splitting vertex. -/
theorem splitAt_unit (e₁ e₂ e₃ : 𝟙_ C = 𝟙_ C) {A B D : C} (φ : A ⟶ B ⊗ D) :
    splitInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom e₃) (𝟙 D)) =
      (bulkUnit A).hom ≫ φ ≫ ((bulkUnit B).inv ⊗ₘ (bulkUnit D).inv) := by
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.comp_id]
  rw [← reassoc_of% splitInsert_unit, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- Loops coloured by the unit object do nothing at a merging vertex. -/
theorem mergeAt_unit (e₁ e₂ e₃ : 𝟙_ C = 𝟙_ C) {A B D : C} (φ : B ⊗ D ⟶ A) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 B) ⊗ₘ bulkMap (𝟙 _) (eqToHom e₃) (𝟙 D)) ≫
        mergeInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ =
      ((bulkUnit B).hom ⊗ₘ (bulkUnit D).hom) ≫ φ ≫ (bulkUnit A).inv := by
  simp only [eqToHom_refl, bulkMap_id, id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← mergeInsert_unit, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- Loops coloured by the unit object do nothing where a bulk edge enters. -/
theorem inAt_unit (e₁ e₂ : 𝟙_ C = 𝟙_ C) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (𝟙_ C ⊙ₗ m)) ≫
        inInsert (𝟙_ C) (𝟙_ C) φ =
      ((bulkUnit x).hom ⊙ₗₘ (λₗ m).hom) ≫ φ ≫ (λₗ n).inv := by
  simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.id_comp]
  rw [← cancel_mono (λₗ n).hom, inInsert_unit, actionHom_def]
  simp

/-- Loops coloured by the unit object do nothing where a bulk edge leaves. -/
theorem outAt_unit (e₁ e₂ : 𝟙_ C = 𝟙_ C) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    outInsert (𝟙_ C) (𝟙_ C) φ ≫
        (bulkMap (eqToHom e₁) (eqToHom e₂) (𝟙 x) ⊙ₗₘ 𝟙 (𝟙_ C ⊙ₗ n)) =
      (λₗ m).hom ≫ φ ≫ ((bulkUnit x).inv ⊙ₗₘ (λₗ n).inv) := by
  simp only [eqToHom_refl, bulkMap_id, actionHom_id, id_actionHomLeft, Category.comp_id]
  rw [← reassoc_of% outInsert_unit, actionHom_def', ← actionHomRight_comp_assoc, Iso.hom_inv_id,
    actionHomRight_id, Category.id_comp, hom_inv_actionHomLeft, Category.comp_id]

end Vertex

end TensorCat.GappedBoundary
