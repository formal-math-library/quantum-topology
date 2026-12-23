/-
Squares over a pseudofunctor and their 2-cells.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Maps

/-!
# Squares over a pseudofunctor and their 2-cells

The comparisons of the composites of a string over a string are squares over the composition
pseudofunctor. A pair of 2-cells may commute with two squares with the same ends; such pairs are
closed under all the operations of a bicategory.

* `CategoryTheory.Pseudofunctor.stackSq`: two squares, stacked.
* `CategoryTheory.Pseudofunctor.SqComm`: a pair of 2-cells that commutes with two squares.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory StatementNotions.SegalTricategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] {T : A ⥤ᵖ C}
  {o o' o'' o₃ : A} {z z' z'' z₃ : C} {p : T.obj o ⟶ z} {p' : T.obj o' ⟶ z'}
  {p'' : T.obj o'' ⟶ z''} {p₃ : T.obj o₃ ⟶ z₃} {r₀ r₁ r₂ : z ⟶ z'} {k₀ k₁ k₂ : o ⟶ o'}
  {s₀ s₁ : z' ⟶ z''} {l₀ l₁ : o' ⟶ o''} {t : z'' ⟶ z₃} {m : o'' ⟶ o₃}

/-- Two squares, stacked. -/
def stackSq (n : p ≫ r₀ ≅ T.map k₀ ≫ p') (n' : p' ≫ s₀ ≅ T.map l₀ ≫ p'') :
    p ≫ r₀ ≫ s₀ ≅ T.map (k₀ ≫ l₀) ≫ p'' :=
  pushTri n s₀ (T.pushIso n'.symm (Iso.refl (k₀ ≫ l₀)))

theorem stackSq_hom (n : p ≫ r₀ ≅ T.map k₀ ≫ p') (n' : p' ≫ s₀ ≅ T.map l₀ ≫ p'') :
    (stackSq n n').hom = (α_ _ _ _).inv ≫ n.hom ▷ s₀ ≫ (α_ _ _ _).hom ≫ T.map k₀ ◁ n'.hom ≫
      (α_ _ _ _).inv ≫ (T.mapComp k₀ l₀).inv ▷ p'' := by
  have h : (T.map₂Iso (Iso.refl (k₀ ≫ l₀))).hom = 𝟙 _ := T.map₂_id _
  simp only [stackSq, pushTri, pushIso, mapTri, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_inv, h, Category.comp_id]

/-- A pair of 2-cells commutes with two squares with the same ends. -/
def SqComm (n : p ≫ r₀ ≅ T.map k₀ ≫ p') (n₁ : p ≫ r₁ ≅ T.map k₁ ≫ p') (ρ : r₀ ⟶ r₁)
    (κ : k₀ ⟶ k₁) : Prop :=
  p ◁ ρ ≫ n₁.hom = n.hom ≫ T.map₂ κ ▷ p'

namespace SqComm

theorem id (n : p ≫ r₀ ≅ T.map k₀ ≫ p') : SqComm n n (𝟙 r₀) (𝟙 k₀) := by
  simp [SqComm]

theorem comp {n : p ≫ r₀ ≅ T.map k₀ ≫ p'} {n₁ : p ≫ r₁ ≅ T.map k₁ ≫ p'}
    {n₂ : p ≫ r₂ ≅ T.map k₂ ≫ p'} {ρ : r₀ ⟶ r₁} {ρ' : r₁ ⟶ r₂} {κ : k₀ ⟶ k₁} {κ' : k₁ ⟶ k₂}
    (h : SqComm n n₁ ρ κ) (h' : SqComm n₁ n₂ ρ' κ') : SqComm n n₂ (ρ ≫ ρ') (κ ≫ κ') := by
  unfold SqComm at *
  rw [whiskerLeft_comp, Category.assoc, h', reassoc_of% h, PrelaxFunctor.map₂_comp,
    comp_whiskerRight]

theorem inv {n : p ≫ r₀ ≅ T.map k₀ ≫ p'} {n₁ : p ≫ r₁ ≅ T.map k₁ ≫ p'} {ρ : r₀ ≅ r₁}
    {κ : k₀ ≅ k₁} (h : SqComm n n₁ ρ.hom κ.hom) : SqComm n₁ n ρ.inv κ.inv := by
  unfold SqComm at *
  rw [← cancel_epi (p ◁ ρ.hom), whiskerLeft_hom_inv_assoc, reassoc_of% h, ← comp_whiskerRight,
    ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, id_whiskerRight,
    Category.comp_id]

theorem whiskerLeft (n : p ≫ r₀ ≅ T.map k₀ ≫ p') {n' : p' ≫ s₀ ≅ T.map l₀ ≫ p''}
    {n₁' : p' ≫ s₁ ≅ T.map l₁ ≫ p''} {σ : s₀ ⟶ s₁} {μ : l₀ ⟶ l₁} (h : SqComm n' n₁' σ μ) :
    SqComm (stackSq n n') (stackSq n n₁') (r₀ ◁ σ) (k₀ ◁ μ) := by
  unfold SqComm at *
  rw [stackSq_hom, stackSq_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((p ≫ r₀) ◁ σ ≫ n.hom ▷ s₁) ⊗≫ T.map k₀ ◁ n₁'.hom ⊗≫
        (T.mapComp k₀ l₁).inv ▷ p'' := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ s₀ ⊗≫ T.map k₀ ◁ (p' ◁ σ ≫ n₁'.hom) ⊗≫ (T.mapComp k₀ l₁).inv ▷ p'' := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [h, T.map₂_whisker_left]; simp [bicategoricalComp]

theorem whiskerRight {n : p ≫ r₀ ≅ T.map k₀ ≫ p'} {n₁ : p ≫ r₁ ≅ T.map k₁ ≫ p'} {ρ : r₀ ⟶ r₁}
    {κ : k₀ ⟶ k₁} (h : SqComm n n₁ ρ κ) (n' : p' ≫ s₀ ≅ T.map l₀ ≫ p'') :
    SqComm (stackSq n n') (stackSq n₁ n') (ρ ▷ s₀) (κ ▷ l₀) := by
  unfold SqComm at *
  rw [stackSq_hom, stackSq_hom]
  calc
    _ = 𝟙 _ ⊗≫ (p ◁ ρ ≫ n₁.hom) ▷ s₀ ⊗≫ T.map k₁ ◁ n'.hom ⊗≫ (T.mapComp k₁ l₀).inv ▷ p'' := by
      bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ s₀ ⊗≫ (T.map₂ κ ▷ (p' ≫ s₀) ≫ T.map k₁ ◁ n'.hom) ⊗≫
        (T.mapComp k₁ l₀).inv ▷ p'' := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ s₀ ⊗≫ T.map k₀ ◁ n'.hom ⊗≫ T.map₂ κ ▷ T.map l₀ ▷ p'' ⊗≫
        (T.mapComp k₁ l₀).inv ▷ p'' := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [T.map₂_whisker_right]; simp [bicategoricalComp]

theorem associator (n : p ≫ r₀ ≅ T.map k₀ ≫ p') (n' : p' ≫ s₀ ≅ T.map l₀ ≫ p'')
    (n'' : p'' ≫ t ≅ T.map m ≫ p₃) :
    SqComm (stackSq (stackSq n n') n'') (stackSq n (stackSq n' n'')) (α_ r₀ s₀ t).hom
      (α_ k₀ l₀ m).hom := by
  unfold SqComm
  simp only [stackSq_hom, T.map₂_associator]
  calc
    _ = 𝟙 _ ⊗≫ n.hom ▷ s₀ ▷ t ⊗≫ T.map k₀ ◁ n'.hom ▷ t ⊗≫ ((T.map k₀ ≫ T.map l₀) ◁ n''.hom ≫
          ((T.mapComp k₀ l₀).inv ≫ (T.mapComp k₀ l₀).hom) ▷ (T.map m ≫ p₃)) ⊗≫
        (T.map k₀ ◁ (T.mapComp l₀ m).inv ≫ (T.mapComp k₀ (l₀ ≫ m)).inv) ▷ p₃ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ s₀ ▷ t ⊗≫ T.map k₀ ◁ n'.hom ▷ t ⊗≫ ((T.mapComp k₀ l₀).inv ▷ (p'' ≫ t) ≫
          T.map (k₀ ≫ l₀) ◁ n''.hom) ⊗≫ ((T.mapComp (k₀ ≫ l₀) m).inv ≫
          (T.mapComp (k₀ ≫ l₀) m).hom) ▷ p₃ ⊗≫ (T.mapComp k₀ l₀).hom ▷ (T.map m ≫ p₃) ⊗≫
        (T.map k₀ ◁ (T.mapComp l₀ m).inv ≫ (T.mapComp k₀ (l₀ ≫ m)).inv) ▷ p₃ := by
      rw [← whisker_exchange, (T.mapComp (k₀ ≫ l₀) m).inv_hom_id]; bicategory
    _ = _ := by bicategory

theorem leftUnitor (n : p ≫ r₀ ≅ T.map k₀ ≫ p') :
    SqComm (stackSq (idTri T p) n) n (λ_ r₀).hom (λ_ k₀).hom := by
  unfold SqComm
  simp only [stackSq_hom, T.map₂_left_unitor, idTri, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (T.obj o) ◁ n.hom ≫ ((T.mapId o).inv ≫ (T.mapId o).hom) ▷ (T.map k₀ ≫ p')) ⊗≫
        𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((T.mapId o).inv ▷ (p ≫ r₀) ≫ T.map (𝟙 o) ◁ n.hom) ⊗≫
        ((T.mapComp (𝟙 o) k₀).inv ≫ (T.mapComp (𝟙 o) k₀).hom) ▷ p' ⊗≫
        (T.mapId o).hom ▷ (T.map k₀ ≫ p') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, (T.mapComp (𝟙 o) k₀).inv_hom_id]; bicategory
    _ = _ := by bicategory

theorem rightUnitor (n : p ≫ r₀ ≅ T.map k₀ ≫ p') :
    SqComm (stackSq n (idTri T p')) n (ρ_ r₀).hom (ρ_ k₀).hom := by
  unfold SqComm
  simp only [stackSq_hom, T.map₂_right_unitor, idTri, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  simp

end SqComm

/-! ### Squares as the naturality of a transformation -/

theorem SqComm.naturality {n : p ≫ r₀ ≅ T.map k₀ ≫ p'} {n₁ : p ≫ r₁ ≅ T.map k₁ ≫ p'}
    {ρ : r₀ ⟶ r₁} {κ : k₀ ⟶ k₁} (h : SqComm n n₁ ρ κ) :
    T.map₂ κ ▷ p' ≫ n₁.inv = n.inv ≫ p ◁ ρ := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

theorem idTri_inv (p : T.obj o ⟶ z) :
    (idTri T p).inv ≫ p ◁ 𝟙 _ = (T.mapId o).hom ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv := by
  simp [idTri]

theorem stackSq_inv (n : p ≫ r₀ ≅ T.map k₀ ≫ p') (n' : p' ≫ s₀ ≅ T.map l₀ ≫ p'') :
    (stackSq n n').inv ≫ p ◁ 𝟙 _ = (T.mapComp k₀ l₀).hom ▷ p'' ≫ (α_ _ _ _).hom ≫
      T.map k₀ ◁ n'.inv ≫ (α_ _ _ _).inv ≫ n.inv ▷ s₀ ≫ (α_ _ _ _).hom := by
  rw [whiskerLeft_id, Category.comp_id, ← cancel_epi (stackSq n n').hom, Iso.hom_inv_id,
    stackSq_hom]
  simp

end CategoryTheory.Pseudofunctor
