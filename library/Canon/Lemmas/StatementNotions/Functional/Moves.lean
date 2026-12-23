/-
Corresponding morphisms to values after a rearrangement of their source.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.Lemmas.StatementNotions.Functional.Correspondence

/-!
# Rearrangements of corresponding objects

Correspondences of objects with their morphisms to the values of 1-cells are carried along left
adjoints.  A 1-cell that takes one pair of corresponding objects to another, compatibly with the
correspondences, may be moved past the left adjoints along which they are carried.

## Main definitions

* `StatementNotions.Functional.Correspondence.Carries`, `Moves`: compatible correspondences.
* `StatementNotions.Functional.endHom`: the action of an endomorphism of an identity 1-cell.

## Main results

* `StatementNotions.Functional.Correspondence.along_move`, `along_cell`: the action of 2-cells.
* `StatementNotions.Functional.isLeftAdjoint_tensorHom`: tensor products of left adjoints.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
open scoped CategoryTheory.Prod

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

section Adjoints

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c a' b' : B}

theorem isLeftAdjoint_equivalence (e : a ≌ b) : IsLeftAdjoint e.hom :=
  .mk ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

theorem isLeftAdjoint_id (a : B) : IsLeftAdjoint (𝟙 a) := .mk (.id a)

theorem isLeftAdjoint_comp {f : a ⟶ b} {g : b ⟶ c} (_ : IsLeftAdjoint f) (_ : IsLeftAdjoint g) :
    IsLeftAdjoint (f ≫ g) :=
  .mk ((Adjunction.ofIsLeftAdjoint f).comp (Adjunction.ofIsLeftAdjoint g))

theorem isLeftAdjoint_tensorHom (S : TensorAssociator B) {f : a ⟶ a'} {g : b ⟶ b'}
    (_ : IsLeftAdjoint f) (_ : IsLeftAdjoint g) : IsLeftAdjoint (S.tensorHom f g) :=
  let r := Adjunction.ofIsLeftAdjoint f
  let s := Adjunction.ofIsLeftAdjoint g
  let t : Bicategory.Adjunction (f ×ₘ g) (rightAdjoint f ×ₘ rightAdjoint g) :=
    { unit := r.unit ×ₘ s.unit
      counit := r.counit ×ₘ s.counit
      left_triangle := Prod.ext r.left_triangle s.left_triangle
      right_triangle := Prod.ext r.right_triangle s.right_triangle }
  .mk (S.tensor.mapAdjunction t)

end Adjoints

namespace Correspondence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  {F F' : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)} {o a b c : B} {p : F.obj o}
  {p' : F'.obj o}

/-- The isomorphisms for the images under a left adjoint. -/
abbrev along {x : F.obj a} {x' : F'.obj a} (T : Correspondence F F' p p' x x') (h : a ⟶ b)
    [IsLeftAdjoint h] :
    Correspondence F F' p p' ((image F h).functor.obj x) ((image F' h).functor.obj x') :=
  T.push (Adjunction.ofIsLeftAdjoint h)

/-- Morphisms that carry one correspondence to another. -/
def Carries {x y : F.obj a} {x' y' : F'.obj a} (T : Correspondence F F' p p' x x')
    (S : Correspondence F F' p p' y y') (κ : x ⟶ y) (κ' : x' ⟶ y') : Prop :=
  ∀ (f : o ⟶ a) (φ : y ⟶ point F p f), T.equiv f (κ ≫ φ) = κ' ≫ S.equiv f φ

variable {x : F.obj a} {x' : F'.obj a} {T : Correspondence F F' p p' x x'}

/-- The images under a left adjoint carry the images of the correspondences. -/
theorem Carries.along {y : F.obj a} {y' : F'.obj a} {S : Correspondence F F' p p' y y'} {κ : x ⟶ y}
    {κ' : x' ⟶ y'} (H : T.Carries S κ κ') (h : a ⟶ b) [IsLeftAdjoint h] :
    (T.along h).Carries (S.along h) ((image F h).functor.map κ) ((image F' h).functor.map κ') := by
  intro g φ
  obtain ⟨f, ψ, η, rfl⟩ := exists_factor F p (Adjunction.ofIsLeftAdjoint h) φ
  rw [← Functor.map_comp_assoc, ← Category.assoc, equiv_cell, push_map, H,
    ← Category.assoc ((image F h).functor.map ψ), equiv_cell, push_map]
  simp

variable (T) in
/-- The images of corresponding morphisms under a 1-cell correspond. -/
def Moves {y : F.obj b} {y' : F'.obj b} (S : Correspondence F F' p p' y y') (s : a ⟶ b)
    (κ : (image F s).functor.obj x ≅ y) (κ' : (image F' s).functor.obj x' ≅ y') : Prop :=
  ∀ (f : o ⟶ a) (φ : x ⟶ point F p f),
    S.equiv (f ≫ s) (κ.inv ≫ (image F s).functor.map φ ≫ (pointComp F p f s).inv) =
      κ'.inv ≫ (image F' s).functor.map (T.equiv f φ) ≫ (pointComp F' p' f s).inv

theorem Moves.carries {s : a ⟶ b} [IsLeftAdjoint s] {y : F.obj b} {y' : F'.obj b}
    {S : Correspondence F F' p p' y y'} {κ : (image F s).functor.obj x ≅ y}
    {κ' : (image F' s).functor.obj x' ≅ y'} (H : T.Moves S s κ κ') :
    (T.along s).Carries S κ.hom κ'.hom := by
  intro g φ
  obtain ⟨f, ψ, η, h⟩ := exists_factor F p (Adjunction.ofIsLeftAdjoint s) (κ.hom ≫ φ)
  have h₁ : φ = (κ.inv ≫ (image F s).functor.map ψ ≫ (pointComp F p f s).inv) ≫ cell F p η := by
    rw [Category.assoc, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  rw [h, ← Category.assoc, equiv_cell, push_map, h₁, equiv_cell, H]
  simp

/-- A 2-cell between left adjoints that moves the base of a correspondence. -/
theorem along_move {s : a ⟶ b} [IsLeftAdjoint s] {y : F.obj b} {y' : F'.obj b}
    {S : Correspondence F F' p p' y y'} {κ : (image F s).functor.obj x ⟶ y}
    {κ' : (image F' s).functor.obj x' ⟶ y'} (H : (T.along s).Carries S κ κ') {h : a ⟶ c}
    {h' : b ⟶ c} [IsLeftAdjoint h] [IsLeftAdjoint h'] (γ : h ⟶ s ≫ h') {g : o ⟶ c}
    (φ : (image F h').functor.obj y ⟶ point F p g) :
    (T.along h).equiv g (cell F x γ ≫ (pointComp F x s h').hom ≫ (image F h').functor.map κ ≫ φ) =
      cell F' x' γ ≫ (pointComp F' x' s h').hom ≫ (image F' h').functor.map κ' ≫
        (S.along h').equiv g φ := by
  have r := (Adjunction.ofIsLeftAdjoint s).comp (Adjunction.ofIsLeftAdjoint h')
  rw [T.push_cell _ r, T.push_comp (Adjunction.ofIsLeftAdjoint s) (Adjunction.ofIsLeftAdjoint h')]
  exact congrArg (fun t => _ ≫ _ ≫ t) (H.along h' g φ)

/-- A 2-cell between left adjoints. -/
theorem along_cell {h h' : a ⟶ b} [IsLeftAdjoint h] [IsLeftAdjoint h'] (γ : h ⟶ h') {g : o ⟶ b}
    (φ : (image F h').functor.obj x ⟶ point F p g) :
    (T.along h).equiv g (cell F x γ ≫ φ) = cell F' x' γ ≫ (T.along h').equiv g φ :=
  T.push_cell _ _ γ φ

end Correspondence

section Endomorphism

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
  (F : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {a b : B}

/-- The action of an endomorphism of an identity 1-cell on a 1-cell. -/
def endCell (h : a ⟶ b) (ε : 𝟙 b ⟶ 𝟙 b) : h ⟶ h := (ρ_ h).inv ≫ h ◁ ε ≫ (ρ_ h).hom

/-- The image of an endomorphism of an identity 1-cell, as an endomorphism of an object. -/
def endHom (ε : 𝟙 a ⟶ 𝟙 a) (x : F.obj a) : x ⟶ x :=
  (appIso (F.mapId a) x).inv ≫ cell F x ε ≫ (appIso (F.mapId a) x).hom

theorem endHom_naturality (ε : 𝟙 a ⟶ 𝟙 a) {x y : F.obj a} (f : x ⟶ y) :
    f ≫ endHom F ε y = endHom F ε x ≫ f := by
  have h₁ : (image F (𝟙 a)).functor.map f ≫ (appIso (F.mapId a) y).hom =
      (appIso (F.mapId a) x).hom ≫ f := NatTrans.naturality (F.mapId a).hom f
  have h₂ : f ≫ (appIso (F.mapId a) y).inv = (appIso (F.mapId a) x).inv ≫
      (image F (𝟙 a)).functor.map f := NatTrans.naturality (F.mapId a).inv f
  simp only [endHom, Category.assoc]
  rw [reassoc_of% h₂, map_cell_assoc, h₁]

theorem cell_endCell (h : a ⟶ b) (ε : 𝟙 b ⟶ 𝟙 b) (x : F.obj a) :
    cell F x (endCell h ε) = endHom F ε ((image F h).functor.obj x) := by
  rw [endHom, mapId_inv_app F x h, mapId_hom_app F x h]
  simp [endCell, cell_comp, cell_whiskerLeft]

end Endomorphism

end StatementNotions.Functional
