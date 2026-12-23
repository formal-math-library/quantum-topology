/-
The braiding of free modules over the functions on a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeFactsBare
import Canon.TensorCat.Gauging.DeEquivariantization
import Canon.TensorCat.Gauging.EquivariantBraiding

/-!
# Braidings of free modules

Let `A` be a commutative algebra in a braided monoidal category. A module `W` whose monodromy with
`A` is an automorphism of `A` is exchanged with a free module through this automorphism, and the
exchange is compatible with the products of free modules.

* `Published5.braiding_nuB`: this compatibility.
* `Published5.exists_isInducedBraiding`: the braiding of equivariant objects of a
  de-equivariantization on homogeneous parts.
-/

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat FreeFactsBare
open TensorCat.Gauging (braidedViaCenter centralFunctorOfBraided)

variable {D : Type u₁} [Category.{v₁} D]

/-- Three squares and a triangle, side by side. -/
theorem comp_squares {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ Z : D} {p₀ : X₀ ⟶ Y₀} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    {p₃ : X₃ ⟶ Y₃} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {a' : Y₀ ⟶ Y₁} {b' : Y₁ ⟶ Y₂}
    {c' : Y₂ ⟶ Y₃} (ha : p₀ ≫ a' = a ≫ p₁) (hb : b ≫ p₂ = p₁ ≫ b') (hc : c ≫ p₃ = p₂ ≫ c')
    {f : Y₃ ⟶ Z} {f' : X₃ ⟶ Z} (hf : p₃ ≫ f = f') :
    p₀ ≫ (a' ≫ b' ≫ c') ≫ f = a ≫ b ≫ c ≫ f' := by
  rw [← hf, reassoc_of% hc, reassoc_of% hb, ← reassoc_of% ha]
  simp only [Category.assoc]

variable [MonoidalCategory D] [BraidedCategory D]

section Algebra

variable {A W X : D} [MonObj A] {s : A ⊗ W ⟶ W} {j : W ⟶ A ⊗ X}

/-- Let the monodromy of `A` with a module `W` act as the inverse of the automorphism `e` of `A`.
The right action of `A` on `W` is the left action after the braiding and after `e`. -/
theorem ra_eq_of_monodromy (hA : (β_ A A).inv ≫ MonObj.mul = MonObj.mul) {e : A ≅ A}
    (hj : s ≫ j = A ◁ j ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X)
    (hW : (β_ A W).hom ≫ (β_ W A).hom ≫ s = e.inv ▷ W ≫ s) :
    j ▷ A ≫ ra A (fun U => (β_ A U).inv) X = W ◁ e.hom ≫ (β_ W A).hom ≫ s ≫ j := by
  have h1 : ra A (fun U => (β_ A U).inv) X =
      (β_ A (A ⊗ X)).inv ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X := by
    rw [ra, BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, hA]
  have h2 : (β_ A W).inv ≫ s = W ◁ e.hom ≫ (β_ W A).hom ≫ s := by
    rw [Iso.inv_comp_eq, ← BraidedCategory.braiding_naturality_left_assoc, hW,
      hom_inv_whiskerRight_assoc]
  rw [h1, BraidedCategory.braiding_inv_naturality_left_assoc, ← hj, reassoc_of% h2]

/-- The product of free modules and the braiding of a module `W` with a free module. -/
theorem braiding_nuB {r : A ⟶ A} (hj : s ≫ j = A ◁ j ≫ (α_ A A X).inv ≫ MonObj.mul ▷ X)
    (hr : j ▷ A ≫ ra A (fun U => (β_ A U).inv) X = W ◁ r ≫ (β_ W A).hom ≫ s ≫ j) (Y : D) :
    j ▷ (A ⊗ Y) ≫ nuB A (fun U => (β_ A U).inv) X Y ≫ A ◁ (β_ X Y).hom =
      (β_ W (A ⊗ Y)).hom ≫ r ▷ Y ▷ W ≫ (A ⊗ Y) ◁ j ≫ nuB A (fun U => (β_ A U).inv) Y X := by
  have h1 : (β_ (A ⊗ X) Y).hom ≫ (α_ Y A X).inv ≫ (β_ A Y).inv ▷ X ≫ (α_ A Y X).hom =
      (α_ A X Y).hom ≫ A ◁ (β_ X Y).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp
  have h2 : (A ⊗ Y) ◁ j ≫ nuB A (fun U => (β_ A U).inv) Y X =
      (α_ A Y W).hom ≫ A ◁ (Y ◁ j ≫ (α_ Y A X).inv ≫ (β_ A Y).inv ▷ X ≫ (α_ A Y X).hom) ≫
        (α_ A A (Y ⊗ X)).inv ≫ MonObj.mul ▷ (Y ⊗ X) := by
    rw [nuB, ra]
    monoidal
  have h3 : j ▷ (A ⊗ Y) ≫ nuB A (fun U => (β_ A U).inv) X Y =
      (α_ W A Y).inv ≫ (W ◁ r ≫ (β_ W A).hom ≫ s ≫ j) ▷ Y ≫ (α_ A X Y).hom := by
    rw [← hr, nuB, associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
  have h4 : A ◁ (β_ W Y).hom ≫
        A ◁ (Y ◁ j ≫ (α_ Y A X).inv ≫ (β_ A Y).inv ▷ X ≫ (α_ A Y X).hom) =
      A ◁ (j ▷ Y ≫ (α_ A X Y).hom ≫ A ◁ (β_ X Y).hom) := by
    rw [← whiskerLeft_comp, ← h1, BraidedCategory.braiding_naturality_left_assoc]
  have h5 : A ◁ A ◁ (β_ X Y).hom ≫ (α_ A A (Y ⊗ X)).inv ≫ MonObj.mul ▷ (Y ⊗ X) =
      (α_ A A (X ⊗ Y)).inv ≫ MonObj.mul ▷ (X ⊗ Y) ≫ A ◁ (β_ X Y).hom := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  rw [reassoc_of% h3, h2, hj, ← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h4]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [h5]
  monoidal

end Algebra

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [IsIdempotentComplete D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {ι : Rep.FinDim k G ⥤ D} [ι.Braided]

attribute [local instance] CentralFunctor.tensorCategory braidedViaCenter in
/-- On a homogeneous part of the first factor, the braiding of equivariant objects of a
de-equivariantization is induced by the braiding of `D`, followed by the equivariant structure. -/
theorem exists_isInducedBraiding {hι : IsTensorFunctor k ι}
    {S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)}
    (hS : IsDeEquivariantization ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D)
      (hι := hι) S)
    {b : BraidedCategory (Equivariant (centralFunctorOfBraided ι).deEquivAction)}
    (hb : S.IsEquivariantBraiding (hS.action_eq ▸ b)) {g : G}
    {W : Mod D (centralFunctorOfBraided ι).regularAlgebra.X} (hW : S.grading.component g W)
    {X : Equivariant (centralFunctorOfBraided ι).deEquivAction} (j : W ⟶ X.obj)
    (Y : Equivariant (centralFunctorOfBraided ι).deEquivAction) :
    ∃ c : W ⊗ Y.obj ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj Y.obj ⊗ W,
      IsInducedBraiding ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) (hι := hι) g W
          Y.obj c ∧
        j ▷ Y.obj ≫ (b.braiding X Y).hom.1 = c ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j := by
  obtain ⟨grading, action, braiding, h1, h2, h3, h4, h5, h6, h7, h8⟩ := S
  have h := hS.action_eq
  change action = _ at h
  subst h
  exact ⟨_, hS.braiding_eq g W hW Y.obj, (hb X Y g W hW j).trans (congrArg (· ≫ _)
    ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _))).symm⟩

end Published5
