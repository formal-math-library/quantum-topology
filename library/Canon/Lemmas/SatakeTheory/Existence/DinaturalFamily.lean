import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Dinatural families from simple objects

In a category in which every object is a finite sum of objects of one family, a dinatural family of
maps out of a biadditive functor of two variables, one of them contravariant, is determined by its
values on that family, and can be prescribed there.  So its coend is a sum over that family.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definitions 1.1.1 and 1.1.6 (arXiv v5);
Lentner, Mierach, Schweigert, Sommerhäuser, Hochschild Cohomology, Modular Tensor Categories, and
Mapping Class Groups I, arXiv:2003.06527.

## Main definitions and results

* `SatakeTheory.IsBiadditive E`: a functor of two variables is additive in each.
* `SatakeTheory.IsBiadditive.hom_ext`: maps out of a value are known on summands.
* `SatakeTheory.IsBiadditive.exists_dinatural`: dinatural families.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] {Λ : Type w} {V : Λ → C}

/-- A functor of two variables, contravariant in the first one, is additive in each of them. -/
structure IsBiadditive (E : Cᵒᵖ × C ⥤ D) : Prop where
  map_add_left {A B : C} (U : C) (f g : A ⟶ B) :
    E.map ((f + g).op ×ₘ 𝟙 U) = E.map (f.op ×ₘ 𝟙 U) + E.map (g.op ×ₘ 𝟙 U)
  map_add_right {A B : C} (U : Cᵒᵖ) (f g : A ⟶ B) :
    E.map (𝟙 U ×ₘ (f + g)) = E.map (𝟙 U ×ₘ f) + E.map (𝟙 U ×ₘ g)

namespace IsBiadditive

variable {E : Cᵒᵖ × C ⥤ D} (hE : IsBiadditive E)

include hE

theorem map_sum_left {A B : C} (U : C) {I : Type*} [Fintype I] (f : I → (A ⟶ B)) :
    E.map ((∑ i, f i).op ×ₘ 𝟙 U) = ∑ i, E.map ((f i).op ×ₘ 𝟙 U) :=
  map_sum (AddMonoidHom.mk' (fun f : A ⟶ B => E.map (f.op ×ₘ 𝟙 U)) (hE.map_add_left U)) f _

theorem map_sum_right {A B : C} (U : Cᵒᵖ) {I : Type*} [Fintype I] (f : I → (A ⟶ B)) :
    E.map (𝟙 U ×ₘ (∑ i, f i)) = ∑ i, E.map (𝟙 U ×ₘ f i) :=
  map_sum (AddMonoidHom.mk' (fun f : A ⟶ B => E.map (𝟙 U ×ₘ f)) (hE.map_add_right U)) f _

/-- **Maps out of a value are known on summands** of the two variables. -/
theorem hom_ext {A B : C} {I J : Type*} [Fintype I] [Fintype J] {X : I → C} {Y : J → C}
    {j : ∀ i, X i ⟶ A} {q : ∀ i, A ⟶ X i} (h : ∑ i, q i ≫ j i = 𝟙 A) {j' : ∀ i, Y i ⟶ B}
    {q' : ∀ i, B ⟶ Y i} (h' : ∑ i, q' i ≫ j' i = 𝟙 B) {K : D} {φ ψ : E.obj (op B, A) ⟶ K}
    (e : ∀ i' i, E.map ((q' i').op ×ₘ j i) ≫ φ = E.map ((q' i').op ×ₘ j i) ≫ ψ) : φ = ψ := by
  have e₀ : ∑ i', ∑ i, E.map ((j' i').op ×ₘ q i) ≫ E.map ((q' i').op ×ₘ j i) =
      𝟙 (E.obj (op B, A)) := by
    have e' : ∀ i' i, E.map ((j' i').op ×ₘ q i) ≫ E.map ((q' i').op ×ₘ j i) =
        E.map ((q' i' ≫ j' i').op ×ₘ 𝟙 A) ≫ E.map (𝟙 (op B) ×ₘ (q i ≫ j i)) := fun i' i => by
      rw [← E.map_comp, ← E.map_comp]
      simp
    simp_rw [e', ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← hE.map_sum_left,
      ← hE.map_sum_right, h, h']
    rw [← E.map_comp, ← E.map_id]
    simp
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← e₀]
  simp_rw [Preadditive.sum_comp, Category.assoc, e]

/-- **Dinatural families** are given by their members on objects of which all others are sums. -/
theorem exists_dinatural (hV : ∀ W : C, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ W)
      (q : ∀ i, W ⟶ V (s i)), ∑ i, q i ≫ j i = 𝟙 W) {K : D} (κ : ∀ l, E.obj (op (V l), V l) ⟶ K)
    (hκ : ∀ {l m} (c : V m ⟶ V l),
      E.map (c.op ×ₘ 𝟙 (V m)) ≫ κ m = E.map (𝟙 (op (V l)) ×ₘ c) ≫ κ l) :
    ∃ ι : ∀ W, E.obj (op W, W) ⟶ K,
      (∀ {A B : C} (f : A ⟶ B), E.map (f.op ×ₘ 𝟙 A) ≫ ι A = E.map (𝟙 (op B) ×ₘ f) ≫ ι B) ∧
        ∀ l, ι (V l) = κ l := by
  choose n s j q hjq using hV
  let ι : ∀ W, E.obj (op W, W) ⟶ K := fun W => ∑ i, E.map ((j W i).op ×ₘ q W i) ≫ κ (s W i)
  have key : ∀ {W : C} {l m} (a : W ⟶ V l) (b : V m ⟶ W),
      E.map (a.op ×ₘ b) ≫ ι W = E.map (𝟙 (op (V l)) ×ₘ (b ≫ a)) ≫ κ l := by
    intro W l m a b
    have e : ∀ i, E.map (a.op ×ₘ b) ≫ E.map ((j W i).op ×ₘ q W i) ≫ κ (s W i) =
        E.map (𝟙 (op (V l)) ×ₘ (b ≫ (q W i ≫ j W i) ≫ a)) ≫ κ l := fun i => by
      have e' : E.map (a.op ×ₘ b) ≫ E.map ((j W i).op ×ₘ q W i) =
          E.map (𝟙 (op (V l)) ×ₘ (b ≫ q W i)) ≫ E.map ((j W i ≫ a).op ×ₘ 𝟙 (V (s W i))) := by
        rw [← E.map_comp, ← E.map_comp]
        simp
      rw [reassoc_of% e', hκ, ← Category.assoc, ← E.map_comp]
      simp
    simp_rw [ι, Preadditive.comp_sum, e, ← Preadditive.sum_comp, ← hE.map_sum_right,
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, hjq, Category.id_comp]
  refine ⟨ι, fun {A B} f => hE.hom_ext (hjq A) (hjq B) fun i' i => ?_, fun l => ?_⟩
  · have e₁ : E.map ((q B i').op ×ₘ j A i) ≫ E.map (f.op ×ₘ 𝟙 A) =
        E.map ((f ≫ q B i').op ×ₘ j A i) := by
      rw [← E.map_comp]
      simp
    have e₂ : E.map ((q B i').op ×ₘ j A i) ≫ E.map (𝟙 (op B) ×ₘ f) =
        E.map ((q B i').op ×ₘ (j A i ≫ f)) := by
      rw [← E.map_comp]
      simp
    rw [reassoc_of% e₁, reassoc_of% e₂, key, key, Category.assoc]
  · have h : E.map (𝟙 (op (V l)) ×ₘ 𝟙 (V l)) = 𝟙 _ := E.map_id _
    have := key (𝟙 (V l)) (𝟙 (V l))
    rwa [op_id, Category.id_comp, h, Category.id_comp, Category.id_comp] at this

end IsBiadditive

end SatakeTheory
