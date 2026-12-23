import Canon.Lemmas.MainEquivalence.Kernels.PairingProducts

/-!
# Vectors and pairings

Let `V` be a symmetric monoidal category, for example of representations.  A pair of vectors of a
product of labels, with value one under the product of the pairings, gives a vector of the same
product of pairs of values, with value one for the pairings of the values.

## Main result

* `MainEquivalence.map_comp_pairing_eq_id`: vectors with value one.
-/

open CategoryTheory MonoidalCategory BraidRep
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Category* D]
  [MonoidalCategory D] {F : C × C ⥤ D} [F.Monoidal] {G : C ⥤ D} [G.Monoidal]

/-- **Vectors with value one**: a pair of vectors on which the product of the pairings is one is a
vector on which the product of the pairings of the values is one. -/
theorem map_comp_pairing_eq_id (ξ : F ⟶ tensor C ⋙ G) [NatTrans.IsMonoidal ξ] {A B : C × C}
    {a : (tensor C).obj A ⟶ 𝟙_ C} {b : (tensor C).obj B ⟶ 𝟙_ C} {n : ℕ}
    {v : 𝟙_ (C × C) ⟶ A ⊗ tensorPow B n}
    (hv : ε (tensor C) ≫ (tensor C).map v ≫ δ (tensor C) _ _ ≫
      (a ⊗ₘ functionPower (tensor C) b n) ≫ (λ_ _).hom = 𝟙 _) :
    ε F ≫ F.map v ≫ δ F _ _ ≫ ((ξ.app A ≫ G.map a ≫ η G) ⊗ₘ
      functionPower F (ξ.app B ≫ G.map b ≫ η G) n) ≫ (λ_ _).hom = 𝟙 _ := by
  have hb : functionPower (tensor C ⋙ G) (G.map b ≫ η G) n =
      G.map (functionPower (tensor C) b n) ≫ η G := functionPower_comp (F := tensor C) b G n
  have h₁ : ε F ≫ ξ.app _ = ε (tensor C ⋙ G) := NatTrans.IsMonoidal.unit (τ := ξ)
  have h₂ := app_comp_functionProduct ξ (G.map a ≫ η G)
    (functionPower (tensor C ⋙ G) (G.map b ≫ η G) n)
  rw [hb, functionProduct_comp] at h₂
  rw [app_comp_functionPower, hb]
  refine (congrArg (fun x => ε F ≫ F.map v ≫ x) h₂).trans ?_
  rw [ξ.naturality_assoc, reassoc_of% h₁, comp_ε, Category.assoc]
  have h₃ := congrArg (fun x => ε G ≫ G.map x ≫ η G) hv
  simpa [functionProduct] using h₃

end MainEquivalence

end
