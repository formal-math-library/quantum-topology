import Canon.Lemmas.MainEquivalence.Kernels.OppositeFunctors
import Canon.Lemmas.MainEquivalence.Kernels.PulledValues

/-!
# Products of maps from values of composites

Maps from the values of a composite of three monoidal functors have products.  Their laws are laws
for the products of the maps from the values of the last functor.

## Main result

* `CategoryTheory.tensor_comp_of_comap`
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

attribute [local instance] Functor.monoidalOp

variable {C 𝒱 𝒬 𝒮 𝒮₁ 𝒮₂ 𝒟 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒬] [MonoidalCategory 𝒬] [Category* 𝒮] [MonoidalCategory 𝒮]
  [Category* 𝒮₁] [MonoidalCategory 𝒮₁] [Category* 𝒮₂] [MonoidalCategory 𝒮₂] [Category* 𝒟]
  {𝒦₁ : 𝒮₁ ⥤ 𝒟} {𝒦₂ : 𝒮₂ ⥤ 𝒟} {m : ValueTensor 𝒦₁} (t : m.CrossTensor 𝒦₂) {E : 𝒬 ⥤ 𝒱}
  [E.Monoidal] {N : 𝒱 ⥤ C} [N.Monoidal] {W : Cᵒᵖ ⥤ 𝒮} [W.Monoidal] {L : 𝒮 ⥤ 𝒮₁} [L.Monoidal]
  {G : 𝒬ᵒᵖ ⥤ 𝒮₂} [G.Monoidal] {q q' : 𝒬}

/-- **Products of maps from values of composites**, as products of maps from values of `𝒦₁`. -/
theorem tensor_comp_of_comap
    {x : 𝒦₁.obj (L.obj (W.obj (op (N.obj (E.obj q))))) ⟶ 𝒦₂.obj (G.obj (op q))}
    {y : 𝒦₁.obj (L.obj (W.obj (op (N.obj (E.obj q'))))) ⟶ 𝒦₂.obj (G.obj (op q'))}
    {z : 𝒦₁.obj (L.obj (W.obj (op (N.obj (E.obj (q ⊗ q')))))) ⟶ 𝒦₂.obj (G.obj (op (q ⊗ q')))}
    (h : (t.comap (W ⋙ L) G).tensor x y =
      ((W ⋙ L) ⋙ 𝒦₁).map (μ (E ⋙ N).op (op q) (op q')) ≫ z) :
    t.tensor x y ≫ 𝒦₂.map (μ G (op q) (op q')) =
      𝒦₁.map (μ ((N.op ⋙ W) ⋙ L) (op (E.obj q)) (op (E.obj q')) ≫
        ((N.op ⋙ W) ⋙ L).map (δ E q q').op) ≫ z := by
  have h₁ : μ ((N.op ⋙ W) ⋙ L) (op (E.obj q)) (op (E.obj q')) ≫
      ((N.op ⋙ W) ⋙ L).map (δ E q q').op = μ (W ⋙ L) (op (N.obj (E.obj q)))
        (op (N.obj (E.obj q'))) ≫ (W ⋙ L).map (μ (E ⋙ N).op (op q) (op q')) := by
    change (μ L _ _ ≫ L.map (μ W _ _ ≫ W.map (δ N _ _).op)) ≫ _ =
      (μ L _ _ ≫ L.map (μ W _ _)) ≫ (W ⋙ L).map (δ (E ⋙ N) q q').op
    rw [Functor.OplaxMonoidal.comp_δ]
    simp
  have h₂ : 𝒦₁.map (μ (W ⋙ L) (op (N.obj (E.obj q))) (op (N.obj (E.obj q')))) ≫
      𝒦₁.map (δ (W ⋙ L) _ _) = 𝟙 _ := by
    rw [← 𝒦₁.map_comp, Functor.Monoidal.μ_δ, 𝒦₁.map_id]
  rw [h₁, 𝒦₁.map_comp, Category.assoc]
  exact ((reassoc_of% h₂) _).symm.trans (congrArg (_ ≫ ·) h)

end CategoryTheory
