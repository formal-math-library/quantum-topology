import Canon.Lemmas.CategoryTheory.TensorBraided

/-!
# Pairs in braided categories

## Main definitions

* `MainEquivalence.pairBraiding`: pairs are braided entry by entry.
* `CategoryTheory.Functor.prodTensorBraided`: the functor `(U, W) ↦ F U ⊗ G W` is braided.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [BraidedCategory D] [Category* E] [MonoidalCategory E] [SymmetricCategory E]

variable (C D) in
/-- **Pairs are braided** entry by entry. -/
@[instance_reducible]
def MainEquivalence.pairBraiding : BraidedCategory (C × D) where
  braiding U W := (β_ U.1 W.1).prod (β_ U.2 W.2)

attribute [local instance] MainEquivalence.pairBraiding

namespace CategoryTheory

/-- **Products of values** of braided functors to a symmetric monoidal category are braided. -/
@[instance_reducible]
def Functor.prodTensorBraided (F : C ⥤ E) (G : D ⥤ E) [F.Braided] [G.Braided] :
    (F.prod G ⋙ tensor E).Braided where
  braided X Y := by
    change (tensorμ _ _ _ _ ≫ (μ F _ _ ⊗ₘ μ G _ _)) ≫ (F.map (β_ _ _).hom ⊗ₘ G.map (β_ _ _).hom) =
      (β_ _ _).hom ≫ tensorμ _ _ _ _ ≫ (μ F _ _ ⊗ₘ μ G _ _)
    rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
      Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom, tensorμ_braiding_assoc]

end CategoryTheory
