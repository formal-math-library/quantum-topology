/-
The tensor product of a finite tensor category is associative as a composite of regular bimodule
categories.
-/
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.BimoduleBalancedAction
import Canon.TensorCat.TC.Adjunction

/-!
# The associator of the regular bimodule category

* `TensorCat.RegularAssociator.isAssociator_regular`: the identity of `C` is the associativity
  equivalence of the tensor product, taken as the four composites.
-/

noncomputable section

namespace TensorCat.RegularAssociator

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- The associator of `C`, as a family of isomorphisms. -/
def associatorFamily (a b c : C.carrier) : (a ⊗ b) ⊗ c ≅ a ⊗ b ⊗ c := α_ a b c

open BimoduleCategory in
/-- The identity functor of `C` matches the two ways of composing the tensor product with itself. -/
theorem isAssociator_regular :
    FinBimodCat.Composite.IsAssociator (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) (𝟙 (FinBimodCat.regular C)) := by
  refine ⟨(FinBimodCat.Composite.leftUnit _).isBimoduleBalanced,
    (FinBimodCat.Composite.leftUnit _).isBimoduleBalanced,
    (FinBimodCat.Composite.leftUnit _).isBimoduleBalanced,
    (FinBimodCat.Composite.leftUnit _).isBimoduleBalanced,
    associatorFamily C, ?_, ?_, ?_, ?_, ?_⟩
  · intro (a₁ : C.carrier) (a₂ : C.carrier) (a₃ : C.carrier) (a₄ : C.carrier) (m : C.carrier)
      (m' : C.carrier) (f : a₁ ⟶ a₂) (g : a₃ ⟶ a₄) (h : m ⟶ m')
    change ((f ▷ a₃ ≫ a₂ ◁ g) ▷ m ≫ (a₂ ⊗ a₄) ◁ h) ≫ (α_ a₂ a₄ m').hom =
      (α_ a₁ a₃ m).hom ≫ f ▷ (a₃ ⊗ m) ≫ a₂ ◁ (g ▷ m ≫ a₄ ◁ h)
    simp
  · intro (a : C.carrier) (b : C.carrier) (a' : C.carrier) (m : C.carrier)
    exact MonoidalCategory.pentagon a b a' m
  · intro (a : C.carrier) (a' : C.carrier) (c : C.carrier) (m : C.carrier)
    change ((α_ a a' c).inv ▷ m ≫ (α_ (a ⊗ a') c m).hom) ≫ (α_ a a' (c ⊗ m)).hom =
      (α_ a (a' ⊗ c) m).hom ≫ a ◁ (α_ a' c m).hom
    simp
  · intro (b : C.carrier) (a : C.carrier) (a' : C.carrier) (m : C.carrier)
    change ((α_ b a a').hom ▷ m ≫ (α_ b (a ⊗ a') m).hom) ≫ 𝟙 _ ≫ b ◁ (α_ a a' m).hom =
      (α_ (b ⊗ a) a' m).hom ≫ (α_ b a (a' ⊗ m)).hom
    simp
  · intro (a : C.carrier) (a' : C.carrier) (m : C.carrier) (d : C.carrier)
    change (α_ (a ⊗ a') m d).inv ≫ 𝟙 _ ≫ (α_ a a' m).hom ▷ d =
      (α_ a a' (m ⊗ d)).hom ≫ a ◁ (α_ a' m d).inv ≫ (α_ a (a' ⊗ m) d).inv
    simp

end TensorCat.RegularAssociator

end
