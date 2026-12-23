import Canon.TensorCat.Unitary

/-!
# One object with a swapping adjoint

The category `TensorCat.SwapPair` has one object, whose endomorphisms are the pairs of complex
numbers with the product taken entry by entry. Its dagger conjugates the two entries and swaps
them. For `f = (1, 0)` it gives `f† ∘ f = 0`: a dagger category with one object satisfies the
positivity law of C*-categories, every `f† ∘ f` being of that form already, without `f† ∘ f = 0`
forcing `f = 0`.

## Main definitions

* `TensorCat.SwapPair`: the category with one object, with its dagger.
-/

namespace TensorCat

open CategoryTheory

/-- The one object of the category whose endomorphisms are the pairs of complex numbers. -/
inductive SwapPair
  /-- The object. -/
  | pt

namespace SwapPair

/-- The endomorphisms of the object are the pairs of complex numbers, and composition is the
product entry by entry. -/
instance : Category SwapPair where
  Hom _ _ := ℂ × ℂ
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

instance : Preadditive SwapPair where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℂ × ℂ))
  add_comp _ _ _ f f' g := @add_mul (ℂ × ℂ) _ _ _ f f' g
  comp_add _ _ _ f g g' := @mul_add (ℂ × ℂ) _ _ _ f g g'

instance : Linear ℂ SwapPair where
  homModule _ _ := inferInstanceAs (Module ℂ (ℂ × ℂ))
  smul_comp _ _ _ r f g := @smul_mul_assoc ℂ (ℂ × ℂ) _ _ _ r f g
  comp_smul _ _ _ f r g := @mul_smul_comm ℂ (ℂ × ℂ) _ _ _ r f g

/-- A morphism of the category, as the pair of complex numbers it is. -/
def toPair {a b : SwapPair} (f : a ⟶ b) : ℂ × ℂ := f

/-- The pair `c` of complex numbers as a morphism. -/
def ofPair (a b : SwapPair) (c : ℂ × ℂ) : a ⟶ b := c

/-- The dagger conjugates the two entries of a pair and swaps them. -/
instance : DaggerCategory SwapPair where
  dagger :=
    { toFun := fun c : ℂ × ℂ => (starRingEnd ℂ c.2, starRingEnd ℂ c.1)
      map_add' := fun c d => by
        change (starRingEnd ℂ (c.2 + d.2), starRingEnd ℂ (c.1 + d.1)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun r c => by
        change (starRingEnd ℂ (r * c.2), starRingEnd ℂ (r * c.1)) = _
        rw [map_mul, map_mul]
        rfl }
  dagger_comp f g := by
    change (starRingEnd ℂ ((toPair f).2 * (toPair g).2),
      starRingEnd ℂ ((toPair f).1 * (toPair g).1)) =
        (starRingEnd ℂ (toPair g).2 * starRingEnd ℂ (toPair f).2,
          starRingEnd ℂ (toPair g).1 * starRingEnd ℂ (toPair f).1)
    rw [map_mul, map_mul, mul_comm (starRingEnd ℂ (toPair f).2),
      mul_comm (starRingEnd ℂ (toPair f).1)]
  dagger_dagger f := by
    change (starRingEnd ℂ (starRingEnd ℂ (toPair f).1),
      starRingEnd ℂ (starRingEnd ℂ (toPair f).2)) = toPair f
    rw [Complex.conj_conj, Complex.conj_conj]

end SwapPair

end TensorCat
