import Canon.Lemmas.Links3.TensorCat.SixjMonoidal
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Direct sums of families of vector spaces

In the category of a system of 6j-symbols finitely many objects have a direct sum, which is taken
label by label.
-/

open CategoryTheory Limits

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- A finite sum of morphisms acts on vectors term by term. -/
theorem sum_apply {A B : D.Cat} {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) (a : M)
    (x : A.space a) : (∑ i ∈ s, f i) a x = ∑ i ∈ s, f i a x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

/-- The direct sum of finitely many objects: at each label the product of their vector spaces. -/
def sumObj {n : ℕ} (f : Fin n → D.Cat) : D.Cat where
  space a := ∀ j, (f j).space a

/-- The direct sum with its inclusions and projections. -/
def sumBicone {n : ℕ} (f : Fin n → D.Cat) : Bicone f where
  pt := sumObj f
  π j _ := LinearMap.proj j
  ι j a := LinearMap.single k (fun j => (f j).space a) j
  ι_π i j := by
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      exact funext fun a => LinearMap.ext fun x =>
        Pi.single_eq_same (M := fun j => (f j).space a) i x
    · rw [dif_neg h]
      exact funext fun a => LinearMap.ext fun x =>
        Pi.single_eq_of_ne (M := fun j => (f j).space a) (Ne.symm h) x

/-- Finitely many objects have a direct sum. -/
instance hasFiniteBiproducts : HasFiniteBiproducts D.Cat :=
  ⟨fun _ => ⟨fun f => hasBiproduct_of_total (sumBicone f) <|
    funext fun a => LinearMap.ext fun x => (sum_apply _ _ a x).trans (Finset.univ_sum_single x)⟩⟩

end Published3.SixjSymbols
