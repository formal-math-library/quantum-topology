import Canon.Lemmas.MainEquivalence.LinearFunctions.Products
import Mathlib.CategoryTheory.Retract

/-!
# Symmetric algebras as summands

Where natural numbers other than zero are invertible, the mean over the permutations of the factors
makes the symmetric algebra of an object a direct summand of the sum of its tensor powers.  Objects
with universal arrows out of direct summands of a sum are direct summands too.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Lurie, Higher algebra, Section 3.1.3; Guthmann, The tricategory of formal composites and
its strictification, arXiv:1903.05777, Definition 2.3.4; Chmutov, Duzhin, Mostovoy, Introduction to
Vassiliev Knot Invariants, arXiv:1103.5628.

## Main results

* `MainEquivalence.IsSymmetricAlgebra.nonempty_retract`: a symmetric algebra is a summand.
* `MainEquivalence.nonempty_retract_of_isUniversalArrowTo`: summands after universal arrows.
-/

open CategoryTheory MonoidalCategory Limits BraidRep SatakeTheory.CoarseFunctor

namespace MainEquivalence

universe v v' u u'

/-- **A symmetric algebra is a direct summand** of the sum of the tensor powers. -/
theorem IsSymmetricAlgebra.nonempty_retract {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [HasColimitsOfShape (Discrete ℕ) C] {D : Type u'}
    [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] {F : C ⥤ D} [F.Braided] {N b : C}
    {α : F.obj N ⟶ 𝟙_ D} {β : F.obj b ⟶ 𝟙_ D} (hn : ∀ n : ℕ, n ≠ 0 → ∀ X : C, IsIso (n • 𝟙 X))
    (h : IsSymmetricAlgebra F α β) : Nonempty (Retract b (∐ fun m : ℕ => tensorPow N m)) := by
  obtain ⟨w, -, hw, hu⟩ := h
  have hc (m : ℕ) (X : C) := hn _ (Fintype.card_ne_zero (α := Equiv.Perm (Fin m))) X
  obtain ⟨i, hi, -⟩ := hu (fun m => (∑ σ, (permPow N m σ).hom) ≫ Sigma.ι _ m ≫
    inv (Fintype.card (Equiv.Perm (Fin m)) • 𝟙 _)) fun m τ => by
      rw [← Category.assoc, Preadditive.comp_sum]
      refine congrArg (· ≫ _) (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_)
      exact congrArg Iso.hom (map_mul (permPow N m) σ τ).symm
  refine ⟨⟨i, Sigma.desc w, (hu w hw).unique (fun m => ?_) fun m => Category.comp_id _⟩⟩
  have hv : inv (Fintype.card (Equiv.Perm (Fin m)) • 𝟙 (∐ fun m : ℕ => tensorPow N m)) ≫
      Sigma.desc w = Sigma.desc w ≫ inv (Fintype.card (Equiv.Perm (Fin m)) • 𝟙 b) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simp
  rw [← Category.assoc, hi, Category.assoc, Category.assoc, hv, Sigma.ι_desc_assoc,
    ← Category.assoc, IsIso.comp_inv_eq, Preadditive.sum_comp,
    Finset.sum_congr rfl fun σ _ => hw m σ]
  simp

/-- **Direct summands of a sum**, after universal arrows. -/
theorem nonempty_retract_of_isUniversalArrowTo {C S : Type*} [Category* C] [Category* S] {p : S ⥤ C}
    {I : Type*} [HasColimitsOfShape (Discrete I) C] [HasColimitsOfShape (Discrete I) S] {b : C}
    {B : I → C} (r : Retract b (∐ B)) {E : S} {η : b ⟶ p.obj E} (hη : p.IsUniversalArrowTo η)
    {G : I → S} {u : ∀ i, B i ⟶ p.obj (G i)} (hu : ∀ i, p.IsUniversalArrowTo (u i)) :
    Nonempty (Retract E (∐ G)) := by
  obtain ⟨i, hi⟩ := (hη _).2 (r.i ≫ Sigma.desc fun j => u j ≫ p.map (Sigma.ι G j))
  choose ρ hρ using fun j => (hu j _).2 (Sigma.ι B j ≫ r.r ≫ η)
  simp only at hi hρ
  refine ⟨⟨i, Sigma.desc ρ, (hη _).1 ?_⟩⟩
  have h : (Sigma.desc fun j => u j ≫ p.map (Sigma.ι G j)) ≫ p.map (Sigma.desc ρ) = r.r ≫ η :=
    Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_desc_assoc, Category.assoc, ← p.map_comp, Sigma.ι_desc, hρ]
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id]
  rw [← Category.assoc, hi, Category.assoc, h, r.retract_assoc, Category.comp_id]

end MainEquivalence
