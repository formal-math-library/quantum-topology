/-
Orthogonal idempotents of the unit object and the simple objects.
-/
import Canon.Lemmas.TensorCat.Component
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# A decomposition of the identity of the unit object and the simple objects

Let `p i` be finitely many endomorphisms of the unit object of a monoidal category with
additive tensor product, pairwise orthogonal and with sum the identity: the idempotents of a
decomposition of the unit object into a direct sum.  Every simple object is fixed from the
left by exactly one of them (`TensorCat.existsUnique_whiskerRight_eq_id`) and from the right
by exactly one of them (`TensorCat.existsUnique_whiskerLeft_eq_id`): it lies in exactly one of
the component subcategories (`TensorCat.existsUnique_componentSubcategory`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]
  [MonoidalPreadditive C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Finitely many endomorphisms of a simple object, pairwise orthogonal and with sum the
identity: exactly one of them is the identity, and the others are zero. -/
theorem existsUnique_eq_id_of_orthogonal {ι : Type*} [Fintype ι] {X : C} [Simple X]
    (a : ι → (X ⟶ X)) (horth : ∀ i j, i ≠ j → a i ≫ a j = 0) (hsum : ∑ i, a i = 𝟙 X) :
    ∃! i, a i = 𝟙 X := by
  classical
  have hex : ∃ i, a i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply id_nonzero X
    rw [← hsum]
    exact Finset.sum_eq_zero fun i _ => hall i
  obtain ⟨i₀, hi₀⟩ := hex
  have : IsIso (a i₀) := isIso_of_hom_simple hi₀
  have hzero : ∀ j, j ≠ i₀ → a j = 0 := fun j hj =>
    (cancel_epi (a i₀)).1 (by rw [horth i₀ j (Ne.symm hj), comp_zero])
  have hone : a i₀ = 𝟙 X := by
    rw [← hsum, Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj)
      fun h => absurd (Finset.mem_univ _) h]
  refine ⟨i₀, hone, fun j hj => ?_⟩
  by_contra hne
  exact id_nonzero X (hj.symm.trans (hzero j hne))

/-- For finitely many endomorphisms `p i` of the unit object, pairwise orthogonal and with sum
the identity, exactly one of them acts on a simple object from the left as the identity. -/
theorem existsUnique_whiskerRight_eq_id {ι : Type*} [Fintype ι] (p : ι → (𝟙_ C ⟶ 𝟙_ C))
    (horth : ∀ i j, i ≠ j → p i ≫ p j = 0) (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) (X : C) [Simple X] :
    ∃! i, p i ▷ X = 𝟙 (𝟙_ C ⊗ X) := by
  have hiff : ∀ i, p i ▷ X = 𝟙 (𝟙_ C ⊗ X) ↔ (λ_ X).inv ≫ p i ▷ X ≫ (λ_ X).hom = 𝟙 X := by
    intro i
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      rw [← cancel_epi (λ_ X).inv, ← cancel_mono (λ_ X).hom]
      simpa using h
  have key := existsUnique_eq_id_of_orthogonal
    (fun i => (λ_ X).inv ≫ p i ▷ X ≫ (λ_ X).hom)
    (fun i j hij => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, horth i j hij, MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero])
    (by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, hsum]
      simp)
  obtain ⟨i, hi, huniq⟩ := key
  exact ⟨i, (hiff i).2 hi, fun j hj => huniq j ((hiff j).1 hj)⟩

/-- For finitely many endomorphisms `p i` of the unit object, pairwise orthogonal and with sum
the identity, exactly one of them acts on a simple object from the right as the identity. -/
theorem existsUnique_whiskerLeft_eq_id {ι : Type*} [Fintype ι] (p : ι → (𝟙_ C ⟶ 𝟙_ C))
    (horth : ∀ i j, i ≠ j → p i ≫ p j = 0) (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) (X : C) [Simple X] :
    ∃! i, X ◁ p i = 𝟙 (X ⊗ 𝟙_ C) := by
  have hiff : ∀ i, X ◁ p i = 𝟙 (X ⊗ 𝟙_ C) ↔ (ρ_ X).inv ≫ X ◁ p i ≫ (ρ_ X).hom = 𝟙 X := by
    intro i
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (ρ_ X).hom]
      simpa using h
  have key := existsUnique_eq_id_of_orthogonal
    (fun i => (ρ_ X).inv ≫ X ◁ p i ≫ (ρ_ X).hom)
    (fun i j hij => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, horth i j hij,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero])
    (by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, hsum]
      simp)
  obtain ⟨i, hi, huniq⟩ := key
  exact ⟨i, (hiff i).2 hi, fun j hj => huniq j ((hiff j).1 hj)⟩

/-- For finitely many endomorphisms `p i` of the unit object, pairwise orthogonal and with sum
the identity, a simple object lies in exactly one of the component subcategories cut out by
two of them. -/
theorem existsUnique_componentSubcategory {ι : Type*} [Fintype ι] (p : ι → (𝟙_ C ⟶ 𝟙_ C))
    (horth : ∀ i j, i ≠ j → p i ≫ p j = 0) (hsum : ∑ i, p i = 𝟙 (𝟙_ C)) (X : C) [Simple X] :
    ∃! ij : ι × ι, componentSubcategory (p ij.1) (p ij.2) X := by
  obtain ⟨i, hi, hiu⟩ := existsUnique_whiskerRight_eq_id p horth hsum X
  obtain ⟨j, hj, hju⟩ := existsUnique_whiskerLeft_eq_id p horth hsum X
  exact ⟨(i, j), ⟨hi, hj⟩, fun ij h => Prod.ext (hiu ij.1 h.1) (hju ij.2 h.2)⟩

end TensorCat
