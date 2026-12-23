import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Diagonal matrices

A family of morphisms between the summands of two formal direct sums with the same index set is a
diagonal matrix; such matrices compose, add and invert summand by summand.
-/

noncomputable section

namespace CategoryTheory.Mat_

open Limits

variable {C : Type*} [Category C] [Preadditive C] {ι : Type} [Fintype ι] {X Y Z : ι → C}

open scoped Classical in
/-- The diagonal matrix of a family of maps. -/
def diagonal (φ : ∀ i, X i ⟶ Y i) : (⟨ι, X⟩ : Mat_ C) ⟶ ⟨ι, Y⟩ :=
  fun i (j : ι) => if h : i = j then φ i ≫ eqToHom (congrArg Y h) else 0

theorem diagonal_self (φ : ∀ i, X i ⟶ Y i) (i : ι) : diagonal φ i i = φ i := by
  simp [diagonal]

theorem diagonal_of_ne (φ : ∀ i, X i ⟶ Y i) {i j : ι} (h : i ≠ j) : diagonal φ i j = 0 :=
  dif_neg h

theorem diagonal_comp (φ : ∀ i, X i ⟶ Y i) {N : Mat_ C} (G : (⟨ι, Y⟩ : Mat_ C) ⟶ N)
    (i : ι) (j : N.ι) : (diagonal φ ≫ G) i j = φ i ≫ G i j :=
  (comp_apply (diagonal φ) G i j).trans <| (Finset.sum_eq_single i
    (fun z _ hz => by rw [diagonal_of_ne φ (Ne.symm hz), zero_comp])
    fun h => absurd (Finset.mem_univ _) h).trans (by rw [diagonal_self])

theorem comp_diagonal (φ : ∀ i, X i ⟶ Y i) {M : Mat_ C} (F : M ⟶ (⟨ι, X⟩ : Mat_ C))
    (i : M.ι) (j : ι) : (F ≫ diagonal φ) i j = F i j ≫ φ j :=
  (comp_apply F (diagonal φ) i j).trans <| (Finset.sum_eq_single j
    (fun z _ hz => by rw [diagonal_of_ne φ hz, comp_zero])
    fun h => absurd (Finset.mem_univ _) h).trans (by rw [diagonal_self])

theorem diagonal_comp_diagonal (φ : ∀ i, X i ⟶ Y i) (ψ : ∀ i, Y i ⟶ Z i) :
    diagonal φ ≫ diagonal ψ = diagonal fun i => φ i ≫ ψ i := by
  refine hom_ext _ _ fun i j => (diagonal_comp φ _ i j).trans ?_
  by_cases h : i = j
  · subst h; simp [diagonal_self]
  · simp [diagonal_of_ne _ h]

theorem diagonal_id (X : ι → C) : diagonal (fun i => 𝟙 (X i)) = 𝟙 (⟨ι, X⟩ : Mat_ C) := by
  refine hom_ext _ _ fun i j => ?_
  by_cases h : i = j
  · subst h
    exact (diagonal_self _ i).trans (id_apply_self (⟨ι, X⟩ : Mat_ C) i).symm
  · exact (diagonal_of_ne _ h).trans (id_apply_of_ne (⟨ι, X⟩ : Mat_ C) i j h).symm

theorem diagonal_zero : diagonal (fun i => (0 : X i ⟶ Y i)) = 0 := by
  refine hom_ext _ _ fun i j => ?_
  show diagonal _ i j = 0
  by_cases h : i = j
  · subst h; simp [diagonal_self]
  · simp [diagonal_of_ne _ h]

theorem diagonal_add (φ ψ : ∀ i, X i ⟶ Y i) :
    diagonal φ + diagonal ψ = diagonal fun i => φ i + ψ i := by
  refine hom_ext _ _ fun i j => (add_apply _ _ i j).trans ?_
  by_cases h : i = j
  · subst h; simp [diagonal_self]
  · simp [diagonal_of_ne _ h]

theorem diagonal_sub (φ ψ : ∀ i, X i ⟶ Y i) :
    diagonal φ - diagonal ψ = diagonal fun i => φ i - ψ i :=
  sub_eq_iff_eq_add.2 (by simp [diagonal_add])

/-- The diagonal isomorphism of a family of isomorphisms. -/
def diagonalIso (e : ∀ i, X i ≅ Y i) : (⟨ι, X⟩ : Mat_ C) ≅ ⟨ι, Y⟩ where
  hom := diagonal fun i => (e i).hom
  inv := diagonal fun i => (e i).inv
  hom_inv_id := by simp only [diagonal_comp_diagonal, Iso.hom_inv_id]; exact diagonal_id X
  inv_hom_id := by simp only [diagonal_comp_diagonal, Iso.inv_hom_id]; exact diagonal_id Y

end CategoryTheory.Mat_
