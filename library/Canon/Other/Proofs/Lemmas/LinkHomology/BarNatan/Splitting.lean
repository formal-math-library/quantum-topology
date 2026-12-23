import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Retraction

/-!
# Formal direct sums split into blocks

A listing of the summands of a formal direct sum in blocks, with an isomorphism for each summand,
makes it the biproduct of the blocks; a matrix between blocks with the same index set may be
diagonal.
-/

namespace CategoryTheory.Mat_

open Limits

variable {C : Type*} [Category C] [Preadditive C]

section Diagonal

variable {ι : Type} [Fintype ι] {X Y Z : ι → C}

theorem supportedIn_diagonal (φ : ∀ i, X i ⟶ Y i) {deg deg' : ι → ℤ} {n : ℤ}
    (h : ∀ i, deg' i = deg i + n) :
    SupportedIn (M := (⟨ι, X⟩ : Mat_ C)) (N := (⟨ι, Y⟩ : Mat_ C)) deg deg' n (diagonal φ) :=
  fun i (_ : ι) hij => diagonal_of_ne φ fun e => hij (e ▸ h i)

end Diagonal

section Splitting

variable (M : Mat_ C) {κ : Type} [DecidableEq κ] {I : κ → Type} [∀ a, Fintype (I a)]
  (ρ : (Σ a, I a) ≃ M.ι) (G : ∀ a, I a → C) (φ : ∀ x, M.X (ρ x) ≅ G x.1 x.2)

open scoped Classical in
/-- The projection to one block. -/
noncomputable def toBlock (a : κ) : M ⟶ ⟨I a, G a⟩ := fun i (j : I a) =>
  if h : ρ ⟨a, j⟩ = i then eqToHom (congrArg M.X h.symm) ≫ (φ ⟨a, j⟩).hom else 0

open scoped Classical in
/-- The inclusion of one block. -/
noncomputable def ofBlock (a : κ) : (⟨I a, G a⟩ : Mat_ C) ⟶ M := fun (i : I a) j =>
  if h : ρ ⟨a, i⟩ = j then (φ ⟨a, i⟩).inv ≫ eqToHom (congrArg M.X h) else 0

/-- The part of a map between two split sums from one block to another. -/
theorem ofBlock_comp_toBlock {M N : Mat_ C} {κ κ' : Type}
    {I : κ → Type} [∀ a, Fintype (I a)] {J : κ' → Type} [∀ a, Fintype (J a)]
    (ρ : (Σ a, I a) ≃ M.ι) (G : ∀ a, I a → C) (φ : ∀ x, M.X (ρ x) ≅ G x.1 x.2)
    (ρ' : (Σ a, J a) ≃ N.ι) (H : ∀ a, J a → C) (ψ : ∀ x, N.X (ρ' x) ≅ H x.1 x.2)
    (d : M ⟶ N) (a : κ) (a' : κ') (i : I a) (j : J a') :
    (ofBlock M ρ G φ a ≫ d ≫ toBlock N ρ' H ψ a') i j =
      (φ ⟨a, i⟩).inv ≫ d (ρ ⟨a, i⟩) (ρ' ⟨a', j⟩) ≫ (ψ ⟨a', j⟩).hom := by
  classical
  refine (comp_apply_of_unique_left (ofBlock M ρ G φ a) (d ≫ toBlock N ρ' H ψ a') (ρ ⟨a, i⟩)
    fun z hz => dif_neg (Ne.symm hz)).trans ?_
  rw [show ofBlock M ρ G φ a i (ρ ⟨a, i⟩) = (φ ⟨a, i⟩).inv by simp [ofBlock]]
  refine congrArg (_ ≫ ·) ((comp_apply_of_unique_right d (toBlock N ρ' H ψ a') (ρ' ⟨a', j⟩)
    fun z hz => dif_neg (Ne.symm hz)).trans ?_)
  simp [toBlock]

/-- A formal direct sum is the biproduct of blocks that list its summands up to isomorphism. -/
noncomputable def splitting : Bicone fun a => (⟨I a, G a⟩ : Mat_ C) where
  pt := M
  π := toBlock M ρ G φ
  ι := ofBlock M ρ G φ
  ι_π a a' := by
    classical
    refine hom_ext _ _ fun (i : I a) (j : I a') => ?_
    refine (comp_apply_of_unique_left (ofBlock M ρ G φ a) (toBlock M ρ G φ a') (ρ ⟨a, i⟩)
      fun z hz => dif_neg (Ne.symm hz)).trans ?_
    by_cases ha : a = a'
    · subst ha
      rw [dif_pos rfl]
      show _ = (𝟙 (⟨I a, G a⟩ : Mat_ C) : (⟨I a, G a⟩ : Mat_ C) ⟶ _) i j
      by_cases hij : i = j
      · subst hij
        simp [ofBlock, toBlock]
      · have hne : ρ ⟨a, j⟩ ≠ ρ ⟨a, i⟩ := fun e => hij (by simpa using (ρ.injective e).symm)
        refine Eq.trans ?_ (id_apply_of_ne (⟨I a, G a⟩ : Mat_ C) i j hij).symm
        show _ ≫ (if h : ρ ⟨a, j⟩ = ρ ⟨a, i⟩ then _ else 0) = 0
        rw [dif_neg hne, comp_zero]
    · rw [dif_neg ha]
      have hne : ρ ⟨a', j⟩ ≠ ρ ⟨a, i⟩ := fun e => ha (congrArg Sigma.fst (ρ.injective e)).symm
      show _ ≫ (if h : ρ ⟨a', j⟩ = ρ ⟨a, i⟩ then _ else 0) = _
      rw [dif_neg hne, comp_zero]
      rfl

theorem splitting_total [Fintype κ] :
    ∑ a, (splitting M ρ G φ).π a ≫ (splitting M ρ G φ).ι a = 𝟙 (splitting M ρ G φ).pt := by
  classical
  refine hom_ext _ _ fun i j => ?_
  obtain ⟨⟨a, x⟩, rfl⟩ := ρ.surjective i
  refine (sum_apply _ (fun a => toBlock M ρ G φ a ≫ ofBlock M ρ G φ a) _ _).trans ?_
  have hne : ∀ a' (z : I a'), (⟨a', z⟩ : Σ a, I a) ≠ ⟨a, x⟩ →
      toBlock M ρ G φ a' (ρ ⟨a, x⟩) z = 0 := fun a' z h => dif_neg (ρ.injective.ne h)
  refine (Finset.sum_eq_single a (fun a' _ ha' => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · refine (comp_apply (toBlock M ρ G φ a') (ofBlock M ρ G φ a') _ j).trans
      (Finset.sum_eq_zero fun z _ => ?_)
    rw [hne a' z fun e => ha' (congrArg Sigma.fst e), zero_comp]
  · refine (comp_apply_of_unique_left (toBlock M ρ G φ a) (ofBlock M ρ G φ a) x
      fun z hz => hne a z fun e => hz (by simpa using e)).trans ?_
    show _ = (𝟙 M : M ⟶ M) (ρ ⟨a, x⟩) j
    by_cases hj : ρ ⟨a, x⟩ = j
    · subst hj
      simp [toBlock, ofBlock]
    · rw [id_apply_of_ne M _ j hj]
      simp [ofBlock, dif_neg hj]

theorem splitting_entry (d : M ⟶ M) (a a' : κ) (i : I a) (j : I a') :
    (splitting M ρ G φ).entry d a a' i j =
      (φ ⟨a, i⟩).inv ≫ d (ρ ⟨a, i⟩) (ρ ⟨a', j⟩) ≫ (φ ⟨a', j⟩).hom :=
  ofBlock_comp_toBlock ρ G φ ρ G φ d a a' i j

variable {deg : M.ι → ℤ} {deg' : ∀ a, I a → ℤ} {n : ℤ}

theorem supportedIn_splitting_π (a : κ) (h : ∀ j, deg' a j = deg (ρ ⟨a, j⟩) + n) :
    SupportedIn deg (deg' a) n ((splitting M ρ G φ).π a) := fun i j hij =>
  dif_neg fun e => hij (by rw [h, e])

theorem supportedIn_splitting_ι (a : κ) (h : ∀ i, deg (ρ ⟨a, i⟩) = deg' a i + n) :
    SupportedIn (deg' a) deg n ((splitting M ρ G φ).ι a) := fun i j hij =>
  dif_neg fun e => hij (by rw [← h, ← e])

end Splitting

end CategoryTheory.Mat_
