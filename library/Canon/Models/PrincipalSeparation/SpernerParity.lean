import Canon.Models.PrincipalSeparation.SpernerBoundary
import Canon.Models.PrincipalSeparation.SpernerCount
import Canon.Models.PrincipalSeparation.CubicalKKM

open Finset Equiv

namespace PrincipalSeparation

/-- Counted modulo two, the doors of the grid are as many as its full simplices. -/
theorem card_doors_eq {n m : ℕ} (lab : (Fin (n + 1) → ℕ) → Fin (n + 2)) :
    (((kuhnCells (n + 1) m ×ˢ univ).filter (IsDoor lab)).card : ZMod 2) =
      (((kuhnCells (n + 1) m).filter (IsFull lab)).card : ZMod 2) := by
  have hfib : ((kuhnCells (n + 1) m ×ˢ univ).filter (IsDoor lab)).card =
      ∑ c ∈ kuhnCells (n + 1) m, (univ.filter fun j ↦ IsDoor lab (c, j)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [card_filter]
  have hcount : ∀ c : (Fin (n + 1) → ℕ) × Perm (Fin (n + 1)),
      ((univ.filter fun j ↦ IsDoor lab (c, j)).card : ZMod 2) =
        if IsFull lab c then 1 else 0 := by
    intro c
    have h := card_doors_mod_two rfl (fun k : Fin (n + 2) ↦ lab (kuhnPt c.1 c.2 k)) 0
    have hf : (univ.filter fun j ↦ IsDoor lab (c, j)) =
        univ.filter fun j ↦ (univ.erase j).image (fun k : Fin (n + 2) ↦ lab (kuhnPt c.1 c.2 k))
          = univ.erase 0 := by
      refine filter_congr fun j _ ↦ ?_
      show (facetPts c.1 c.2 j).image lab = _ ↔ _
      rw [facetPts, image_image]
      rfl
    rw [hf, h]
  rw [hfib, Nat.cast_sum]
  rw [sum_congr rfl fun c _ ↦ hcount c, sum_boole]

/-- Sperner's lemma on the cubical grid, counted: a labelling of `{0, …, m}ⁿ` by the rule has an odd
number of full Kuhn simplices, for `0 < m`. -/
theorem card_full_odd : ∀ (n m : ℕ), 0 < m → ∀ lab : (Fin n → ℕ) → Fin (n + 1),
    SpernerRule m lab → (((kuhnCells n m).filter (IsFull lab)).card : ZMod 2) = 1
  | 0, m, _, lab, _ => by
    have h : (kuhnCells 0 m).filter (IsFull lab) = kuhnCells 0 m :=
      filter_true_of_mem fun c _ ↦ eq_univ_of_forall fun y ↦
        mem_image.2 ⟨0, mem_univ _, Fin.ext (by omega)⟩
    rw [h]
    simp [kuhnCells]
  | n + 1, m, hm, lab, hlab => by
    have h1 := card_doors_eq (m := m) lab
    have h2 := card_interior_doors m lab
    have h3 := card_boundary_doors hm hlab
    have h4 := card_full_odd n m hm (faceLab m lab) (spernerRule_faceLab hlab)
    have hsplit : ((kuhnCells (n + 1) m ×ˢ univ).filter (IsDoor lab)).card =
        ((kuhnCells (n + 1) m ×ˢ univ).filter (fun x ↦ IsDoor lab x ∧ IsBdry m x)).card +
          ((kuhnCells (n + 1) m ×ˢ univ).filter (fun x ↦ IsDoor lab x ∧ ¬ IsBdry m x)).card := by
      rw [← card_filter_add_card_filter_not (fun x ↦ IsBdry m x), filter_filter,
        filter_filter]
    rw [← h1, hsplit, Nat.cast_add, h2, h3, h4, add_zero]

/-- Sperner's lemma on the cubical grid (Kuhn's form), in every dimension. -/
theorem kuhnSperner (n : ℕ) : KuhnSperner n := by
  intro m hm lab h1 h2
  have h := card_full_odd n m hm lab ⟨h1, h2⟩
  have hne : ((kuhnCells n m).filter (IsFull lab)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero] at h
    exact zero_ne_one h
  obtain ⟨⟨v, σ⟩, hc⟩ := hne
  obtain ⟨hcell, hfull⟩ := mem_filter.1 hc
  simp only [kuhnCells, mem_product, Fintype.mem_piFinset, mem_range, mem_univ, and_true]
    at hcell
  refine ⟨v, hcell, fun g ↦ ?_⟩
  have hg : g ∈ univ.image (fun k : Fin (n + 1) ↦ lab (kuhnPt v σ k)) := by
    rw [hfull]
    exact mem_univ g
  obtain ⟨k, -, hk⟩ := mem_image.1 hg
  exact ⟨kuhnPt v σ k, fun i ↦ kuhnPt_mem_cell v σ k i, hk⟩

/-- The Lebesgue covering theorem for the cube `[0, N]ⁿ`, in every dimension (Hurewicz–Wallman,
Theorem IV.2). -/
theorem lebesgueCovering (n : ℕ) : LebesgueCovering n :=
  lebesgueCovering_of_kuhnSperner (kuhnSperner n)

/-- The torus `(ℝ/ℤ)ⁿ` is not covered by `n` open sets carrying continuous sections of the
projection from `ℝⁿ`, in every dimension. -/
theorem liftableCoverBound (n : ℕ) : LiftableCoverBound n :=
  liftableCoverBound_of_lebesgueCovering (lebesgueCovering n)

end PrincipalSeparation
