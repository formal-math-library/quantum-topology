import Canon.Models.PrincipalSeparation.SpernerPivot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.End

open Finset Equiv

namespace PrincipalSeparation

/-- The Kuhn simplices of the grid `{0, …, m}ᵈ`: a base point in `{0, …, m - 1}ᵈ` and a
permutation of the coordinates. -/
def kuhnCells (d m : ℕ) : Finset ((Fin d → ℕ) × Perm (Fin d)) :=
  Fintype.piFinset (fun _ : Fin d ↦ range m) ×ˢ univ

/-- A door: the facet of a simplex opposite a chosen vertex carries exactly the labels other
than `0`. -/
abbrev IsDoor {n : ℕ} (lab : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (x : ((Fin (n + 1) → ℕ) × Perm (Fin (n + 1))) × Fin (n + 2)) : Prop :=
  (facetPts x.1.1 x.1.2 x.2).image lab = univ.erase 0

/-- A facet on the boundary of the grid `{0, …, m}ᵈ`: opposite the first vertex when the first
step already reaches the face `x = m`, or opposite the last vertex when the last step starts
from the face `x = 0`. -/
abbrev IsBdry {n : ℕ} (m : ℕ) (x : ((Fin (n + 1) → ℕ) × Perm (Fin (n + 1))) × Fin (n + 2)) :
    Prop :=
  (x.2 = 0 ∧ x.1.1 (x.1.2 0) + 1 = m) ∨ (x.2 = Fin.last _ ∧ x.1.1 (x.1.2 (Fin.last n)) = 0)

/-- The base point moved one step along the coordinate `σ 0`. -/
def rotV {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) : Fin (n + 1) → ℕ :=
  fun i ↦ v i + if i = σ 0 then 1 else 0

/-- The base point moved one step back along the coordinate `σ n`. -/
def unrotV {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) : Fin (n + 1) → ℕ :=
  fun i ↦ v i - if i = σ (Fin.last n) then 1 else 0

/-- The simplex across a facet, with the index of its vertex opposite that facet. -/
def pivot {n : ℕ} (x : ((Fin (n + 1) → ℕ) × Perm (Fin (n + 1))) × Fin (n + 2)) :
    ((Fin (n + 1) → ℕ) × Perm (Fin (n + 1))) × Fin (n + 2) :=
  if x.2 = 0 then ((rotV x.1.1 x.1.2, x.1.2 * finRotate (n + 1)), Fin.last _)
  else if x.2 = Fin.last _ then ((unrotV x.1.1 x.1.2, x.1.2 * (finRotate (n + 1)).symm), 0)
  else ((x.1.1, x.1.2 * swap (Fin.ofNat (n + 1) ((x.2 : ℕ) - 1)) (Fin.ofNat (n + 1) x.2)), x.2)

/-- The rotation sends the last coordinate to `0`; read backwards, `0` to the last. -/
theorem finRotate_symm_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

/-- Two facets with the same vertex set, of one simplex or of two, are doors together. -/
theorem isDoor_congr {n : ℕ} (lab : (Fin (n + 1) → ℕ) → Fin (n + 2))
    {x y : ((Fin (n + 1) → ℕ) × Perm (Fin (n + 1))) × Fin (n + 2)}
    (h : facetPts y.1.1 y.1.2 y.2 = facetPts x.1.1 x.1.2 x.2) : IsDoor lab y ↔ IsDoor lab x := by
  unfold IsDoor
  rw [h]

/-- Crossing a facet keeps the facet (the base point is not at the face `x = 0` when the last vertex
is dropped). -/
theorem facetPts_pivot {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hl : j = Fin.last _ → 1 ≤ v (σ (Fin.last n))) :
    facetPts (pivot ((v, σ), j)).1.1 (pivot ((v, σ), j)).1.2 (pivot ((v, σ), j)).2 =
      facetPts v σ j := by
  by_cases h0 : j = 0
  · subst h0
    simp only [pivot, if_true]
    exact facetPts_rotate v σ
  · by_cases hL : j = Fin.last _
    · subst hL
      simp only [pivot, if_neg h0, if_true]
      have h1 := facetPts_rotate (unrotV v σ) (σ * (finRotate (n + 1)).symm)
      have hv : (fun i ↦ unrotV v σ i + if i = (σ * (finRotate (n + 1)).symm) 0 then 1 else 0)
          = v := by
        funext i
        simp only [unrotV, Perm.mul_apply, finRotate_symm_zero]
        have := hl rfl
        split_ifs with hi
        · subst hi
          omega
        · omega
      have hσ : σ * (finRotate (n + 1)).symm * finRotate (n + 1) = σ := by
        rw [mul_assoc, ← Perm.inv_def, inv_mul_cancel, mul_one]
      rw [hv, hσ] at h1
      exact h1.symm
    · simp only [pivot, if_neg h0, if_neg hL]
      exact facetPts_swap v σ j h0 hL

/-- Crossing a facet twice comes back (the base point is not at the face `x = 0` when the last
vertex is dropped). -/
theorem pivot_pivot {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (j : Fin (n + 2))
    (hl : j = Fin.last _ → 1 ≤ v (σ (Fin.last n))) : pivot (pivot ((v, σ), j)) = ((v, σ), j) := by
  have hl0 : (Fin.last (n + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  by_cases h0 : j = 0
  · subst h0
    simp only [pivot, if_true, if_neg hl0]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext i
      simp only [unrotV, rotV, Perm.mul_apply, finRotate_last]
      split_ifs <;> omega
    · simp only
      rw [mul_assoc, ← Perm.inv_def, mul_inv_cancel, mul_one]
  · by_cases hL : j = Fin.last _
    · subst hL
      simp only [pivot, if_neg h0, if_true]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext i
        simp only [unrotV, rotV, Perm.mul_apply, finRotate_symm_zero]
        have := hl rfl
        split_ifs with hi
        · subst hi
          omega
        · omega
      · simp only
        rw [mul_assoc, ← Perm.inv_def, inv_mul_cancel, mul_one]
    · simp only [pivot, if_neg h0, if_neg hL]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only
      rw [mul_assoc, swap_mul_self, mul_one]

/-- Crossing a facet leads to another simplex or to another facet. -/
theorem pivot_ne {n : ℕ} (v : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (j : Fin (n + 2)) :
    pivot ((v, σ), j) ≠ ((v, σ), j) := by
  have hl0 : (Fin.last (n + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  intro h
  by_cases h0 : j = 0
  · subst h0
    simp only [pivot, if_true] at h
    exact hl0 (congrArg Prod.snd h)
  · by_cases hL : j = Fin.last _
    · subst hL
      simp only [pivot, if_neg h0, if_true] at h
      exact hl0 (congrArg Prod.snd h).symm
    · simp only [pivot, if_neg h0, if_neg hL] at h
      have hσ := congrArg (fun x ↦ x.1.2 (Fin.ofNat (n + 1) ((j : ℕ) - 1))) h
      simp only [Perm.mul_apply, swap_apply_left] at hσ
      have hab := congrArg Fin.val (σ.injective hσ)
      have hj0' : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hj' : (j : ℕ) ≤ n := by
        have := Fin.val_lt_last hL
        omega
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hab
      omega

/-- The interior doors of a labelled grid are even in number. -/
theorem card_interior_doors {n : ℕ} (m : ℕ) (lab : (Fin (n + 1) → ℕ) → Fin (n + 2)) :
    (((kuhnCells (n + 1) m ×ˢ univ).filter (fun x ↦ IsDoor lab x ∧ ¬ IsBdry m x)).card :
      ZMod 2) = 0 := by
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  set S := (kuhnCells (n + 1) m ×ˢ univ).filter (fun x ↦ IsDoor lab x ∧ ¬ IsBdry m x)
  have hl0 : (Fin.last (n + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hpos : ∀ x ∈ S, x.2 = Fin.last _ → 1 ≤ x.1.1 (x.1.2 (Fin.last n)) := by
    rintro ⟨⟨v, σ⟩, j⟩ hx hj
    have hb := (mem_filter.1 hx).2.2
    simp only [IsBdry, not_or, not_and] at hb
    exact Nat.one_le_iff_ne_zero.2 (hb.2 hj)
  refine sum_involution (fun x _ ↦ pivot x) (fun _ _ ↦ rfl) (fun x _ _ ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · obtain ⟨⟨v, σ⟩, j⟩ := x
    exact pivot_ne v σ j
  · obtain ⟨⟨v, σ⟩, j⟩ := x
    have hpj := hpos _ hx
    have hx' := mem_filter.1 hx
    obtain ⟨hcell, hdoor, hbd⟩ := And.intro hx'.1 hx'.2
    simp only [kuhnCells, mem_product, Fintype.mem_piFinset, mem_range, mem_univ, and_true]
      at hcell
    simp only [IsBdry, not_or, not_and] at hbd
    refine mem_filter.2 ⟨?_, (isDoor_congr lab (facetPts_pivot v σ j hpj)).2 hdoor, ?_⟩
    · simp only [kuhnCells, mem_product, Fintype.mem_piFinset, mem_range, mem_univ, and_true]
      by_cases h0 : j = 0
      · subst h0
        simp only [pivot, if_true, rotV]
        intro i
        split_ifs with hi
        · subst hi
          have := hbd.1 rfl
          have := hcell (σ 0)
          omega
        · simpa using hcell i
      · by_cases hL : j = Fin.last _
        · subst hL
          simp only [pivot, if_neg h0, if_true, unrotV]
          intro i
          have := hcell i
          omega
        · simp only [pivot, if_neg h0, if_neg hL]
          exact hcell
    · simp only [IsBdry, not_or, not_and]
      by_cases h0 : j = 0
      · subst h0
        simp only [pivot, if_true, rotV, Perm.mul_apply, finRotate_last]
        exact ⟨fun h ↦ absurd h hl0, fun _ ↦ by simp⟩
      · by_cases hL : j = Fin.last _
        · subst hL
          simp only [pivot, if_neg h0, if_true, unrotV, Perm.mul_apply, finRotate_symm_zero]
          refine ⟨fun _ ↦ ?_, fun h ↦ absurd h.symm hl0⟩
          have := hpj rfl
          have := hcell (σ (Fin.last n))
          omega
        · simp only [pivot, if_neg h0, if_neg hL]
          exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h hL⟩
  · obtain ⟨⟨v, σ⟩, j⟩ := x
    exact pivot_pivot v σ j (hpos _ hx)

end PrincipalSeparation
