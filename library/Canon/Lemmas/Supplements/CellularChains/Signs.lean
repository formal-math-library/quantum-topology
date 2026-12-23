/-
Signs of the presentations of a cell that differ in first slots and in directions of nodes.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.Supplements.CellularChains.Frames
import Canon.Lemmas.Supplements.CellularChains.Slots

/-!
# Signs of first slots and directions

Two lists of items that agree up to the first slots of the discs and the directions of the nodes
present one nodal surface.  Their chains agree up to a sign, which is that of the frames of the cell
times the `d`-th power of `-1` for every node that is reversed.

## Main results

* `Supplements.exists_sign`
-/

open ChainFactorization CellItem

universe u v

namespace Supplements

variable {L : Type u} {α β : OpenClosedBoundary L} {d m : ℤ}

/-- A turn of one disc. -/
theorem exists_sign_disc (K : Type v) [CommRing K] {pre post : CellList α β}
    {w w' : List (ℕ × Option L)} (h : w ~r w') (hx : (pre ++ disc w :: post).IsNodal)
    (hd : (pre ++ disc w :: post).degree d = m) : ∃ ρ : ℤˣ,
      (∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet ((pre ++ disc w' :: post).flatMap itemForms) v =
        (ρ : ℤ) * formDet ((pre ++ disc w :: post).flatMap itemForms) v) ∧
      nodalClass K d m (pre ++ disc w :: post) =
        ((ρ : ℤ) : K) • nodalClass K d m (pre ++ disc w' :: post) ∧
      (pre ++ disc w' :: post).IsNodal ∧ (pre ++ disc w' :: post).degree d = m := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing w with
  | zero => exact ⟨1, by simp, by simp, by simpa, by simpa⟩
  | succ k ih =>
    cases w with
    | nil => exact ⟨1, by simp, by simp, by simpa, by simpa⟩
    | cons h t =>
      have hr := CellRelation.rotate (d := d) pre post h t
      have h0 : rotationSign (h :: t) ≠ 0 := by simp [rotationSign]
      obtain ⟨ρ, hρ, hc, hs⟩ := ih (hr.isNodal hx h0) ((hr.degree_eq h0).trans hd)
      rw [List.rotate_cons_succ]
      refine ⟨ρ * (((h :: t).length - 3 : ℕ) : ℤ).negOnePow, fun v => ?_, ?_, hs⟩
      · rw [hρ]
        simp only [List.flatMap_append, List.flatMap_cons]
        rw [formDet_turn, rotationSign]
        push_cast
        ring
      · rw [nodalClass_eq_of_relation ⟨hx, hd⟩ hr, hc, smul_smul, rotationSign]
        push_cast
        rw [mul_comm]

/-- Items that agree up to first slots of discs and directions of nodes present the same chain up to
the signs of these changes. -/
theorem exists_sign (K : Type v) [CommRing K] {x y : CellList α β} (hx : x.IsNodal)
    (hd : x.degree d = m) (h : List.Forall₂ Agrees x y) : ∃ ρ : ℤˣ,
      (∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet (y.flatMap itemForms) v =
        (ρ : ℤ) * formDet (x.flatMap itemForms) v) ∧
      nodalClass K d m x = (((ρ * (List.zipWith flipSign x y).prod ^ d : ℤˣ) : ℤ) : K) •
        nodalClass K d m y := by
  suffices key : ∀ pre : CellList α β, (pre ++ x).IsNodal → (pre ++ x).degree d = m → ∃ ρ : ℤˣ,
      (∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet ((pre ++ y).flatMap itemForms) v =
        (ρ : ℤ) * formDet ((pre ++ x).flatMap itemForms) v) ∧
      nodalClass K d m (pre ++ x) = (((ρ * (List.zipWith flipSign x y).prod ^ d : ℤˣ) : ℤ) : K) •
        nodalClass K d m (pre ++ y) from key [] hx hd
  clear hx hd
  induction h with
  | nil => exact fun pre _ _ => ⟨1, by simp, by simp⟩
  | @cons a b x y hab h ih =>
    intro pre hx hd
    obtain ⟨ρ, hρ, hc, hs⟩ : ∃ ρ : ℤˣ,
        (∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet ((pre ++ b :: x).flatMap itemForms) v =
          (ρ : ℤ) * formDet ((pre ++ a :: x).flatMap itemForms) v) ∧
        nodalClass K d m (pre ++ a :: x) = (((ρ * flipSign a b ^ d : ℤˣ) : ℤ) : K) •
          nodalClass K d m (pre ++ b :: x) ∧ (pre ++ b :: x).IsNodal ∧
            (pre ++ b :: x).degree d = m := by
      rcases hab with rfl | ⟨w, w', hw, rfl, rfl⟩ | ⟨s, t, rfl, rfl⟩
      · exact ⟨1, by simp, by simp [flipSign_self], hx, hd⟩
      · obtain ⟨ρ, hρ, hc, hs⟩ := exists_sign_disc K hw hx hd
        exact ⟨ρ, hρ, by simpa [flipSign] using hc, hs⟩
      · have hr := CellRelation.reverse (d := d) pre x s t
        have h0 : (d.negOnePow : ℤ) ≠ 0 := by simp
        have hst : s ≠ t := by
          rintro rfl
          have hn := (List.nodup_flatMap.1 (hx.ends_perm.nodup_iff.2 hx.nodup_slots)).1 (edge s s)
            (by simp)
          simp [ends] at hn
        refine ⟨1, by simp [itemForms], ?_, hr.isNodal hx h0, (hr.degree_eq h0).trans hd⟩
        rw [nodalClass_eq_of_relation ⟨hx, hd⟩ hr, one_mul, flipSign, if_neg hst]
        rfl
    obtain ⟨ρ', hρ', hc'⟩ := ih (pre ++ [b]) (by simpa using hs.1) (by simpa using hs.2)
    simp only [List.append_assoc, List.singleton_append] at hρ' hc'
    refine ⟨ρ' * ρ, fun v => ?_, ?_⟩
    · rw [hρ', hρ]
      push_cast
      ring
    · rw [hc, hc', smul_smul, List.zipWith_cons_cons, List.prod_cons, mul_zpow]
      push_cast
      congr 1
      ring

end Supplements
