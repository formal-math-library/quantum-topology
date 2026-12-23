import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Classes along a split complex

In an idempotent complete preadditive category let `X 0, …, X n` be joined by maps
`u a : X a ⟶ X (a + 1)` with `u ≫ u = 0` and maps `v a` back, with `u ≫ v + v ≫ u = 𝟙` on each
`X a`. Then `X a` is the sum of the images of `v (a - 1) ≫ u (a - 1)` and `u a ≫ v a`, and the
latter is isomorphic to the former of `X (a + 1)`, so the alternating sum of the classes vanishes.

## Main statements

* `Canon.SplitK0.sum_range_of_eq_zero`
-/

noncomputable section

namespace Canon.SplitK0

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C] [IsIdempotentComplete C]

/-- The alternating sum of the classes along a split complex vanishes. -/
theorem sum_range_of_eq_zero {n : ℕ} {X : ℕ → C} (u : ∀ a, X a ⟶ X (a + 1))
    (v : ∀ a, X (a + 1) ⟶ X a) (huu : ∀ a < n, u a ≫ u (a + 1) = 0) (hn : u n = 0)
    (h₀ : u 0 ≫ v 0 = 𝟙 (X 0))
    (h : ∀ a < n, v a ≫ u a + u (a + 1) ≫ v (a + 1) = 𝟙 (X (a + 1))) :
    ∑ a ∈ Finset.range (n + 1), (-1 : ℤ) ^ a • of (X a) = 0 := by
  classical
  have hu : ∀ a ≤ n, u a ≫ v a ≫ u a = u a := by
    intro a ha
    rcases ha.lt_or_eq with hlt | rfl
    · have h' := u a ≫= h a hlt
      rwa [Category.comp_id, Preadditive.comp_add, reassoc_of% huu a hlt, zero_comp, add_zero]
        at h'
    · simp [hn]
  have hp : ∀ a, a ≤ n → (u a ≫ v a) ≫ u a ≫ v a = u a ≫ v a := fun a ha => by
    rw [Category.assoc, reassoc_of% hu a ha]
  choose Z i p hip hpi using fun a : Fin (n + 1) =>
    IsIdempotentComplete.idempotents_split (X a) (u a ≫ v a) (hp a (by omega))
  let c (a : ℕ) : SplitK0 C := if ha : a < n + 1 then of (Z ⟨a, ha⟩) else 0
  have hc : ∀ a : Fin (n + 1), c a = of (Z a) := fun a => dif_pos a.isLt
  have hfirst : of (X 0) = c 0 := by
    rw [show c 0 = of (Z 0) from hc 0]
    exact of_eq_of_iso
      { hom := p 0
        inv := i 0
        hom_inv_id := (hpi 0).trans h₀
        inv_hom_id := hip 0 }
  have hstep : ∀ a < n, of (X (a + 1)) = c a + c (a + 1) := by
    intro a ha
    let j : Fin (n + 1) := ⟨a, by omega⟩
    let j' : Fin (n + 1) := ⟨a + 1, by omega⟩
    have hip' : i j ≫ u a ≫ v a = i j := by
      rw [← hpi j, ← Category.assoc, hip]; exact Category.id_comp _
    have hpi' : (u a ≫ v a) ≫ p j = p j := by
      rw [← hpi j, Category.assoc, hip]; exact Category.comp_id _
    have hip'' : i j' ≫ u (a + 1) ≫ v (a + 1) = i j' := by
      rw [← hpi j', ← Category.assoc, hip]; exact Category.id_comp _
    have hpi'' : (u (a + 1) ≫ v (a + 1)) ≫ p j' = p j' := by
      rw [← hpi j', Category.assoc, hip]; exact Category.comp_id _
    let Y : Bool → C := fun r => bif r then Z j else Z j'
    let out : ∀ r, X (a + 1) ⟶ Y r := fun r => match r with
      | true => v a ≫ p j
      | false => p j'
    let into : ∀ r, Y r ⟶ X (a + 1) := fun r => match r with
      | true => i j ≫ u a
      | false => i j'
    have hqq : v a ≫ (u a ≫ v a) ≫ u a = v a ≫ u a := by rw [Category.assoc, hu a ha.le]
    have hself : (i j ≫ u a) ≫ v a ≫ p j = 𝟙 (Z j) := by
      rw [Category.assoc, ← Category.assoc (u a), hpi', hip]
    have hzero₁ : (i j ≫ u a) ≫ p j' = 0 := by
      rw [← hpi'', Category.assoc, Category.assoc, reassoc_of% huu a ha, zero_comp, comp_zero]
    have hzero₂ : i j' ≫ v a ≫ p j = 0 := by
      have h' : (u (a + 1) ≫ v (a + 1)) ≫ v a ≫ u a = 0 := by
        have := (u (a + 1) ≫ v (a + 1)) ≫= h a ha
        rw [Preadditive.comp_add, hp (a + 1) ha, Category.comp_id] at this
        exact add_eq_right.1 this
      rw [← hip'', ← hpi']
      simp only [Category.assoc] at h' ⊢
      rw [reassoc_of% h', zero_comp, comp_zero]
    rw [of_eq_sum Finset.univ out into (by
      rw [Fintype.sum_bool]
      show (v a ≫ p j) ≫ i j ≫ u a + p j' ≫ i j' = _
      rw [hpi j', Category.assoc, ← Category.assoc (p j), hpi j, hqq, h a ha])
      (fun r _ => by cases r; exacts [hip j', hself])
      (fun r _ r' _ hne => by cases r <;> cases r' <;>
        first | exact absurd rfl hne | exact hzero₁ | exact hzero₂), Fintype.sum_bool,
      show c a = of (Z j) from hc j, show c (a + 1) = of (Z j') from hc j']
    rfl
  have hlast : c n = 0 := by
    have hz : 𝟙 (Z (Fin.last n)) = 0 := by
      rw [← hip, ← Category.comp_id (i (Fin.last n)),
        show (i (Fin.last n) ≫ 𝟙 _) ≫ p (Fin.last n) =
          i (Fin.last n) ≫ (p (Fin.last n) ≫ i (Fin.last n)) ≫ p (Fin.last n) by
        simp [hip], hpi]
      simp [hn]
    refine (hc (Fin.last n)).trans ?_
    refine (of_eq_sum (ι := Empty) (Y := Empty.elim) Finset.univ (fun r => r.elim)
      (fun r => r.elim) (by simp [hz]) (fun r => r.elim) fun r => r.elim).trans ?_
    simp
  rw [Finset.sum_range_succ', hfirst, Finset.sum_congr rfl fun a ha => by
    rw [hstep a (Finset.mem_range.1 ha), show (-1 : ℤ) ^ (a + 1) • (c a + c (a + 1)) =
      (-1 : ℤ) ^ (a + 1) • c (a + 1) - (-1 : ℤ) ^ a • c a by
        simp [pow_succ, smul_add, sub_eq_add_neg, add_comm]]]
  rw [Finset.sum_range_sub (fun a => (-1 : ℤ) ^ a • c a), hlast, smul_zero, pow_zero, one_smul,
    zero_sub, neg_add_cancel]

end Canon.SplitK0

end
