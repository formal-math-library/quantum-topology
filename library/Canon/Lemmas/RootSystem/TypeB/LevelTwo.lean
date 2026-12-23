/-
The alcove of type `B_n` at level two and the root lattice in weight coordinates.
-/
import Canon.Lemmas.RootSystem.TypeB.Roots

/-!
# The alcove of type `B_n` at level two

At `ℓ = 2m`, `m = 2n + 1`, the Weyl alcove of `so(2n + 1)` consists of the weights of level at
most `2`: the weights `0`, `2ω₁`, `ω_i` for `i < n`, `2ω_n`, and the spinor weights `ω_n`,
`ω₁ + ω_n`.  The rank is written `n + 2`.

* `CartanDatum.FiniteTypes.mem_alcove_typeB_two_iff`: the list of the weights.
* `CartanDatum.FiniteTypes.weightCoord_single`: their coordinates in the basis `ε`.
* `CartanDatum.FiniteTypes.mem_closure_simpleRoot_typeB_iff`: a weight lies in the root lattice
  exactly when its last coordinate is even.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

variable {n : ℕ}

/-- Twice the coordinates of a multiple of a fundamental weight. -/
theorem weightCoord_single (i a : Fin n) (c : ℤ) :
    weightCoord (Pi.single i c) a = if a ≤ i then ((typeB n).d i : ℤ) * c else 0 := by
  rw [weightCoord, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
    Pi.single_eq_same]

/-- Twice the coordinates of the weight `0`. -/
theorem weightCoord_zero (a : Fin n) : weightCoord (0 : Fin n → ℤ) a = 0 := by
  simp [weightCoord]

/-- The coefficient of the fundamental weight `ω_i` in the pairing with the coroot of the highest
root: the marks `1, 2, …, 2, 1`. -/
theorem corootPairing_highestRoot_eq_sum (x : Fin (n + 2) → ℤ) :
    (typeB (n + 2)).corootPairing (typeB (n + 2)).highestRoot x =
      ∑ i, (if i = 0 ∨ i = Fin.last (n + 1) then 1 else 2) * x i := by
  have h := corootPairing_highestRoot_typeB x
  have hsum : weightCoord x 0 + weightCoord x 1 =
      2 * ∑ i, (if i = 0 ∨ i = Fin.last (n + 1) then 1 else 2) * x i := by
    have hone : (1 : Fin (n + 2)).val = 1 := rfl
    rw [weightCoord, weightCoord, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.2
    simp only [d_typeB, Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast <;> omega
  omega

/-- **The alcove of type `B_n` at level two.**  The weights of the alcove of `so(2n + 5)` at
`ℓ = 2 (2n + 5)` are `0`, `2ω₁`, the spinor weights `ω_last`, `ω₁ + ω_last`, the weight
`2ω_last` and the `ω_i`, `i` not the last index. -/
theorem mem_alcove_typeB_two_iff (x : Fin (n + 2) → ℤ) :
    x ∈ (typeB (n + 2)).alcove ((typeB (n + 2)).lacingNumber * (2 * n + 5)) ↔
      x = 0 ∨ x = Pi.single 0 2 ∨ x = Pi.single (Fin.last (n + 1)) 1 ∨
        x = Pi.single 0 1 + Pi.single (Fin.last (n + 1)) 1 ∨
        x = Pi.single (Fin.last (n + 1)) 2 ∨
        ∃ i, i ≠ Fin.last (n + 1) ∧ x = Pi.single i 1 := by
  have hlast : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  rw [alcove, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by rw [lacingNumber_typeB]; norm_num : 0 < _)]
  let c : Fin (n + 2) → ℤ := fun i => if i = 0 ∨ i = Fin.last (n + 1) then 1 else 2
  have hc : ∀ i, c i = if i = 0 ∨ i = Fin.last (n + 1) then 1 else 2 := fun i => rfl
  have hcp : ∀ y : Fin (n + 2) → ℤ,
      (typeB (n + 2)).corootPairing (typeB (n + 2)).highestRoot (y + (typeB (n + 2)).rho) =
        ∑ i, c i * y i + (2 * (n : ℤ) + 2) := by
    intro y
    have h1 := corootPairing_highestRoot_typeB (y + (typeB (n + 2)).rho)
    have h2 := corootPairing_highestRoot_typeB y
    have h3 := corootPairing_highestRoot_typeB (typeB (n + 2)).rho
    rw [weightCoord_add, weightCoord_add] at h1
    rw [corootPairing_highestRoot_rho_typeB] at h3
    have h4 : (typeB (n + 2)).corootPairing (typeB (n + 2)).highestRoot y = ∑ i, c i * y i :=
      corootPairing_highestRoot_eq_sum y
    omega
  simp only [alcoveOf, Set.mem_ofPred_eq, isFiniteType_typeB, isIndecomposable_typeB, true_and,
    hcp, IsDominant]
  constructor
  · rintro ⟨hdom, hlt⟩
    have hle : ∑ i, c i * x i ≤ 2 := by push_cast at hlt; omega
    have hterm : ∀ i, 0 ≤ c i * x i := fun i =>
      mul_nonneg (by simp only [hc]; split_ifs <;> norm_num) (hdom i)
    by_cases hmid : ∃ i, i ≠ 0 ∧ i ≠ Fin.last (n + 1) ∧ x i ≠ 0
    · obtain ⟨i, hi0, hil, hxi⟩ := hmid
      have hci : c i = 2 := by simp [hc, hi0, hil]
      have hrest : ∀ j, j ≠ i → c i * x i + c j * x j ≤ 2 := fun j hj => by
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => c k * x k)
          (Finset.subset_univ {i, j}) (fun k _ _ => hterm k)
        rw [Finset.sum_pair hj.symm] at h
        omega
      have hxi1 : x i = 1 := by
        have h1 := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ i)
        rw [hci] at h1
        have := hdom i
        omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hil, ?_⟩))))
      funext j
      by_cases hj : j = i
      · simp [hj, hxi1]
      · rw [Pi.single_eq_of_ne hj]
        have h := hrest j hj
        rw [hci, hxi1] at h
        have h0 := hdom j
        have hcj : 1 ≤ c j := by simp only [hc]; split_ifs <;> norm_num
        nlinarith
    · push Not at hmid
      have hx : x = Pi.single 0 (x 0) + Pi.single (Fin.last (n + 1)) (x (Fin.last (n + 1))) := by
        funext j
        by_cases h0 : j = 0
        · subst h0
          simp [hlast]
        · by_cases hl : j = Fin.last (n + 1)
          · subst hl
            simp [hlast.symm]
          · simp [h0, hl, hmid j h0 hl]
      have hs : ∑ i, c i * x i = x 0 + x (Fin.last (n + 1)) := by
        rw [Fintype.sum_eq_add 0 (Fin.last (n + 1)) hlast fun j hj => by
          rw [hmid j hj.1 hj.2, mul_zero]]
        simp [hc]
      have h0 := hdom 0
      have hl := hdom (Fin.last (n + 1))
      rw [hs] at hle
      have hcases : x 0 = 0 ∧ x (Fin.last (n + 1)) = 0 ∨
          x 0 = 0 ∧ x (Fin.last (n + 1)) = 1 ∨ x 0 = 0 ∧ x (Fin.last (n + 1)) = 2 ∨
          x 0 = 1 ∧ x (Fin.last (n + 1)) = 0 ∨ x 0 = 1 ∧ x (Fin.last (n + 1)) = 1 ∨
          x 0 = 2 ∧ x (Fin.last (n + 1)) = 0 := by omega
      rcases hcases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        rw [a, b] at hx <;>
        (try simp only [Pi.single_zero, zero_add, add_zero] at hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hlast, hx⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inl hx)
  · intro h
    have key : ∀ (i : Fin (n + 2)) (b : ℤ), ∑ j, c j * (Pi.single i b : Fin (n + 2) → ℤ) j =
        c i * b := fun i b => by
      rw [Fintype.sum_eq_single i fun j hj => by simp [hj], Pi.single_eq_same]
    have hnn : ∀ (i : Fin (n + 2)) (b : ℤ), 0 ≤ b → ∀ j,
        (0 : ℤ) ≤ (Pi.single i b : Fin (n + 2) → ℤ) j := fun i b hb j => by
      rw [Pi.single_apply]
      split_ifs <;> omega
    have hc0 : c 0 = 1 := by simp [hc]
    have hcl : c (Fin.last (n + 1)) = 1 := by simp [hc]
    rcases h with rfl | rfl | rfl | rfl | rfl | ⟨i, -, rfl⟩
    · exact ⟨fun j => le_rfl, by simp⟩
    · exact ⟨hnn _ _ (by norm_num), by rw [key, hc0]; push_cast; omega⟩
    · exact ⟨hnn _ _ (by norm_num), by rw [key, hcl]; push_cast; omega⟩
    · refine ⟨fun j => ?_, ?_⟩
      · rw [Pi.add_apply]
        exact add_nonneg (hnn _ _ zero_le_one j) (hnn _ _ zero_le_one j)
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, key, hc0, hcl]
        push_cast
        omega
    · exact ⟨hnn _ _ (by norm_num), by rw [key, hcl]; push_cast; omega⟩
    · refine ⟨hnn _ _ (by norm_num), ?_⟩
      rw [key]
      simp only [hc]
      split_ifs <;> push_cast <;> omega

/-- The weight of an element of the root lattice lies in the subgroup of the simple roots. -/
theorem toWeight_mem_closure (β : Fin n → ℤ) :
    (typeB n).toWeight β ∈ AddSubgroup.closure (Set.range (typeB n).simpleRoot) := by
  rw [toWeight]
  exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _

/-- A weight of type `B_n` lies in the root lattice exactly when its last coordinate is even. -/
theorem mem_closure_simpleRoot_typeB_iff (x : Fin (n + 1) → ℤ) :
    x ∈ AddSubgroup.closure (Set.range (typeB (n + 1)).simpleRoot) ↔
      Even (x (Fin.last n)) := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      simp only [simpleRoot, typeB, Matrix.transpose_apply, CartanMatrix.B, Matrix.of_apply,
        Fin.ext_iff, Fin.val_last]
      have := i.2
      split_ifs <;> first | (simp; done) | omega
    | zero => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | neg a _ ha => simpa using ha
  · rintro ⟨c, hc⟩
    have hev : ∀ a, 2 ∣ weightCoord x a := by
      intro a
      rw [weightCoord]
      refine Finset.dvd_sum fun i _ => ?_
      rw [d_typeB]
      split_ifs with h1 h2
      · have : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [this, hc]
        exact Dvd.intro c (by push_cast; ring)
      · exact Dvd.intro _ rfl
      · exact dvd_zero _
    choose v hv using hev
    have hx : x = (typeB (n + 1)).toWeight (epsRoot v) := weightCoord_injective <| funext fun a => by
      rw [weightCoord_toWeight, epsCoord_epsRoot, hv a]
    rw [hx]
    exact toWeight_mem_closure _

end FiniteTypes

end CartanDatum

end QuantumGroup
