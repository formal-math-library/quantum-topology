import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Mathlib.Tactic.LinearCombination

/-!
# The tail of W10.3 and W10.4 behind five chain edges

In the graph of W10.3 or W10.4 with a univalent branch the weights are determined by `d` up to the
vertex `V` at depth eight below the tail. If the weights drop by the root `p < 1` of
`p + p⁻¹ = d` from there on, a vertex at depth thirteen has weight at most `p ^ 5 V`, which is
less than one for `5 < d ^ 2 ≤ 21 / 4`.

## Main results

* `FarTopology.Subf.weedTenThree_drop_lt_one`: the bound.
* `FarTopology.Subf.depth_ne_thirteen_of_weedTenThree`: the tail ends before depth thirteen.
-/

namespace FarTopology.Subf

open GapArithmetic Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

/-- The weight `V` below the tail times the fifth power of the drop is less than one. The chain
ends in a univalent branch `P` and a branch `a` with children `B` and `C`; `C` carries two
leaves, `B` a leaf `U` and `V`. -/
theorem weedTenThree_drop_lt_one {d p P a B C l U V : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2)
    (h21 : d ^ 2 ≤ 21 / 4) (hp : 0 < p) (hp1 : p < 1) (hroot : p + p⁻¹ = d)
    (htop : cheb d 4 + (P + a) = d * cheb d 5) (hP : cheb d 5 = d * P)
    (ha : cheb d 5 + (B + C) = d * a) (hC : a + (l + l) = d * C) (hl : C = d * l)
    (hB : a + (U + V) = d * B) (hU : B = d * U) : p ^ 5 * V < 1 := by
  obtain ⟨X, hX⟩ : ∃ X, X = d ^ 2 := ⟨_, rfl⟩
  simp only [cheb_add_two, cheb_one, cheb_zero, zero_add] at htop hP ha
  have hp0 := hp.ne'
  have hpb : p ≤ 31 / 50 := by
    have h : (2236 : ℝ) / 1000 ≤ d := by nlinarith
    have hsq : p ^ 2 = d * p - 1 := by
      rw [← hroot]
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.2 h) hp.le]
  have hdX : 2236 / 1000 + 22 / 100 * (X - 5) ≤ d := by nlinarith
  have ea : a = X ^ 3 - 6 * X ^ 2 + 10 * X - 4 := by
    refine mul_left_cancel₀ hd.ne' ?_
    rw [hX]
    linear_combination d * htop + hP
  have eC : (X - 2) * C = d * a := by linear_combination -d * hC - 2 * hl + C * hX
  have eV : (X - 2) * V =
      (X - 1) * ((X - 3) * a - (X - 2) * (X ^ 2 - 4 * X + 3)) - (X - 2) * a := by
    refine mul_left_cancel₀ hd.ne' ?_
    rw [hX] at eC ⊢
    linear_combination (d ^ 2 - 2) * d * hB + (d ^ 2 - 2) * hU +
      (d ^ 2 - 1) * (d ^ 2 - 2) * ha - (d ^ 2 - 1) * eC
  have hq : 0 < p⁻¹ := inv_pos.2 hp
  have hqd : d - 31 / 50 ≤ p⁻¹ := by linarith
  have hq5 : (p⁻¹) ^ 5 = (X ^ 2 - 3 * X + 1) * p⁻¹ - d * (X - 2) := by
    have hq2 : (p⁻¹) ^ 2 = d * p⁻¹ - 1 := by
      rw [← hroot]
      field_simp
      ring
    rw [hX]
    linear_combination ((p⁻¹) ^ 3 + d * (p⁻¹) ^ 2 + (d ^ 2 - 1) * p⁻¹ + (d ^ 3 - 2 * d)) * hq2
  have hn : 0 < X ^ 2 - 3 * X + 1 := by nlinarith
  have hV : V < (p⁻¹) ^ 5 := by
    refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ X - 2 by linarith)
    rw [eV, ea, hq5]
    obtain ⟨t, rfl⟩ : ∃ t, X = t + 5 := ⟨X - 5, by ring⟩
    have ht : 0 ≤ t := by linarith
    have ht' : t ≤ 1 / 4 := by linarith
    have h2 := mul_le_mul_of_nonneg_left ht' ht
    have h3 := mul_le_mul_of_nonneg_left ht' (pow_nonneg ht 2)
    have h4 := mul_le_mul_of_nonneg_left ht' (pow_nonneg ht 3)
    have h5' := mul_le_mul_of_nonneg_left ht' (pow_nonneg ht 4)
    have hm : 0 ≤ (t + 5) ^ 2 - 4 * (t + 5) + 3 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqd hn.le)
        (show (0 : ℝ) ≤ t + 5 - 2 by linarith),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdX hm)
        (show (0 : ℝ) ≤ t + 5 - 2 by linarith)]
  calc p ^ 5 * V < p ^ 5 * (p⁻¹) ^ 5 := mul_lt_mul_of_pos_left hV (pow_pos hp 5)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]

variable {V : Type*} {G : WGraph V}

/-- **No vertex at depth thirteen.** -/
theorem depth_ne_thirteen_of_weedTenThree {d p : ℝ} (g : G.IsGraded d) (hd : 0 < d)
    (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) (hp : 0 < p) (hp1 : p < 1) (hroot : p + p⁻¹ = d)
    (hdrop : ∀ k, 8 ≤ k → HasDropAt G p k) {c : ℕ → V} (hc : G.IsChainOf 6 c) {lv : ℕ → List V}
    (hlv : ∀ i, i ≤ 9 → IsLevelList G i (lv i))
    (r₆ : (lv 6).map (levelRow G (lv 5)) = [[1], [1]])
    (r₇ : (lv 7).map (levelRow G (lv 6)) = [[0, 1], [0, 1]])
    (r₈ : (lv 8).map (levelRow G (lv 7)) = [[0, 1], [0, 1], [1, 0], [1, 0]])
    (r₉ : (lv 9).map (levelRow G (lv 8)) = [[0, 1, 0, 0]] ∨
      (lv 9).map (levelRow G (lv 8)) = [[0, 0, 0, 1]]) (z : V) : G.depth z ≠ 13 := by
  obtain ⟨P, Q, h6⟩ := List.length_eq_two.1
    (show (lv 6).length = 2 by simpa using congrArg List.length r₆)
  obtain ⟨R₀, R₁, h7⟩ := List.length_eq_two.1
    (show (lv 7).length = 2 by simpa using congrArg List.length r₇)
  obtain ⟨S₀, S₁, S₂, S₃, h8⟩ : ∃ S₀ S₁ S₂ S₃, lv 8 = [S₀, S₁, S₂, S₃] := by
    have : (lv 8).length = 4 := by simpa using congrArg List.length r₈
    match hl : lv 8, this with
    | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
  obtain ⟨W, h9⟩ := List.length_eq_one_iff.1
    (show (lv 9).length = 1 by rcases r₉ with e | e <;> simpa using congrArg List.length e)
  have h5' := levelList_eq_chain hc (show 5 < 6 by omega) (hlv 5 (by omega))
  have h4' := levelList_eq_chain hc (show 4 < 6 by omega) (hlv 4 (by omega))
  have L5 : IsLevelList G 5 [c 5] := h5' ▸ hlv 5 (by omega)
  have L4 : IsLevelList G 4 [c 4] := h4' ▸ hlv 4 (by omega)
  have L6 : IsLevelList G 6 [P, Q] := h6 ▸ hlv 6 (by omega)
  have L7 : IsLevelList G 7 [R₀, R₁] := h7 ▸ hlv 7 (by omega)
  have L8 : IsLevelList G 8 [S₀, S₁, S₂, S₃] := h8 ▸ hlv 8 (by omega)
  have L9 : IsLevelList G 9 [W] := h9 ▸ hlv 9 (by omega)
  rw [h5', h6] at r₆
  rw [h6, h7] at r₇
  rw [h7, h8] at r₈
  rw [h8, h9] at r₉
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at r₆ r₇ r₈ r₉
  have hc4 : G.adj (c 5) (c 4) = 1 := (g.adj_comm _ _).trans (hc.2 4 (by omega))
  have htop := sum_map_add_sum_map_eq g L4 (above := [P, Q]) L6 (w := c 5) ((L5.2 _).1 (by simp))
  have hP := sum_map_add_sum_map_eq g L5 (above := [R₀, R₁]) L7 (w := P) ((L6.2 _).1 (by simp))
  have hQ := sum_map_add_sum_map_eq g L5 (above := [R₀, R₁]) L7 (w := Q) ((L6.2 _).1 (by simp))
  have hR₀ := sum_map_add_sum_map_eq g L6 (above := [S₀, S₁, S₂, S₃]) L8 (w := R₀)
    ((L7.2 _).1 (by simp))
  have hR₁ := sum_map_add_sum_map_eq g L6 (above := [S₀, S₁, S₂, S₃]) L8 (w := R₁)
    ((L7.2 _).1 (by simp))
  have hS₀ := sum_map_add_sum_map_eq g L7 (above := [W]) L9 (w := S₀) ((L8.2 _).1 (by simp))
  have hS₁ := sum_map_add_sum_map_eq g L7 (above := [W]) L9 (w := S₁) ((L8.2 _).1 (by simp))
  have hS₂ := sum_map_add_sum_map_eq g L7 (above := [W]) L9 (w := S₂) ((L8.2 _).1 (by simp))
  have hS₃ := sum_map_add_sum_map_eq g L7 (above := [W]) L9 (w := S₃) ((L8.2 _).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₆, r₇, r₈, hc4,
    g.adj_comm _ (c 5), g.wt_chain_eq_cheb hc 5 (by omega), g.wt_chain_eq_cheb hc 4 (by omega),
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at htop hP hQ hR₀ hR₁ hS₀ hS₁ hS₂ hS₃
  intro hz
  obtain ⟨S, hS, hSW, hlt⟩ : ∃ S, (∀ u, G.depth u = 8 → G.adj u W ≠ 0 → u = S) ∧
      G.adj S W ≠ 0 ∧ p ^ 5 * G.wt S < 1 := by
    have hu : ∀ u, G.depth u = 8 → u = S₀ ∨ u = S₁ ∨ u = S₂ ∨ u = S₃ := fun u hu => by
      simpa using (L8.2 u).2 hu
    rcases r₉ with r₉ | r₉
    · simp only [r₉, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hS₀ hS₁ hS₂ hS₃
      refine ⟨S₁, fun u h h' => ?_, by simp [r₉], weedTenThree_drop_lt_one hd h5 h21 hp hp1 hroot
        htop hP (a := G.wt Q) (B := G.wt R₁) (C := G.wt R₀) (l := G.wt S₂) (U := G.wt S₀)
        (by linear_combination hQ) (by
          rw [show G.wt S₃ = G.wt S₂ from mul_left_cancel₀ hd.ne' (hS₃.symm.trans hS₂)] at hR₀
          linear_combination hR₀) hS₂ (by linear_combination hR₁) hS₀⟩
      rcases hu u h with rfl | rfl | rfl | rfl <;> simp_all
    · simp only [r₉, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hS₀ hS₁ hS₂ hS₃
      refine ⟨S₃, fun u h h' => ?_, by simp [r₉], weedTenThree_drop_lt_one hd h5 h21 hp hp1 hroot
        htop hP (a := G.wt Q) (B := G.wt R₀) (C := G.wt R₁) (l := G.wt S₀) (U := G.wt S₂)
        (by linear_combination hQ) (by
          rw [show G.wt S₁ = G.wt S₀ from mul_left_cancel₀ hd.ne' (hS₁.symm.trans hS₀)] at hR₁
          linear_combination hR₁) hS₀ (by linear_combination hR₀) hS₂⟩
      rcases hu u h with rfl | rfl | rfl | rfl <;> simp_all
  have hbound : ∀ i v, G.depth v = 8 + (i + 1) → G.wt v ≤ p ^ (i + 1) * G.wt S := by
    intro i
    induction i with
    | zero =>
      intro v hv
      obtain rfl : v = W := List.mem_singleton.1 ((L9.2 v).2 hv)
      simpa using hdrop 8 le_rfl S v ((L8.2 S).1 (by
        obtain ⟨u, hu, huv⟩ := g.exists_parent v (by omega)
        have := hS u (by omega) huv
        subst this
        exact (L8.2 u).2 (by omega))) hv hSW
    | succ i ih =>
      intro v hv
      obtain ⟨u, hu, huv⟩ := g.exists_parent v (by omega)
      rw [pow_succ', mul_assoc]
      exact (hdrop (8 + (i + 1)) (by omega) u v (by omega) (by omega) huv).trans
        (mul_le_mul_of_nonneg_left (ih u (by omega)) hp.le)
  exact absurd (g.one_le_wt z) (not_le.2 ((hbound 4 z (by omega)).trans_lt hlt))

end FarTopology.Subf
