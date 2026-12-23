/-
No vector of a level of a chain vanishes.
-/
import Canon.Lemmas.WRT.LarsenWang.ChainVectors
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The levels of a chain are full

Along the two edges of the levels the ratio of the steps is a quotient of differences of powers,
which does not vanish; inside, the relation of the first curve carries the nonvanishing down.  So
the level of the colour `1` has more independent vectors than the level above it, and the step
upwards kills one.

## Main results

* `WRT.LarsenWang.IsCommutingPair.chainVector_ne_zero`;
* `WRT.LarsenWang.IsCommutingPair.exists_killed`: a vector of colour one killed upwards.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace WRT.LarsenWang.IsCommutingPair

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y w : Module.End ℂ V}
  (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (h : IsCommutingPair A m x y w)
include hA h

/-- The steps along an edge. -/
theorem edge_step {j : ℕ} (hj : j + 3 ≤ m) {l₀ : ℤ} (hl₀ : l₀ = 1 ∨ l₀ = -2) {v : V}
    (hx : x v = colourValue A ((m : ℤ) - 1 - j) • v)
    (hw : w v = colourValue A (l₀ + j) • v)
    (h1 : intProj A m w (l₀ + j + 1) (levelProj A m x ((j : ℤ) - 1) (y v)) = 0)
    (h2 : intProj A m w (l₀ + j) (levelProj A m x j (y (levelProj A m x ((j : ℤ) - 1) (y v)))) =
        edgeRatio A (2 * l₀ + 1) j • v) :
    intProj A m w (l₀ + j)
        (levelProj A m x j (y (intProj A m w (l₀ + j + 1) (levelProj A m x ((j : ℤ) + 1) (y v))))) =
      edgeRatio A (2 * l₀ + 1) (j + 1) • v := by
  set l := l₀ + (j : ℤ) with hl
  set g := edgeRatio A (2 * l₀ + 1) j with hg
  have hjm := levelIndex_lt (m := m) (show j + 1 ≤ m by omega)
  have hlm : colourIndex l < m := by
    unfold colourIndex; split_ifs <;> omega
  have hQv : intProj A m w l v = v := h.second.left.intProj_self hA hlm.le hw
  have hPv : levelProj A m x j v = v := h.first.left.intProj_self hA hjm.le hx
  set U := levelProj A m x ((j : ℤ) - 1) (y v)
  set Rp :=
      intProj A m w l (levelProj A m x j (y
          (intProj A m w (l + 1) (levelProj A m x ((j : ℤ) + 1) (y v)))))
  set Rm :=
      intProj A m w l (levelProj A m x j (y
          (intProj A m w (l - 1) (levelProj A m x ((j : ℤ) + 1) (y v)))))
  have hRsum : intProj A m w l (levelProj A m x j (y (levelProj A m x ((j : ℤ) + 1) (y v)))) = Rp +
      Rm := by
    conv_lhs => rw [h.second.left.apply_eq_add_int hA h.second.serre_left hlm hw]
    simp only [map_add, h.level_colour_comm, Rp, Rm]
  have hU : intProj A m w l (levelProj A m x j (y (intProj A m w (l - 1) U))) = g • v := by
    rw [← h2]
    congr 3
    have hUU : U = intProj A m w (l + 1) U + intProj A m w (l - 1) U := by
      show levelProj A m x ((j : ℤ) - 1) (y v) = _
      conv_lhs => rw [h.second.left.apply_eq_add_int hA h.second.serre_left hlm hw]
      rw [map_add, h.level_colour_comm, h.level_colour_comm]
    rw [h1, zero_add] at hUU
    exact hUU.symm
  have hX := congrArg (intProj A m w l)
      (h.first.left.int_path hA h.first.serre_left hjm hx h.first.serre_right
    ((m : ℤ) - 1 - j))
  rw [map_add, map_smul, map_smul, map_smul, ← two_mul, weight_up, weight_down,
    show (m : ℤ) - 1 - j + 1 = (m : ℤ) - 1 - ((j : ℤ) - 1) by ring,
    show (m : ℤ) - 1 - j - 1 = (m : ℤ) - 1 - ((j : ℤ) + 1) by ring,
    h.first.left.intProj_self hA hjm.le hx, hQv] at hX
  simp only [← levelProj.eq_1] at hX
  rw [h2, hRsum] at hX
  have hW := congrArg (levelProj A m x j) (h.second.left.int_path hA h.second.serre_left hlm hw
    h.second.serre_right l)
  rw [map_add, map_smul, map_smul, map_smul, h.level_colour_comm, h.level_colour_comm, hQv, hPv,
    ← two_mul, weight_up, weight_down] at hW
  have hmid : ∀ a : ℤ, intProj A m w l (levelProj A m x j (y (intProj A m w a (y v)))) =
      intProj A m w l (levelProj A m x j (y
          (intProj A m w a (levelProj A m x ((j : ℤ) + 1) (y v))))) +
              intProj A m w l (levelProj A m x j (y (intProj A m w a U))) := fun a => by
    conv_lhs => rw [h.apply_split hA hjm hx]
    simp only [map_add, U]
  rw [hmid, hmid, h1, map_zero, map_zero, map_zero, add_zero, hU] at hW
  have hd := powerDiff_ne_zero_of_bound hA (n := (2 : ℤ)) (by norm_num) (by omega) (by omega)
  set cu := -(powerDiff A 2 * powerDiff A (2 * ((m : ℤ) - 1 - j) + 3))
  set cd := powerDiff A 2 * powerDiff A (2 * ((m : ℤ) - 1 - j) - 1)
  set cp := -(powerDiff A 2 * powerDiff A (2 * l + 3))
  set cm := powerDiff A 2 * powerDiff A (2 * l - 1)
  have e1 : cu = -(powerDiff A 2 * powerDiff A (2 * (j : ℤ) + 2 - 2)) := by
    rw [← powerDiff_half_sub hA (2 * (j : ℤ) + 2 - 2)]
    simp only [cu]; push_cast; ring_nf
  have e2 : cd = powerDiff A 2 * powerDiff A (2 * (j : ℤ) + 2 + 2) := by
    rw [← powerDiff_half_sub hA (2 * (j : ℤ) + 2 + 2)]
    simp only [cd]; push_cast; ring_nf
  have e3 : colourValue A ((m : ℤ) - 1 - j) = -powerValue A (2 * (j : ℤ) + 2) := by
    rw [← powerValue_half_sub hA, colourValue]
    push_cast; ring_nf
  have e4 : colourValue A l = powerValue A (2 * l + 1) := rfl
  have hq : powerDiff A (2 * l + 1) ≠ 0 :=
    powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)
  have ha2 : powerDiff A (2 * (j : ℤ) + 2 + 2) ≠ 0 :=
    powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)
  have ha : powerDiff A (2 * (j : ℤ) + 2) ≠ 0 :=
    powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)
  have hq2 : powerDiff A (2 * l + 1 - 2) ≠ 0 :=
    powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)
  have hg' : g * (powerDiff A (2 * (j : ℤ) + 2) * powerDiff A (2 * l + 1 - 2)) =
      powerDiff A (2 * (j : ℤ) + 2 - 2) * powerDiff A (2 * l + 1) := by
    rw [hg, edgeRatio, show 2 * l₀ + 1 + 2 * (j : ℤ) = 2 * l + 1 by rw [hl]; ring,
      show (2 * (j : ℤ) + 2 - 2) = 2 * j by ring, div_mul_cancel₀ _ (mul_ne_zero ha hq2)]
  have hg1 : edgeRatio A (2 * l₀ + 1) (j + 1) * (powerDiff A (2 * (j : ℤ) + 2 + 2) *
      powerDiff A (2 * l + 1)) = powerDiff A (2 * (j : ℤ) + 2) * powerDiff A (2 * l + 1 + 2) := by
    rw [edgeRatio, show 2 * l₀ + 1 + 2 * ((j + 1 : ℕ) : ℤ) - 2 = 2 * l + 1 by
        rw [hl]; push_cast; ring,
      show 2 * l₀ + 1 + 2 * ((j + 1 : ℕ) : ℤ) = 2 * l + 1 + 2 by rw [hl]; push_cast; ring,
      show 2 * ((j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 2 by push_cast; ring,
      div_mul_cancel₀ _ (mul_ne_zero ha2 hq)]
  have hkey : cd * -(powerDiff A 2 ^ 2 * colourValue A l) -
      cm * -(powerDiff A 2 ^ 2 * colourValue A ((m : ℤ) - 1 - j)) - g * (cm * (cd - cu)) =
      edgeRatio A (2 * l₀ + 1) (j + 1) * (cd * (cp - cm)) := by
    have h3 := edge_identity A (2 * (j : ℤ) + 2) (2 * l + 1)
    have h4 := powerDiff_add_powerDiff A (2 * (j : ℤ) + 2)
    have h5 := powerDiff_add_powerDiff A (2 * l + 1)
    rw [e1, e2, e3, e4]
    simp only [cp, cm, show 2 * l + 3 = 2 * l + 1 + 2 by ring,
      show 2 * l - 1 = 2 * l + 1 - 2 by ring]
    linear_combination -powerDiff A 2 ^ 2 * h3
      - powerDiff A 2 ^ 2 * powerDiff A (2 * l + 1 - 2) * g * h4
      - powerDiff A 2 ^ 2 * powerValue A 2 * hg'
      + powerDiff A 2 ^ 2 * powerDiff A (2 * (j : ℤ) + 2 + 2) *
        edgeRatio A (2 * l₀ + 1) (j + 1) * h5
      + powerDiff A 2 ^ 2 * powerValue A 2 * hg1
  have hdet : cd * (cp - cm) ≠ 0 := by
    have h5 := powerDiff_add_powerDiff A (2 * l + 1)
    rw [e2]
    simp only [cp, cm, show 2 * l + 3 = 2 * l + 1 + 2 by ring,
      show 2 * l - 1 = 2 * l + 1 - 2 by ring]
    rw [show -(powerDiff A 2 * powerDiff A (2 * l + 1 + 2)) -
      powerDiff A 2 * powerDiff A (2 * l + 1 - 2) =
        -(powerDiff A 2 * (powerValue A 2 * powerDiff A (2 * l + 1))) by
      linear_combination -powerDiff A 2 * h5]
    exact mul_ne_zero (mul_ne_zero hd ha2) (neg_ne_zero.2 (mul_ne_zero hd
      (mul_ne_zero (powerValue_two_ne_zero hA (by omega)) hq)))
  refine smul_right_injective V hdet ?_
  show (cd * (cp - cm)) • Rp = (cd * (cp - cm)) • (edgeRatio A (2 * l₀ + 1) (j + 1) • v)
  rw [smul_smul, mul_comm (cd * (cp - cm)) (edgeRatio A _ _), ← hkey]
  linear_combination (norm := module) cd • hW - cm • hX

variable {u : V} (hux : x u = colourValue A ((m : ℤ) - 1) • u)
  (huw : w u = colourValue A (1 : ℤ) • u) (hu0 : u ≠ 0)
include hux huw hu0

/-- The two edges: no vector vanishes, and the step back is the ratio. -/
theorem edge_chain {l₀ : ℤ} (hl₀ : l₀ = 1 ∨ l₀ = -2) {kk : ℕ → ℕ} (hk : ∀ j, kk j ≤ j)
    (hmin : ∀ j, min (kk (j + 1)) j = kk j)
    (hidx : ∀ j : ℕ, colourIndex (1 + (j : ℤ) - 2 * kk j) = colourIndex (l₀ + j)) (j : ℕ)
    (hj : j + 2 ≤ m) :
    chainVector A m x y w u j (kk j) ≠
        0 ∧ (intProj A m w) (l₀ + j + 1)
            (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j (kk j)))) = 0 ∧
      intProj A m w (l₀ + j)
          (levelProj A m x j (y
              (levelProj A m x ((j : ℤ) - 1) (y (chainVector A m x y w u j (kk j)))))) =
        edgeRatio A (2 * l₀ + 1) j • chainVector A m x y w u j (kk j) := by
  have hval : ∀ i : ℕ, colourValue A (1 + (i : ℤ) - 2 * kk i) = colourValue A (l₀ + i) :=
    fun i => by rw [← colourValue_colourIndex, hidx, colourValue_colourIndex]
  induction j with
  | zero =>
    have h0 : kk 0 = 0 := Nat.le_zero.1 (hk 0)
    have hP : ∀ v : V, levelProj A m x (((0 : ℕ) : ℤ) - 1) v = 0 := fun v =>
      intProj_eq_zero (by unfold colourIndex; split_ifs <;> omega) v
    refine ⟨by rw [h0]; simpa [chainVector] using hu0, by rw [hP, map_zero], ?_⟩
    rw [hP, map_zero, map_zero, map_zero]
    simp [edgeRatio, powerDiff]
  | succ j ih =>
    obtain ⟨hne, h1, h2⟩ := ih (by omega)
    have hkj := hk j
    have hx' := apply_first hA h hux j (kk j)
    have hw' := apply_second hA h huw j (kk j)
    rw [hval] at hw'
    have hstep := edge_step hA h (by omega) hl₀ hx' hw' h1 h2
    have he : chainVector A m x y w u (j + 1) (kk (j + 1)) =
        intProj A m w (l₀ + j + 1)
            (levelProj A m x ((j : ℤ) + 1) (y (chainVector A m x y w u j (kk j)))) := by
      rw [← h.level_colour_comm]
      simp only [chainVector, hmin]
      rw [intProj_congr (A := A) (x := w) (show colourIndex (1 + ((j : ℤ) + 1) - 2 * kk (j + 1)) =
        colourIndex (l₀ + j + 1) by
        have h3 := hidx (j + 1)
        push_cast at h3
        rwa [← add_assoc l₀] at h3)]
    rw [← he] at hstep
    have hwn := apply_second hA h huw (j + 1) (kk (j + 1))
    rw [hval] at hwn
    have hnm : colourIndex (l₀ + (j + 1 : ℕ)) < m := by
      unfold colourIndex; split_ifs <;> omega
    have habs :
        intProj A m w (l₀ + j + 1 + 1)
            (levelProj A m x j (y (chainVector A m x y w u (j + 1) (kk (j + 1))))) = 0 :=
      intProj_eq_zero_of_absent hA h huw (by omega) (fun k hk' he' => by
        rw [colourIndex_eq_iff] at he'
        omega) (step_back_mem hA h hux huw j (by omega) _ (chainVector_mem _ (hk _)))
    have hback : levelProj A m x j (y (chainVector A m x y w u (j + 1) (kk (j + 1)))) =
        edgeRatio A (2 * l₀ + 1) (j + 1) • chainVector A m x y w u j (kk j) := by
      conv_lhs => rw [h.second.left.apply_eq_add_int hA h.second.serre_left hnm hwn]
      rw [map_add, h.level_colour_comm, h.level_colour_comm,
        show l₀ + ((j + 1 : ℕ) : ℤ) - 1 = l₀ + j by push_cast; ring,
        show l₀ + ((j + 1 : ℕ) : ℤ) + 1 = l₀ + j + 1 + 1 by push_cast; ring, hstep, habs,
        zero_add]
    have hg0 : edgeRatio A (2 * l₀ + 1) (j + 1) ≠ 0 := by
      unfold edgeRatio
      exact div_ne_zero
        (mul_ne_zero (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega))
          (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)))
        (mul_ne_zero (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega))
          (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)))
    refine ⟨fun h0 => ?_, ?_, ?_⟩
    · rw [h0, map_zero, map_zero, map_zero] at hstep
      exact hne ((smul_eq_zero.1 hstep.symm).resolve_left hg0)
    · rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring,
        show l₀ + ((j + 1 : ℕ) : ℤ) + 1 = l₀ + j + 1 + 1 by push_cast; ring]
      exact habs
    · rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, hback, map_smul, map_smul, map_smul,
        show l₀ + ((j + 1 : ℕ) : ℤ) = l₀ + j + 1 by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring, ← he]

/-- **No vector of a level vanishes.** -/
theorem chainVector_ne_zero : ∀ j, j + 2 ≤ m → ∀ k ≤ j, chainVector A m x y w u j k ≠ 0 := by
  intro j
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro hj k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (edge_chain hA h hux huw hu0 (l₀ := 1) (Or.inl rfl) (kk := fun _ => 0)
      (fun j => Nat.zero_le j) (fun j => by simp) (fun j => by simp) j hj).1
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact (edge_chain hA h hux huw hu0 (l₀ := -2) (Or.inr rfl) (kk := id) (fun j => le_rfl)
      (fun j => min_eq_right (Nat.le_succ j))
      (fun j => by rw [colourIndex_eq_iff]; simp only [id]; omega) k hj).1
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hk' : k ≤ j := by omega
  have hne := ih (j + 1) (by omega) (by omega)
  obtain ⟨a, ha0, ha⟩ := step_down_below hA h hux huw j (by omega) k hk'
  set l : ℤ := 1 + (j : ℤ) - 2 * k with hl
  set v := chainVector A m x y w u (j + 1) (k + 1)
  have hx' : x v = colourValue A ((m : ℤ) - 1 - (j + 1 : ℕ)) • v :=
    apply_first hA h hux (j + 1) (k + 1)
  have hw' : w v = colourValue A (l - 1) • v := by
    rw [show l - 1 = 1 + ((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) by rw [hl]; push_cast; ring]
    exact apply_second hA h huw (j + 1) (k + 1)
  have hlm : colourIndex (l - 1) < m := by unfold colourIndex; split_ifs <;> omega
  have hjm := levelIndex_lt (m := m) (show j + 1 + 1 ≤ m by omega)
  obtain ⟨β, hβ⟩ := exists_eq_smul hA h huw (k := k) (show j + 2 ≤ m by omega)
    (step_back_mem hA h hux huw j (by omega) v (chainVector_mem _ (by omega)))
  rw [← hl] at hβ
  have hβ0 : β ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hβ
    have h1 : ⟪v, y (chainVector A m x y w u j k)⟫_ℂ = a * ⟪v, v⟫_ℂ := by
      rw [← inner_smul_right, ← ha]
      conv_lhs => rw [← h.second.left.intProj_self hA hlm.le hw',
        ← h.first.left.intProj_self hA hjm.le hx']
      rw [intProj, intProj, h.second.left.isSymmetric_colourProj hA,
        h.first.left.isSymmetric_colourProj hA]
      refine congrArg _ ?_
      show levelProj A m x ((j + 1 : ℕ) : ℤ)
          (intProj A m w (l - 1) (y (chainVector A m x y w u j k))) = _
      rw [h.level_colour_comm, Nat.cast_succ]
      rfl
    have hej : intProj A m w l (levelProj A m x j (chainVector A m x y w u j k)) =
        chainVector A m x y w u j k := by
      rw [show levelProj A m x (j : ℤ) (chainVector A m x y w u j k) =
          chainVector A m x y w u j k from h.first.left.intProj_self hA
        (levelIndex_lt (by omega)).le (apply_first hA h hux j k), intProj_chainVector hA h huw
        (by omega) hk', if_pos rfl]
    have h2 : ⟪v, y (chainVector A m x y w u j k)⟫_ℂ = 0 := by
      rw [← h.first.right.isSymmetric, ← hej, intProj,
        ← h.second.left.isSymmetric_colourProj hA, levelProj, intProj,
        ← h.first.left.isSymmetric_colourProj hA]
      show ⟪levelProj A m x j (intProj A m w l (y v)), _⟫_ℂ = 0
      rw [h.level_colour_comm, hβ, inner_zero_left]
    rw [h2, eq_comm, mul_eq_zero, inner_self_eq_zero] at h1
    exact h1.elim ha0 (hne (k + 1) (by omega))
  intro hzero
  have hX := congrArg (intProj A m w (l + 1)) (h.first.left.int_path hA h.first.serre_left hjm hx'
    h.first.serre_right ((m : ℤ) - 1 - (j + 1 : ℕ)))
  rw [map_add, map_smul, map_smul, map_smul, ← two_mul, weight_up, weight_down,
    h.first.left.intProj_self hA hjm.le hx',
    show (m : ℤ) - 1 - (j + 1 : ℕ) + 1 = (m : ℤ) - 1 - (j : ℤ) by push_cast; ring,
    show (m : ℤ) - 1 - (j + 1 : ℕ) - 1 = (m : ℤ) - 1 - ((j : ℤ) + 2) by push_cast; ring] at hX
  simp only [← levelProj.eq_1] at hX
  have hQv : intProj A m w (l + 1) v = 0 :=
    (h.second.left.intProj_of_eigen hA hlm.le hw' _).trans
      (if_neg (by rw [colourIndex_eq_iff]; omega))
  have hfar : ∀ z : V, intProj A m w (l + 1) (y (intProj A m w (l - 2) z)) = 0 := fun z =>
    h.second.left.intProj_apply_eq_zero hA h.second.serre_left
      (by unfold colourIndex; split_ifs <;> omega) (h.second.left.apply_intProj hA _ z)
      (by rw [Ne, colourIndex_eq_iff]; omega) (by rw [Ne, colourIndex_eq_iff]; omega)
  have hroute : ∀ i : ℤ,
      intProj A m w (l + 1) (levelProj A m x ((j + 1 : ℕ) : ℤ) (y (levelProj A m x i (y v)))) =
      intProj A m w (l + 1)
          (levelProj A m x ((j + 1 : ℕ) : ℤ) (y (intProj A m w l (levelProj A m x i (y v))))) :=
              fun i => by
    have hy : levelProj A m x i (y v) = intProj A m w l (levelProj A m x i (y v)) +
        intProj A m w (l - 2) (levelProj A m x i (y v)) := by
      conv_lhs => rw [h.second.left.apply_eq_add_int hA h.second.serre_left hlm hw']
      rw [map_add, h.level_colour_comm, h.level_colour_comm, show l - 1 + 1 = l by ring,
        show l - 1 - 1 = l - 2 by ring]
    conv_lhs => rw [hy]
    simp only [map_add]
    rw [← h.level_colour_comm ((j + 1 : ℕ) : ℤ) (l + 1) (y (intProj A m w (l - 2) _)), hfar,
        map_zero,
      add_zero]
  have hdown : intProj A m w l (levelProj A m x ((j : ℤ) + 2) (y v)) =
      chainVector A m x y w u (j + 1 + 1) (k + 1) := by
    rw [← h.level_colour_comm]
    simp only [chainVector, min_eq_left (show k + 1 ≤ j + 1 by omega), v]
    rw [show ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 by push_cast; ring,
      show 1 + ((j : ℤ) + 2) - 2 * ((k + 1 : ℕ) : ℤ) = l by rw [hl]; push_cast; ring]
  have hupper :
      intProj A m w (l + 1) (levelProj A m x ((j + 1 : ℕ) : ℤ) (y (chainVector A m x y w u j k))) =
          chainVector A m x y w u (j + 1) k := by
    rw [← h.level_colour_comm]
    simp only [chainVector, min_eq_left hk', Nat.cast_succ]
    rw [show 1 + ((j : ℤ) + 1) - 2 * (k : ℤ) = l + 1 by rw [hl]; ring]
  rw [hroute, hroute, hdown, hzero, hβ, hQv] at hX
  simp only [map_zero, smul_zero, add_zero, map_smul, hupper, smul_smul, smul_eq_zero] at hX
  exact hX.elim (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero
    (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega))
    (powerDiff_ne_zero_of_bound hA (by omega) (by omega) (by omega)))) hβ0)
    (hne k (by omega))

variable [FiniteDimensional ℂ V]

/-- **A vector of the colour one which the step upwards kills.** -/
theorem exists_killed (hm : 3 ≤ m) :
    ∃ v : V, v ≠ 0 ∧ x v = colourValue A (1 : ℕ) • v ∧ colourProj A m x 2 (y v) = 0 := by
  obtain ⟨j, hjm⟩ : ∃ i, m = i + 3 := ⟨m - 3, by omega⟩
  have hli : LinearIndependent ℂ fun k : Fin (j + 2) => chainVector A m x y w u (j + 1) k :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun k => chainVector_ne_zero hA h hux huw hu0 (j + 1) (by omega) k (Nat.le_of_lt_succ k.2))
      fun k i hki => by
        refine h.second.left.inner_eq_zero hA
          (colourIndex_lt (j := j + 1) (by omega) (Nat.le_of_lt_succ k.2))
          (colourIndex_lt (j := j + 1) (by omega) (Nat.le_of_lt_succ i.2))
          (fun he => hki (Fin.ext ?_))
          (by rw [colourValue_colourIndex]; exact apply_second hA h huw _ _)
          (by rw [colourValue_colourIndex]; exact apply_second hA h huw _ _)
        rw [colourIndex_eq_iff] at he
        omega
  set f : (Fin (j + 2) → ℂ) →ₗ[ℂ] (levelSpan A m x y w u) j :=
    Fintype.linearCombination ℂ fun k : Fin (j + 2) =>
      (⟨levelProj A m x j (y (chainVector A m x y w u (j + 1) k)),
          step_back_mem hA h hux huw j (by omega) _
        (chainVector_mem _ (Nat.le_of_lt_succ k.2))⟩ : levelSpan A m x y w u j)
  have hker : LinearMap.ker f ≠ ⊥ := fun hb => by
    have h1 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hb)
    have h2 := finrank_range_le_card (R := ℂ) fun k : Fin (j + 1) => chainVector A m x y w u j k
    rw [Module.finrank_fin_fun] at h1
    rw [Set.finrank, Fintype.card_fin] at h2
    exact absurd (h1.trans h2) (by omega)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨∑ k, c k • chainVector A m x y w u (j + 1) k, fun h0 =>
      hc0 (funext ((Fintype.linearIndependent_iff.1 hli) c
    h0)), ?_, ?_⟩
  · rw [map_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, apply_first hA h hux, smul_comm,
      show (m : ℤ) - 1 - ((j + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by omega]
  · have h1 := congrArg Subtype.val (LinearMap.mem_ker.1 hc)
    simp only [f, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_zero, levelProj, intProj] at h1
    rw [show colourIndex ((m : ℤ) - 1 - (j : ℤ)) = 2 by
      unfold colourIndex; split_ifs <;> omega] at h1
    simpa only [map_sum, map_smul] using h1

end WRT.LarsenWang.IsCommutingPair

end
