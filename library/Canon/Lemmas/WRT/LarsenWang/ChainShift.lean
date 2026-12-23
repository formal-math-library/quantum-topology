/-
A chain of four curves has a block of length two.
-/
import Canon.Lemmas.WRT.LarsenWang.ChainLevels
import Canon.Lemmas.WRT.LarsenWang.TorusBlocks

/-!
# A block of length two in a chain of four curves

For four curves `x`, `y`, `w`, `z` in a chain, if `x` takes the top colour, then one of the pairs
`x, y` and `w, z` has a vector of the colour `1` which the step upwards kills, so a block of
length two.

## Main results

* `WRT.LarsenWang.IsTorusPair.eq_zero_of_step_down`: no step downwards kills a vector;
* `WRT.LarsenWang.IsCurveChain.exists_middle_block`: the block of length two.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {x y w z : Module.End ℂ V}

/-- No step downwards kills a vector. -/
theorem IsTorusPair.eq_zero_of_step_down (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (h : IsTorusPair A m x y) {k : ℕ} (hk : k + 1 < m) {v : V}
    (hv : x v = colourValue A (k + 1 : ℕ) • v) (hd : colourProj A m x k (y v) = 0) : v = 0 := by
  obtain ⟨mult, ν, c, b, hb, hby, hc⟩ := h.exists_blockBasis hA (by omega)
  refine b.repr.injective ?_
  ext ⟨L, l, a⟩
  rw [b.repr_apply_apply, map_zero]
  rcases ne_or_eq (l : ℕ) (k + 1) with hl | hl
  · exact repr_eq_zero hA h.left hb hk hv hl a
  have hkL : k < (L : ℕ) := by have := l.2; omega
  have h3 : ⟪b ⟨L, ⟨k, hkL⟩, a⟩, colourProj A m x k (y v)⟫_ℂ = 0 := by rw [hd, inner_zero_right]
  rw [← h.left.isSymmetric_colourProj hA, h.left.colourProj_of_eigen hA (by omega)
    (hb L ⟨k, hkL⟩ a), if_pos rfl, ← h.right.isSymmetric, hby, sum_inner,
    sum_eq_single l (fun i _ hi => by
      rw [inner_smul_left, repr_eq_zero hA h.left hb hk hv
        (fun he => hi (Fin.ext (he.trans hl.symm))) a, mul_zero]) (by simp),
    inner_smul_left, conj_blockMatrix] at h3
  exact (mul_eq_zero.1 h3).resolve_left (blockMatrix_ne_zero _ _
    (hc L fun h0 => Fin.elim0 (h0 ▸ a)) (Or.inl (by simp [hl])))

/-- The operators of four curves in a chain. -/
structure IsCurveChain (A : ℂˣ) (m : ℕ) (x y w z : Module.End ℂ V) : Prop where
  /-- The first three curves. -/
  start : IsCommutingPair A m x y w
  /-- The last two curves cross once. -/
  last : IsTorusPair A m w z
  /-- The first and the fourth are disjoint. -/
  commute_first : Commute x z
  /-- The second and the fourth are disjoint. -/
  commute_second : Commute y z

namespace IsCurveChain

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (h : IsCurveChain A m x y w z)
include hA h

/-- If the top colour of the first curve excludes the colour `1` of the third, it allows the
middle colour only. -/
theorem middle_of_top {i : ℕ} (hno : ∀ v, x v = colourValue A i • v →
    w v = colourValue A (1 : ℕ) • v → v = 0) {v : V}
    (hv : x v = colourValue A i • v) (hm : 1 < m) : w v = colourValue A (0 : ℕ) • v := by
  have key : ∀ k, k + 1 < m → ∀ v, x v = colourValue A i • v →
      w v = colourValue A (k + 1 : ℕ) • v → v = 0 := by
    intro k
    induction k with
    | zero => exact fun _ v hx hw => hno v hx hw
    | succ k ih =>
      intro hk v hx hw
      refine h.last.eq_zero_of_step_down hA hk hw (ih (by omega) _ ?_
        (h.last.left.apply_colourProj hA (k + 1) _))
      rw [← colourProj_apply_comm h.start.commute.symm]
      show colourProj A m w (k + 1) (x (z v)) = _
      rw [show x (z v) = z (x v) from LinearMap.congr_fun h.commute_first.eq v, hx, map_smul,
        map_smul]
  conv_lhs => rw [← sum_colourProj hA w (by omega) v]
  conv_rhs => rw [← sum_colourProj hA w (by omega) v]
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact h.last.left.apply_colourProj hA 0 v
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0 := key k (mem_range.1 hk) (colourProj A m w (k + 1) v)
    (by rw [← colourProj_apply_comm h.start.commute.symm, hv, map_smul])
    (h.last.left.apply_colourProj hA (k + 1) v)
  rw [h0, map_zero, smul_zero]

/-- The case without a vector of the top colour of the first and the colour `1` of the third. -/
theorem exists_killed_last {m' : ℕ} (hm : m = m' + 3)
    (hno : ∀ v, x v = colourValue A (m' + 2 : ℕ) • v → w v = colourValue A (1 : ℕ) • v → v = 0)
    {u : V} (hu : x u = colourValue A (m' + 2 : ℕ) • u) (hu0 : u ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ w v = colourValue A (1 : ℕ) • v ∧ colourProj A m w 2 (z v) = 0 := by
  set T := Module.End.eigenspace x (colourValue A (m' + 2 : ℕ))
  have hzT : ∀ v ∈ T, z v ∈ T := fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [show x (z v) = z (x v) from LinearMap.congr_fun h.commute_first.eq v, hv, map_smul]
  have : Nontrivial T := ⟨⟨⟨u, Module.End.mem_eigenspace_iff.2 hu⟩, 0, fun h0 =>
    hu0 (congrArg Subtype.val h0)⟩⟩
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (LinearMap.restrict z hzT)
  obtain ⟨⟨v, hvT⟩, hv⟩ := hν.exists_hasEigenvector
  have hzv : z v = ν • v := congrArg Subtype.val hv.apply_eq_smul
  have hv0 : v ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
  have hx := Module.End.mem_eigenspace_iff.1 hvT
  have hw := h.middle_of_top hA hno hx (by omega)
  set P := colourProj A m x
  set Q := colourProj A m w
  have hzy : z (y v) = ν • y v := by
    rw [show z (y v) = y (z v) from (LinearMap.congr_fun h.commute_second.eq v).symm, hzv,
      map_smul]
  have hsplit : y v = Q 0 (y v) + Q 1 (y v) := by
    simpa using h.start.second.left.apply_eq_add hA h.start.second.serre_left (by omega) hw
  refine ⟨Q 1 (y v), fun h1 => ?_, h.last.left.apply_colourProj hA 1 _, ?_⟩
  · have ey : Q 0 (y v) = y v := by
      rw [hsplit, h1, add_zero]
      exact (h.last.left.colourProj_colourProj hA 0 _).trans (if_pos rfl)
    have eP : P (m' + 1) (y v) = y v := by
      conv_rhs => rw [h.start.first.left.apply_eq_add hA h.start.first.serre_left
        (show m' + 2 < m by omega) hx]
      rw [show colourProj A m x (m' + 2 + 1) (y v) = 0 by
        rw [colourProj, if_neg (by omega), LinearMap.zero_apply], add_zero]
      rfl
    have e1 := congrArg (P (m' + 2)) (h.start.second.left.path_zero hA h.start.second.serre_left
      (by omega) h.start.second.serre_right hw)
    rw [show colourProj A m w 0 (y v) = y v from ey, show colourProj A m w 1 (y v) = 0 from h1,
      map_zero, map_zero, smul_zero, add_zero, map_smul, map_smul] at e1
    have e2 := congrArg (Q 0) (h.start.first.left.path_succ hA h.start.first.serre_left
      h.start.first.serre_right (show m' + 1 + 1 < m by omega) hx)
    rw [show colourProj A m x (m' + 1) (y v) = y v from eP,
      show colourProj A m x (m' + 1 + 2) (y v) = 0 by
        rw [colourProj, if_neg (by omega), LinearMap.zero_apply],
      map_zero, map_zero, smul_zero, add_zero, map_smul, map_smul] at e2
    rw [h.start.first.left.colourProj_of_eigen hA (by omega) hx, if_pos rfl] at e1
    rw [h.last.left.colourProj_of_eigen hA (Nat.zero_le _) hw, if_pos rfl,
      ← colourProj_comm h.start.commute] at e2
    set R := P (m' + 2) (Q 0 (y (y v)))
    have e3 : ((2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ)) *
          -(powerDiff A 2 ^ 2 * colourValue A (m' + 1 + 1 : ℕ)) -
        (2 * colourValue A (m' + 1 + 1 : ℕ) - powerValue A 2 * colourValue A (m' + 1 : ℕ)) *
          -(powerDiff A 2 ^ 2 * colourValue A (0 : ℕ))) • v = 0 := by
      rw [sub_smul, mul_smul, mul_smul, ← e1, ← e2, smul_comm, sub_self]
    have hsub := (smul_eq_zero.1 e3).resolve_right hv0
    have h4 : powerDiff A (2 * ((m' + 1 + 1 : ℕ) : ℤ) - 1) = powerDiff A 2 * powerValue A 2 := by
      rw [show 2 * ((m' + 1 + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) - 4 by omega,
        powerDiff_half_sub hA]
      simp only [powerDiff, powerValue, show (4 : ℤ) = 2 + 2 from rfl, zpow_add₀ A.ne_zero]
      ring
    have htop : colourValue A (m' + 1 + 1 : ℕ) = -powerValue A 2 := by
      rw [colourValue, show 2 * ((m' + 1 + 1 : ℕ) : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) - 2 by omega,
        powerValue_half_sub hA]
    have hd := weight_down A ((m' + 1 + 1 : ℕ) : ℤ)
    have h0 := weight_down A 0
    rw [show ((m' + 1 + 1 : ℕ) : ℤ) - 1 = ((m' + 1 : ℕ) : ℤ) by omega, h4] at hd
    rw [show (0 : ℤ) - 1 = -1 - 0 by ring, colourValue_reflect, show 2 * (0 : ℤ) - 1 = -1 by ring,
      powerDiff_neg] at h0
    rw [hd, show (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ)) =
      powerDiff A 2 * -powerDiff A 1 by rw [Nat.cast_zero]; exact h0, htop] at hsub
    have h3 : powerDiff A 3 = powerDiff A 2 * colourValue A (0 : ℕ) - powerDiff A 1 := by
      simp only [colourValue, powerDiff, powerValue, Nat.cast_zero, mul_zero, zero_add,
        show (3 : ℤ) = 2 + 1 from rfl, zpow_add₀ A.ne_zero, zpow_one]
      field_simp
      ring
    have hne : powerDiff A 2 ^ 3 * powerValue A 2 * powerDiff A 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (powerDiff_ne_zero_of_bound hA (by norm_num)
        (by omega) (by omega))) (powerValue_two_ne_zero hA (by omega)))
        (powerDiff_ne_zero_of_bound hA (by norm_num) (by omega) (by omega))
    exact hne (by rw [h3]; linear_combination hsub)
  · have e := congrArg (Q 2) hzy
    rw [map_smul] at e
    nth_rw 2 [hsplit] at e
    rw [map_add] at e
    simp only [Q, h.last.left.colourProj_colourProj hA, show ¬ (2 = 0) by omega,
      show ¬ (2 = 1) by omega, if_false, add_zero, smul_zero] at e
    rw [hsplit, map_add, map_add,
      h.last.left.colourProj_apply_apply_eq_zero hA h.last.serre_left (j := 0) (i := 2) (by omega)
        (h.last.left.apply_colourProj hA 0 _) (by omega) (by omega) (by omega), zero_add] at e
    exact e

/-- **A block of length two.** -/
theorem exists_middle_block (hm : 1 < m) {u : V} (hu : x u = colourValue A (m - 1 : ℕ) • u)
    (hu0 : u ≠ 0) : ∃ v : V, v ≠ 0 ∧
      ((x v = colourValue A (1 : ℕ) • v ∧ colourProj A m x 2 (y v) = 0) ∨
        (w v = colourValue A (1 : ℕ) • v ∧ colourProj A m w 2 (z v) = 0)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h2 | h2
  · refine ⟨u, hu0, Or.inl ⟨by rwa [show m - 1 = 1 by omega] at hu, ?_⟩⟩
    rw [colourProj, if_neg (by omega), LinearMap.zero_apply]
  obtain ⟨m', hm'⟩ : ∃ i, m = i + 3 := ⟨m - 3, by omega⟩
  rw [show m - 1 = m' + 2 by omega] at hu
  by_cases hno : ∀ v, x v = colourValue A (m' + 2 : ℕ) • v →
      w v = colourValue A (1 : ℕ) • v → v = 0
  · obtain ⟨v, hv0, hv, hk⟩ := h.exists_killed_last hA hm' hno hu hu0
    exact ⟨v, hv0, Or.inr ⟨hv, hk⟩⟩
  push Not at hno
  obtain ⟨v, hx, hw, hv0⟩ := hno
  rw [show ((m' + 2 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] at hx
  obtain ⟨v', hv0', hv', hk⟩ := h.start.exists_killed hA hx (by simpa using hw) hv0 (by omega)
  exact ⟨v', hv0', Or.inl ⟨hv', hk⟩⟩

end IsCurveChain

end WRT.LarsenWang

end
