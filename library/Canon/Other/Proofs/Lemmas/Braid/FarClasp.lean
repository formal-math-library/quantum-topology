import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing

/-!
# The clasp of the first strand with a later one

The product `σ 0⁻¹ ⋯ σ (k - 1)⁻¹` turns the first `k + 1` positions, so conjugation by it moves a
braid on the first `k` of them one place to the right. It carries the clasp of the positions
`k - 1` and `k` to a clasp of the positions `0` and `k`.
-/

namespace Canon.BraidGroup

variable {N M k : ℕ}

/-- The product `σ 0⁻¹ ⋯ σ (k - 1)⁻¹`. -/
def turn (N : ℕ) : ℕ → BraidGroup N
  | 0 => 1
  | k + 1 => turn N k * (natGen N k)⁻¹

/-- The clasp of the strands in the positions `0` and `k`. -/
def farClasp (N k : ℕ) : BraidGroup N :=
  turn N k * natGen N (k - 1) ^ 2 * (turn N k)⁻¹

theorem commute_turn {j : ℕ} : ∀ {k : ℕ}, k + 1 ≤ j → Commute (turn N k) (natGen N j)
  | 0, _ => Commute.one_left _
  | k + 1, h => (commute_turn (k := k) (by omega)).mul_left
      (commute_natGen (Or.inl (by omega))).inv_left

/-- Conjugating by the turn moves a generator one place to the right. -/
theorem turn_mul_natGen {i : ℕ} : ∀ {k : ℕ}, i + 1 < k → k < N →
    turn N k * natGen N i = natGen N (i + 1) * turn N k
  | 0, h, _ => by omega
  | k + 1, h, hk => by
    rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt
    · set a := natGen N i
      set b := natGen N (i + 1)
      have hb : a * b * a = b * a * b := natGen_braid (by omega)
      have e : a⁻¹ * b⁻¹ * a = b * a⁻¹ * b⁻¹ := by
        rw [show a⁻¹ * b⁻¹ * a = b * a⁻¹ * b⁻¹ ↔ a = b * a * b * a⁻¹ * b⁻¹ from ?_]
        · rw [← hb]; group
        constructor
        · intro e
          calc a = (b * a) * (a⁻¹ * b⁻¹ * a) := by group
            _ = (b * a) * (b * a⁻¹ * b⁻¹) := by rw [e]
            _ = _ := by group
        · intro e
          calc a⁻¹ * b⁻¹ * a = a⁻¹ * b⁻¹ * (b * a * b * a⁻¹ * b⁻¹) := by rw [← e]
            _ = _ := by group
      have hc : turn N i * b = b * turn N i := commute_turn le_rfl
      show turn N i * a⁻¹ * b⁻¹ * a = b * (turn N i * a⁻¹ * b⁻¹)
      calc turn N i * a⁻¹ * b⁻¹ * a = turn N i * (a⁻¹ * b⁻¹ * a) := by group
        _ = turn N i * b * a⁻¹ * b⁻¹ := by rw [e]; group
        _ = _ := by rw [hc]; group
    · show turn N k * (natGen N k)⁻¹ * natGen N i = natGen N (i + 1) * (turn N k * (natGen N k)⁻¹)
      rw [mul_assoc, ← (commute_natGen (n := N) (i := i) (j := k) (Or.inl (by omega))).inv_right.eq,
        ← mul_assoc, turn_mul_natGen hlt (by omega), mul_assoc]

theorem shift_natGen {d : ℕ} (h : d + M ≤ N) {i : ℕ} (hi : i < M - 1) :
    shift d h (natGen M i) = natGen N (d + i) := by
  rw [natGen_of_lt hi, shift_σ, natGen_of_lt (by omega)]

theorem inclusion_turn (h : M ≤ N) : ∀ {k : ℕ}, k < M → inclusion h (turn M k) = turn N k
  | 0, _ => map_one _
  | k + 1, hk => by
    simp only [turn, map_mul, map_inv, inclusion_turn h (show k < M by omega),
      inclusion_natGen h (show k < M - 1 by omega)]

theorem inclusion_farClasp (h : M ≤ N) (hk : 1 ≤ k) (hk' : k < M) :
    inclusion h (farClasp M k) = farClasp N k := by
  simp only [farClasp, map_mul, map_pow, map_inv, inclusion_turn h hk',
    inclusion_natGen h (show k - 1 < M - 1 by omega)]

/-- A shift by one is a conjugate of the inclusion. -/
theorem shift_one_eq (h : 1 + M ≤ N) (g : BraidGroup M) :
    shift 1 h g = turn N M * inclusion (show M ≤ N by omega) g * (turn N M)⁻¹ := by
  suffices e : shift 1 h =
      (MulAut.conj (turn N M)).toMonoidHom.comp (inclusion (show M ≤ N by omega)) from
    DFunLike.congr_fun e g
  refine hom_ext fun i => ?_
  have hi := i.isLt
  simp only [shift_σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inclusion_σ]
  rw [← natGen_of_lt, ← natGen_of_lt, turn_mul_natGen (show (i : ℕ) + 1 < M by omega) (by omega),
    mul_inv_cancel_right, add_comm]

/-- A shift by two is a conjugate of the shift by one. -/
theorem shift_two_eq (h : 2 + M ≤ N) (g : BraidGroup M) :
    shift 2 h g =
      turn N (M + 1) * shift 1 (show 1 + M ≤ N by omega) g * (turn N (M + 1))⁻¹ := by
  suffices e : shift 2 h =
      (MulAut.conj (turn N (M + 1))).toMonoidHom.comp (shift 1 (show 1 + M ≤ N by omega)) from
    DFunLike.congr_fun e g
  refine hom_ext fun i => ?_
  have hi := i.isLt
  simp only [shift_σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [← natGen_of_lt, ← natGen_of_lt,
    turn_mul_natGen (show 1 + (i : ℕ) + 1 < M + 1 by omega) (by omega), mul_inv_cancel_right,
    show 2 + (i : ℕ) = 1 + (i : ℕ) + 1 by omega]

theorem shift_turn (h : 1 + M ≤ N) : ∀ {k : ℕ}, k < M →
    turn N (k + 1) = (natGen N 0)⁻¹ * shift 1 h (turn M k)
  | 0, _ => by simp [turn]
  | k + 1, hk => by
    rw [turn, shift_turn h (show k < M by omega), turn, map_mul, map_inv,
      shift_natGen h (show k < M - 1 by omega), add_comm k 1, mul_assoc]

/-- A shifted far clasp conjugated by the first generator is the next one. -/
theorem inv_mul_shift_farClasp (h : 1 + M ≤ N) (hk : 1 ≤ k) (hk' : k < M) :
    (natGen N 0)⁻¹ * shift 1 h (farClasp M k) * natGen N 0 = farClasp N (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [farClasp, add_tsub_cancel_right, map_mul, map_pow, map_inv,
    shift_turn h hk', shift_natGen h (show k < M - 1 by omega)]
  rw [add_comm 1 k]
  group

/-- One more generator carries the far clasp one place further. -/
theorem conj_farClasp (hk : 1 ≤ k) (hk' : k + 1 < N) :
    natGen N k * farClasp N k * (natGen N k)⁻¹ = farClasp N (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [farClasp, add_tsub_cancel_right, turn]
  set a := natGen N k
  set b := natGen N (k + 1)
  set r := turn N k
  have hc : b * r = r * b := (commute_turn (j := k + 1) (k := k) le_rfl).eq.symm
  have hb : a * b * a = b * a * b := natGen_braid (by omega)
  have e : b * a * b⁻¹ = a⁻¹ * b * a := by
    calc b * a * b⁻¹ = a⁻¹ * (a * b * a) * b⁻¹ := by group
      _ = a⁻¹ * (b * a * b) * b⁻¹ := by rw [hb]
      _ = _ := by group
  calc b * (r * a⁻¹ * a ^ 2 * (r * a⁻¹)⁻¹) * b⁻¹
      = (b * r) * a ^ 2 * (b * r)⁻¹ := by group
    _ = (r * b) * a ^ 2 * (r * b)⁻¹ := by rw [hc]
    _ = r * (b * a * b⁻¹) * (b * a * b⁻¹) * r⁻¹ := by simp [pow_two, mul_assoc]
    _ = r * (a⁻¹ * b * a) * (a⁻¹ * b * a) * r⁻¹ := by rw [e]
    _ = _ := by simp [pow_two, mul_assoc]

/-- The far clasp commutes with the braids strictly between its strands. -/
theorem commute_shift_farClasp {m : ℕ} (h : 1 + m ≤ m + 2) (g : BraidGroup m) :
    Commute (shift 1 h g) (farClasp (m + 2) (m + 1)) := by
  have hcc : ∀ j : ℕ, (natGen (m + 2) m) * inclusion (show m ≤ m + 2 by omega) (natGen m j) =
      inclusion (show m ≤ m + 2 by omega) (natGen m j) * natGen (m + 2) m := fun j => by
    by_cases hj : j < m - 1
    · rw [inclusion_natGen _ hj]
      exact commute_natGen (Or.inr (by omega))
    · simp [natGen, hj]
  have hc : Commute (natGen (m + 2) m) (inclusion (show m ≤ m + 2 by omega) g) := by
    induction g using induction_on with
    | one => simp
    | σ_mul i g ih =>
      rw [map_mul, ← natGen_val i]
      exact Commute.mul_right (hcc i) ih
    | inv_σ_mul i g ih =>
      rw [map_mul, map_inv, ← natGen_val i]
      exact (show Commute _ _ from hcc i).inv_right.mul_right ih
  have e : turn (m + 2) (m + 1) = turn (m + 2) m * (natGen (m + 2) m)⁻¹ := rfl
  rw [shift_one_eq, farClasp, add_tsub_cancel_right, e]
  have h₂ : Commute (natGen (m + 2) m ^ 2) (inclusion (show m ≤ m + 2 by omega) g) := hc.pow_left 2
  rw [show turn (m + 2) m * (natGen (m + 2) m)⁻¹ * natGen (m + 2) m ^ 2 *
    (turn (m + 2) m * (natGen (m + 2) m)⁻¹)⁻¹ =
      turn (m + 2) m * natGen (m + 2) m ^ 2 * (turn (m + 2) m)⁻¹ by group]
  show _ = _
  calc turn (m + 2) m * inclusion _ g * (turn (m + 2) m)⁻¹ *
        (turn (m + 2) m * natGen (m + 2) m ^ 2 * (turn (m + 2) m)⁻¹)
      = turn (m + 2) m * (inclusion (show m ≤ m + 2 by omega) g * natGen (m + 2) m ^ 2) *
          (turn (m + 2) m)⁻¹ := by group
    _ = _ := by rw [← h₂.eq]; group

/-- The far clasp of the last two positions of `B (m + 1)` is a loop of the last strand. -/
theorem farClasp_eq_lastLoop {m : ℕ} (hm : 1 ≤ m) :
    farClasp (m + 1) m =
      inclusion m.le_succ (turn m (m - 1)) * lastLoop m ⟨m - 1, by omega⟩ *
        (inclusion m.le_succ (turn m (m - 1)))⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [farClasp, lastLoop, add_tsub_cancel_right, toLast_of_le (k + 1) le_rfl, one_mul,
    inv_one, mul_one, inclusion_turn _ (Nat.lt_succ_self k), turn]
  group

/-- Every squared generator is a conjugate of the clasp of the first and the last strand. -/
theorem exists_conj_eq_farClasp {m : ℕ} (i : Fin (m - 1)) :
    ∃ u : BraidGroup m, u * σ i ^ 2 * u⁻¹ = farClasp m (m - 1) := by
  have key : ∀ d j : ℕ, j + d + 2 = m →
      ∃ u : BraidGroup m, u * natGen m j * u⁻¹ = natGen m (j + d) := by
    intro d
    induction d with
    | zero => exact fun j _ => ⟨1, by simp⟩
    | succ d ih =>
      intro j hj
      obtain ⟨u, hu⟩ := ih (j + 1) (by omega)
      refine ⟨u * turn m (j + 2), ?_⟩
      rw [show j + (d + 1) = j + 1 + d by omega, ← hu]
      have := turn_mul_natGen (N := m) (i := j) (k := j + 2) (by omega) (by omega)
      calc u * turn m (j + 2) * natGen m j * (u * turn m (j + 2))⁻¹
          = u * (turn m (j + 2) * natGen m j) * (turn m (j + 2))⁻¹ * u⁻¹ := by group
        _ = _ := by rw [this]; group
  have hi := i.isLt
  obtain ⟨u, hu⟩ := key (m - 2 - i) i (by omega)
  rw [show (i : ℕ) + (m - 2 - i) = m - 2 by omega, natGen_val] at hu
  refine ⟨turn m (m - 1) * u, ?_⟩
  rw [farClasp, show m - 1 - 1 = m - 2 by omega, ← hu, conj_pow]
  group

end Canon.BraidGroup
