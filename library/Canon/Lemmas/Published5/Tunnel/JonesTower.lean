import Canon.Lemmas.Published5.Tunnel.Basic

/-!
# A tunnel continues the Jones tower downwards

Let `P`, `p` be a tunnel of `N ⊆ M` and `L`, `f`, `tr` a Jones tower of `N ⊆ M` of von Neumann
algebras on one Hilbert space.

* `Published5.IsTunnel.isJonesTower`: for every `n`, the algebras
  `P (n + 1) ⊆ P n ⊆ ⋯ ⊆ P 1 = N ⊆ M = L 1 ⊆ L 2 ⊆ ⋯` form a Jones tower of `P (n + 1) ⊆ P n`.
* `Published5.IsTunnel.mul_mul_eq_smul`, `Published5.IsTunnel.mul_comm_of_le`: the projections of a
  tunnel satisfy the Temperley–Lieb relations.
-/

namespace Published5

open VonNeumannAlgebra Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {P : ℕ → VonNeumannAlgebra H} {p : ℕ → H →L[ℂ] H}
  {L : ℕ → VonNeumannAlgebra H} {f : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

namespace IsTunnel

/-- **A tunnel continues the Jones tower downwards.** -/
theorem isJonesTower (h : IsTunnel N M P p)
    (hT : IsJonesTower N M (fun k => (L k).toStarSubalgebra) f tr) (h0 : L 0 = N) (h1 : L 1 = M)
    (htr : M.IsTrace (fun x => tr x)) (n : ℕ) :
    IsJonesTower (P (n + 1)) (P n)
      (fun k => (if k ≤ n then P (n + 1 - k) else L (k - n)).toStarSubalgebra)
      (fun k => if k = 0 then 0 else if k ≤ n then p (n - k) else f (k - n)) tr := by
  have hP0 : P 0 = M := h.2.2.2.1
  have hP1 : P 1 = N := h.2.2.2.2.1
  have hle : ∀ k, P k ≤ M := fun k => by
    induction k with
    | zero => rw [hP0]
    | succ k ih => exact (h.2.2.2.2.2.1 k).trans ih
  induction n with
  | zero =>
    convert hT using 1
    · funext k
      rcases k with _ | k
      · rw [if_pos le_rfl, h0, hP1]
      · rw [if_neg (by omega), Nat.sub_zero]
    · funext k
      rcases k with _ | k
      · rw [if_pos rfl, hT.e_zero_eq]
      · rw [if_neg (by omega), if_neg (by omega), Nat.sub_zero]
  | succ n ih =>
    have h2 := isJonesTower_cons ih (by rw [if_pos (Nat.zero_le n), Nat.sub_zero])
      (by
        rcases n with _ | n
        · rw [if_neg (by omega), Nat.sub_zero, h1, hP0]
        · rw [if_pos (by omega), Nat.add_sub_cancel])
      (htr.of_le (hle n)) (h.isIIOneFactor (n + 2)) (h.2.2.2.2.2.1 (n + 1))
      (by rw [h.jonesIndex_eq]; exact h.2.2.1) (h.isBasicConstruction n)
    convert h2 using 1
    · funext k
      rcases k with _ | k
      · rfl
      · show _ = (if k ≤ n then P (n + 1 - k) else L (k - n)).toStarSubalgebra
        by_cases hk : k ≤ n
        · rw [if_pos hk, if_pos (by omega), Nat.add_sub_add_right]
        · rw [if_neg hk, if_neg (by omega), Nat.add_sub_add_right]
    · funext k
      rcases k with _ | _ | k
      · rfl
      · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_add_right]
        rfl
      · show _ = if k + 1 = 0 then 0 else if k + 1 ≤ n then p (n - (k + 1)) else f (k + 1 - n)
        rw [if_neg (k + 1).succ_ne_zero, if_neg k.succ_ne_zero]
        by_cases hk : k + 1 ≤ n
        · rw [if_pos hk, if_pos (by omega), Nat.add_sub_add_right]
        · rw [if_neg hk, if_neg (by omega), Nat.add_sub_add_right]

/-- For every `n`, the first terms of a tunnel, read backwards, are the first levels of a Jones
tower: `T k` is `P (n + 1 - k)` for `k ≤ n + 1`, and the Jones projections are
`p (n - 1), …, p 0`. -/
theorem exists_isJonesTower (h : IsTunnel N M P p) (n : ℕ) :
    ∃ (T : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (f : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTower (P (n + 1)) (P n) T f tr ∧ M.IsTrace (fun x => tr x) ∧
        (∀ k ≤ n + 1, T k = (P (n + 1 - k)).toStarSubalgebra) ∧
          ∀ k < n, f (k + 1) = p (n - 1 - k) := by
  obtain ⟨L, f, tr, hT, h0, h1, -, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top h.1 h.2.1
      (h.2.2.2.1 ▸ h.2.2.2.2.1 ▸ h.2.2.2.2.2.1 0) h.2.2.1
  have htr' : M.IsTrace (fun x => tr x) := h1 ▸ htr 1
  refine ⟨_, _, tr, h.isJonesTower hT h0 h1 htr' n, htr', fun k hk => ?_, fun k hk => ?_⟩
  · rcases hk.lt_or_eq with hk | rfl
    · rw [if_pos (Nat.lt_succ_iff.1 hk)]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, h1, Nat.sub_self, h.2.2.2.1]
  · rw [if_neg k.succ_ne_zero, if_pos (Nat.succ_le_of_lt hk), Nat.sub_sub, Nat.add_comm 1 k]

/-- **The Temperley–Lieb relations in a tunnel**, with the inverse of the index. -/
theorem mul_mul_eq_smul (h : IsTunnel N M P p) (k : ℕ) :
    p k * p (k + 1) * p k = (((jonesIndex N M).toReal⁻¹ : ℝ) : ℂ) • p k ∧
      p (k + 1) * p k * p (k + 1) = (((jonesIndex N M).toReal⁻¹ : ℝ) : ℂ) • p (k + 1) := by
  obtain ⟨T, f, tr, hT, -, -, hf⟩ := h.exists_isJonesTower (k + 2)
  have h1 : f 1 = p (k + 1) := hf 0 (by omega)
  have h2 : f 2 = p k := hf 1 (by omega)
  have hidx := hT.jonesIndex_eq
  obtain ⟨r, hr, hr'⟩ := hT.isAlgebraic.exists_tau_pos
  rw [h.jonesIndex_eq, hr', Complex.ofReal_re] at hidx
  rw [← h1, ← h2, hidx, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le), inv_inv, ← hr']
  exact ⟨hT.isAlgebraic.e_succ_mul_e_mul_e_succ 0, hT.isAlgebraic.e_mul_e_succ_mul_e 0⟩

/-- Projections of a tunnel that are at least two steps apart commute. -/
theorem mul_comm_of_le (h : IsTunnel N M P p) {j k : ℕ} (hjk : j + 2 ≤ k) :
    p j * p k = p k * p j :=
  ((h.mem_iff j (p k)).1 (antitone_nat_of_succ_le h.2.2.2.2.2.1 hjk
    (h.isDownwardJonesProjection k).2.2.2.2.1)).2

end IsTunnel

end Published5
