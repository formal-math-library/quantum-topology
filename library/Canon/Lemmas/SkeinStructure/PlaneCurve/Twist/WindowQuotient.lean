/-
Ideals in the window modulo their multiples of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Window
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ideals in the window modulo their multiples of `x`

On the window `mulX` and `mulY` commute, and the multiples of `x` in a stable subspace are killed
by the top coefficient, so `I / x I` carries both.  An ideal of colength `l` contains the kernel
of `mulX` on the window of length `l + 1`, and `I / x I` has dimension `n`.

## Main results

* `SkeinStructure.PlaneCurve.shifted_le_comap_mulY`,
  `SkeinStructure.PlaneCurve.shifted_le_ker_topCoeff`: the two conditions in `idealValue`.
* `SkeinStructure.PlaneCurve.ker_mulX_le`, `SkeinStructure.PlaneCurve.finrank_quotient_shifted`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {L n l : ℕ}

/-- Multiplication by `x` and by `y` commute. -/
theorem mulY_mulX (hf : f.Monic) (v : Fin L × Fin f.natDegree → ℂ) :
    mulY f L f.natDegree (mulX L f.natDegree v) = mulX L f.natDegree (mulY f L f.natDegree v) := by
  obtain ⟨u, rfl⟩ := toCoord_surjective hf v
  rw [← toCoord_C_X_mul, ← toCoord_X_mul hf, ← toCoord_X_mul hf, ← toCoord_C_X_mul,
    mul_left_comm]

/-- The powers of `mulX`. -/
theorem mulX_pow_apply (k : ℕ) (v : Fin L × Fin n → ℂ) (p : Fin L × Fin n) :
    (mulX L n ^ k) v p =
      if k ≤ (p.1 : ℕ) then v (⟨p.1 - k, by have := p.1.isLt; omega⟩, p.2) else 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, mulX, LinearMap.pi_apply]
    rcases Nat.eq_zero_or_pos (p.1 : ℕ) with h0 | h0
    · rw [dif_neg (by omega), LinearMap.zero_apply, if_neg (by omega)]
    · rw [dif_pos h0, LinearMap.proj_apply, ← mulX, ih]
      by_cases hk : k + 1 ≤ (p.1 : ℕ)
      · rw [if_pos (by simp only; omega), if_pos hk]
        exact congrArg (fun a => v (a, p.2)) (Fin.ext (by simp only; omega))
      · rw [if_neg (by simp only; omega), if_neg hk]

/-- The top coefficient vanishes on the multiples of `x`. -/
theorem topCoeff_mulX (v : Fin L × Fin n → ℂ) : topCoeff L n (mulX L n v) = 0 := by
  unfold topCoeff
  split
  · simp [mulX]
  · rfl

/-- The multiples of `x` in `W` are killed by the top coefficient. -/
theorem shifted_le_ker_topCoeff (W : Submodule ℂ (Fin L × Fin n → ℂ)) :
    shifted L n W ≤ LinearMap.ker ((topCoeff L n).comp W.subtype) := by
  rintro w ⟨u, -, hu⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hu, topCoeff_mulX]

/-- Multiplication by `y` keeps the multiples of `x`. -/
theorem shifted_le_comap_mulY (hf : f.Monic) {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hW : ∀ v ∈ W, mulY f L f.natDegree v ∈ W) :
    shifted L f.natDegree W ≤
      (shifted L f.natDegree W).comap ((mulY f L f.natDegree).restrict hW) := by
  rintro w ⟨u, hu, huw⟩
  exact ⟨mulY f L f.natDegree u, hW u hu, by
    change mulX L f.natDegree (mulY f L f.natDegree u) = mulY f L f.natDegree w
    rw [← mulY_mulX hf, huw]
    rfl⟩

/-- The power `x ^ L` is zero. -/
theorem mulX_pow_eq_zero {k : ℕ} (hk : L ≤ k) : mulX L n ^ k = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [mulX_pow_apply, if_neg (by have := i.1.isLt; omega)]
  rfl

/-- A subspace stable under `x` contains the image of the power of `x` of its codimension. -/
theorem range_mulX_pow_le_of_finrank {W : Submodule ℂ (Fin L × Fin n → ℂ)}
    (hW : W.map (mulX L n) ≤ W)
    {k : ℕ} (hk : L * n ≤ finrank ℂ W + k) : LinearMap.range (mulX L n ^ k) ≤ W := by
  have hW' : W ≤ W.comap (mulX L n) := Submodule.map_le_iff_le_comap.1 hW
  have hnil : IsNilpotent (W.mapQ W (mulX L n) hW') := by
    refine ⟨L, LinearMap.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W v
    rw [← Submodule.mapQ_pow]
    simp [mulX_pow_eq_zero le_rfl]
  rintro _ ⟨v, rfl⟩
  have hq : finrank ℂ ((Fin L × Fin n → ℂ) ⧸ W) ≤ k := by
    have := W.finrank_quotient_add_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at this
    omega
  obtain ⟨m, hm⟩ := hnil
  have h0 := (Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := W.mapQ W (mulX L n) hW') hq).trans
    (Module.End.ker_pow_eq_ker_pow_finrank_of_le (hq.trans (Nat.le_add_left k m))).symm
  rw [pow_add, hm, zero_mul, LinearMap.ker_zero, LinearMap.ker_eq_top] at h0
  have := LinearMap.congr_fun h0 (Submodule.Quotient.mk v)
  rw [← Submodule.mapQ_pow, Submodule.mapQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- The kernel of `x` is the image of `x ^ l` when `L = l + 1`. -/
theorem ker_mulX_eq_range_pow (l n : ℕ) :
    LinearMap.ker (mulX (l + 1) n) = LinearMap.range (mulX (l + 1) n ^ l) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    refine ⟨fun p => v (Fin.last l, p.2), funext fun p => ?_⟩
    rw [mulX_pow_apply]
    rcases eq_or_ne p.1 (Fin.last l) with h | h
    · rw [if_pos (by simp [h]), ← h]
    · have hlt : (p.1 : ℕ) < l := Fin.val_lt_last h
      rw [if_neg (by omega)]
      have e := congrFun (LinearMap.mem_ker.1 hv) (⟨p.1 + 1, by omega⟩, p.2)
      rw [mulX, LinearMap.pi_apply, dif_pos (Nat.succ_pos _), LinearMap.proj_apply] at e
      exact e.symm
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ']
    funext p
    rw [mulX_pow_apply, if_neg (by have := p.1.isLt; omega), Pi.zero_apply]

/-- An ideal of colength `l` contains the kernel of `x`. -/
theorem ker_mulX_le {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)}
    (hW : W ≤ W.comap (mulX (l + 1) n)) (hl : finrank ℂ W + l = (l + 1) * n) :
    LinearMap.ker (mulX (l + 1) n) ≤ W :=
  (ker_mulX_eq_range_pow l n).trans_le
    (range_mulX_pow_le_of_finrank (Submodule.map_le_iff_le_comap.2 hW) hl.ge)

/-- An ideal of colength `l` modulo its multiples of `x` has dimension `n`. -/
theorem finrank_quotient_shifted (hf : f.Monic)
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    finrank ℂ (W ⧸ shifted (l + 1) f.natDegree W) = f.natDegree := by
  have h₁ := finrank_map_mulX_add hf hW
  have h₂ := (Submodule.comapSubtypeEquivOfLe (p := W.map (mulX (l + 1) f.natDegree)) (q := W)
    (Submodule.map_le_iff_le_comap.2 hW.1)).finrank_eq
  have h₃ := (shifted (l + 1) f.natDegree W).finrank_quotient_add_finrank
  unfold shifted at *
  omega

end SkeinStructure.PlaneCurve

end
