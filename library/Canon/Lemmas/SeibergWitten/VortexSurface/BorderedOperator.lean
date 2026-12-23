/-
Operators with slow directions, with further unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowOperator

/-!
# Operators with slow directions and further unknowns

To an operator with slow directions we add finitely many unknowns and equations. The estimates of
`IsSlowlyOnto` persist when the operator and these unknowns and equations change little.

## Main definition

* `SeibergWitten.borderSeminorm`: seminorms of vectors with further unknowns.

## Main results

* `SeibergWitten.IsSlowlyOnto.exists_le_mul`: solutions that are bounded by the right side.
* `SeibergWitten.isSlowlyOnto_of_borderSeminorm_sub_le`: the estimates for nearby operators.
-/

noncomputable section

namespace SeibergWitten

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Solutions that are bounded by the right side. -/
theorem IsSlowlyOnto.exists_le_mul {T' : Type*} [AddCommGroup T'] [Module ℝ T']
    {a p q : Seminorm ℝ T} {b s : Seminorm ℝ T'} {z w : ℝ} {L : T →ₗ[ℝ] T'}
    (h : IsSlowlyOnto a b s p q z w L) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hs : ∀ F, s F ≤ b F) (F : T') {ε : ℝ} (hε : 0 < ε) :
    ∃ x, a x ≤ 3 * z * b F ∧ b (L x - F) ≤ ε := by
  have hb : 0 ≤ b F := apply_nonneg b F
  rcases hb.eq_or_lt with h1 | h1
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero]
      positivity
    · rw [map_zero, zero_sub, map_neg_eq_map, ← h1]
      exact hε.le
  · obtain ⟨x, h2, h3⟩ := h.exists_le F (lt_min hε h1)
    refine ⟨x, h2.trans ?_, h3.trans (min_le_left _ _)⟩
    have h4 : z * (s F + b F / w ^ 2) ≤ z * (b F + b F) := by
      gcongr
      exacts [hs F, div_le_self hb (one_le_pow₀ hw)]
    have h5 : min ε (b F) ≤ z * b F := (min_le_right _ _).trans (le_mul_of_one_le_left hb hz)
    linarith

/-- The seminorm `p` and the norm of vectors. -/
def borderSeminorm (p : Seminorm ℝ T) (n : ℕ) : Seminorm ℝ (T × (Fin n → ℝ)) :=
  p.comp (.fst ℝ _ _) + (normSeminorm ℝ (Fin n → ℝ)).comp (.snd ℝ _ _)

theorem borderSeminorm_apply (p : Seminorm ℝ T) {n : ℕ} (x : T × (Fin n → ℝ)) :
    borderSeminorm p n x = p x.1 + ‖x.2‖ := rfl

/-- **Nearby operators** with further unknowns and equations. -/
theorem isSlowlyOnto_of_borderSeminorm_sub_le {m n : ℕ} {a s p q : Seminorm ℝ T}
    {L L' : T × (Fin m → ℝ) →ₗ[ℝ] T × (Fin n → ℝ)} {z w : ℝ}
    (h : IsSlowlyOnto (borderSeminorm a m) (borderSeminorm a n) (borderSeminorm s n)
      (borderSeminorm (p + a) m) (borderSeminorm (q + a) m) z w L)
    (hz : 800 ≤ z) (hw : z ^ 8 ≤ w) (hs : ∀ V, s V ≤ a V)
    (h1 : ∀ x, borderSeminorm a n ((L' - L) x) ≤ z / w ^ 4 * (5 * p x.1 + (‖x.2‖ + a x.1)))
    (h2 : ∀ x, borderSeminorm s n ((L' - L) x) ≤
      5 * (z / w ^ 4 * q x.1 + z / w ^ 8 * p x.1) + z / w ^ 4 * (‖x.2‖ + a x.1)) :
    IsSlowlyOnto (borderSeminorm a m) (borderSeminorm a n) (borderSeminorm s n)
      (borderSeminorm (p + a) m) (borderSeminorm (q + a) m) (z ^ 8) w L' := by
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := (pow_pos hz0 8).trans_le hw
  have h3 := h.add (P := L' - L) (C := 8) (by norm_num) (by linarith) hw (fun x => ?_) (fun x => ?_)
    fun x => ?_
  · rwa [add_sub_cancel] at h3
  · rw [borderSeminorm_apply, borderSeminorm_apply]
    linarith [hs x.1, apply_nonneg a x.1, norm_nonneg x.2]
  · refine (h1 x).trans ?_
    change _ ≤ 8 * z / w ^ 4 * (p x.1 + a x.1 + ‖x.2‖)
    rw [mul_div_assoc, mul_assoc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [apply_nonneg p x.1, apply_nonneg a x.1, norm_nonneg x.2]
  · refine (h2 x).trans ?_
    change _ ≤ 8 * z * ((q x.1 + a x.1 + ‖x.2‖) / w ^ 4 + (p x.1 + a x.1 + ‖x.2‖) / w ^ 8)
    have h4 : 0 ≤ z / w ^ 4 * q x.1 := mul_nonneg (by positivity) (apply_nonneg q _)
    have h5 : 0 ≤ z / w ^ 8 * p x.1 := mul_nonneg (by positivity) (apply_nonneg p _)
    have h6 : 0 ≤ a x.1 + ‖x.2‖ := add_nonneg (apply_nonneg a _) (norm_nonneg _)
    have h7 : 0 ≤ z / w ^ 4 * (a x.1 + ‖x.2‖) := by positivity
    have h8 : 0 ≤ z / w ^ 8 * (a x.1 + ‖x.2‖) := by positivity
    have h9 : 8 * z * ((q x.1 + a x.1 + ‖x.2‖) / w ^ 4 + (p x.1 + a x.1 + ‖x.2‖) / w ^ 8) =
        8 * (z / w ^ 4 * q x.1 + z / w ^ 8 * p x.1 + z / w ^ 4 * (a x.1 + ‖x.2‖) +
          z / w ^ 8 * (a x.1 + ‖x.2‖)) := by ring
    rw [h9, add_comm ‖x.2‖]
    linarith

end SeibergWitten
