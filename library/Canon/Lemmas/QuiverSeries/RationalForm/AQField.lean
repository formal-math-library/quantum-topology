import Canon.Lemmas.QuiverSeries.RationalForm.Framing
import Canon.Lemmas.QuiverSeries.Specialization

/-!
# Quiver form over `ℚ(a, q)` gives a quiver in some framing

A sequence in quiver form over `ℚ(a, q)` is, after a framing shift on the components of a link,
the specialised motivic series of a symmetric quiver with signed monomials as multipliers.
-/

noncomputable section

namespace QuiverSeries

open Finset Homfly KnotsQuivers

/-- In some framing of `c ≥ 1` components a sequence in quiver form is the specialised motivic
series of a symmetric quiver. -/
theorem IsQuiverSeq.exists_specializedSeries {P : ℕ → AQField}
    (hP : IsQuiverSeq (AQField.q : AQField) (AQField.a : AQField) P) {c : ℕ} (hc : 0 < c) :
    ∃ (f : Fin c → ℤ) (m : ℕ) (C : Matrix (Fin m) (Fin m) ℕ) (σ : Fin m → Fin 2)
      (α l : Fin m → ℤ), C.IsSymm ∧
      specializedSeries (C.map Nat.cast)
          (fun i => (((-1) ^ (σ i : ℕ) * AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) : AQField)) =
        PowerSeries.mk fun r => P r * ∏ j,
          ((((-1) ^ r * AQField.a ^ r * AQField.q ^ (r * (r - 1)) : AQFieldˣ) ^ f j : AQFieldˣ) :
            AQField) := by
  obtain ⟨f₀, h⟩ := hP.exists_quiver AQField.q.ne_zero AQField.a.ne_zero
  obtain ⟨m, C, σ, α, l, hC, hσ, h⟩ := h f₀ le_rfl
  refine ⟨fun j => if (j : ℕ) = 0 then f₀ else 0, m, C, fun i => ⟨σ i, Nat.lt_succ_of_le (hσ i)⟩,
    α, l, hC, PowerSeries.ext fun r => ?_⟩
  rw [coeff_specializedSeries, PowerSeries.coeff_mk,
    Finset.prod_eq_single_of_mem (⟨0, hc⟩ : Fin c) (mem_univ _) fun j _ hj => by
      dsimp only
      rw [if_neg fun h0 => hj (Fin.ext h0), zpow_zero, Units.val_one]]
  simp only [if_true, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  rw [h r]
  refine Finset.sum_nbij' (fun d => (d : Fin m → ℕ)) (fun d => Finsupp.equivFunOnFinite.symm d)
    (fun d hd => ?_) (fun d hd => ?_) (fun d _ => Finsupp.equivFunOnFinite.symm_apply_apply d)
    (fun d _ => rfl) (fun d _ => ?_)
  · simp only [mem_piAntidiag, mem_finsuppAntidiag] at hd ⊢
    exact ⟨hd.1, fun i _ => mem_univ i⟩
  · simp only [mem_piAntidiag, mem_finsuppAntidiag] at hd ⊢
    exact ⟨hd.1, subset_univ _⟩
  · congr 2
    rw [quadraticForm, ← zpow_natCast]
    congr 1
    push_cast
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end QuiverSeries
