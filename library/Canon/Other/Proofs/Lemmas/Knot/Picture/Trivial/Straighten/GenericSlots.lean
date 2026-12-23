import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LegTable
import Mathlib.Algebra.Polynomial.Roots

/-!
# Slots in general position

Inner slots are moved a little along the curve with a power of the parameter for each leg, so
that distinct pairs of legs meet at distinct levels.

## Main results

* `Canon.LegTable.exists_isSimple`.
-/

noncomputable section

open Polynomial Set Filter Topology

namespace Canon.LegTable

variable {n : ℕ}

/-- The inner slots moved along the parameter `t`, as a polynomial in it. -/
private def slotPoly (φ : Fin n → ℝ) (k : Fin n) : ℝ[X] := C (φ k) + X ^ ((k : ℕ) + 1)

private theorem coeff_slotPoly (φ : Fin n → ℝ) (k i : Fin n) :
    (slotPoly φ k).coeff ((i : ℕ) + 1) = if k = i then 1 else 0 := by
  simp [slotPoly, coeff_C, coeff_X_pow, Fin.ext_iff, eq_comm]

/-- Arbitrarily near slots with the same order make the meetings of distinct pairs distinct. -/
theorem exists_isSimple {φ ψ : Fin n → ℝ} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ' : Fin n → ℝ, (∀ k, |φ' k - φ k| < ε) ∧ (∀ k l, φ k < φ l → φ' k < φ' l) ∧
      ∀ out below, (⟨φ', ψ, out, below⟩ : LegTable n).IsSimple := by
  classical
  let Q : Fin n × Fin n → Fin n × Fin n → ℝ[X] := fun p q =>
    C (ψ q.1 - ψ q.2) * (slotPoly φ p.1 - slotPoly φ p.2) -
      C (ψ p.1 - ψ p.2) * (slotPoly φ q.1 - slotPoly φ q.2)
  let bad : Set ℝ := ⋃ p : Fin n × Fin n, ⋃ q : Fin n × Fin n,
    if Q p q = 0 then ∅ else {t | (Q p q).IsRoot t}
  have hbad : bad.Finite := finite_iUnion fun p => finite_iUnion fun q => by
    split_ifs with h
    exacts [finite_empty, finite_setOfPred_isRoot h]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ k, |(slotPoly φ k).eval t - φ k| < ε) ∧
      ∀ k l, φ k < φ l → (slotPoly φ k).eval t < (slotPoly φ l).eval t := by
    have hc : ∀ k, Tendsto (fun t => (slotPoly φ k).eval t) (𝓝 0) (𝓝 (φ k)) := fun k => by
      have := (slotPoly φ k).continuous.tendsto 0
      simpa [slotPoly] using this
    refine (eventually_all.2 fun k => ?_).and (eventually_all.2 fun k => eventually_all.2 fun l => ?_)
    · exact (hc k).eventually (eventually_abs_sub_lt _ hε)
    · by_cases hkl : φ k < φ l
      · exact ((hc k).eventually_lt (hc l) hkl).mono fun _ ht _ => ht
      · exact .of_forall fun _ h => absurd h hkl
  obtain ⟨t, ⟨hsmall, hord⟩, ht⟩ : ∃ t, ((∀ k, |(slotPoly φ k).eval t - φ k| < ε) ∧
      ∀ k l, φ k < φ l → (slotPoly φ k).eval t < (slotPoly φ l).eval t) ∧ t ∉ bad := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    obtain ⟨t, ht, ht'⟩ := ((Ioo_infinite hδ).sdiff hbad).nonempty
    exact ⟨t, hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2), ht'⟩
  refine ⟨fun k => (slotPoly φ k).eval t, hsmall, hord, fun out below =>
    ⟨fun k l h => ?_, hψ, fun u hu k l k' l' hkl hkl' he he' => ?_⟩⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (hφ.ne hne) with h' | h'
    exacts [(hord k l h').ne h, (hord l k h').ne h.symm]
  simp only [angle_eq] at he he'
  set S := Real.smoothTransition u
  by_contra hpairs
  have hroot : (Q (k, l) (k', l')).eval t = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C]
    rcases eq_or_ne S 0 with hS | hS
    · rw [hS] at he he'
      linear_combination (ψ k' - ψ l') * he - (ψ k - ψ l) * he'
    · refine mul_left_cancel₀ hS ?_
      linear_combination ((slotPoly φ k).eval t - (slotPoly φ l).eval t) * he' -
        ((slotPoly φ k').eval t - (slotPoly φ l').eval t) * he
  have hzero : Q (k, l) (k', l') = 0 := by
    by_contra hne
    refine ht (mem_iUnion.2 ⟨(k, l), mem_iUnion.2 ⟨(k', l'), ?_⟩⟩)
    rw [if_neg hne]
    exact hroot
  obtain ⟨i, hi, hik, hil⟩ : ∃ i, (i = k' ∨ i = l') ∧ k ≠ i ∧ l ≠ i := by
    by_contra! hnot
    by_cases h₁ : k = k'
    · by_cases h₂ : k = l'
      · exact hkl' (h₁.symm.trans h₂)
      · exact hpairs (.inl ⟨h₁, hnot l' (.inr rfl) h₂⟩)
    · have h₁' := hnot k' (.inl rfl) h₁
      by_cases h₂ : k = l'
      · exact hpairs (.inr ⟨h₂, h₁'⟩)
      · exact hkl' (h₁'.symm.trans (hnot l' (.inr rfl) h₂))
  have hcoeff := congrArg (fun P => P.coeff ((i : ℕ) + 1)) hzero
  simp only [Q, coeff_sub, coeff_C_mul, coeff_slotPoly, coeff_zero, if_neg hik, if_neg hil] at hcoeff
  rcases hi with rfl | rfl
  · rw [if_pos rfl, if_neg hkl'.symm] at hcoeff
    exact hkl (hψ (by linarith))
  · rw [if_neg hkl', if_pos rfl] at hcoeff
    exact hkl (hψ (by linarith))

end Canon.LegTable

end
