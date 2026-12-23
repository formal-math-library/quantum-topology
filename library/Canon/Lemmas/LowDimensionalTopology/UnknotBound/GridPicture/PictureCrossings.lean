/-
The number of crossings of a picture of corner data.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.CrossingCount
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Crossings of a picture

A crossing of a picture lies over the meeting point of a vertical segment and a horizontal segment
that cross.  If the vertical segments of a period stand at different places, they can be numbered
from left to right, and twice the number of crossings is at most `(n - 1) ^ 2`, whatever the
levels.

## Main results

* `LowDimensionalTopology.GridPicture.IsPicture.crossings_subset`
* `LowDimensionalTopology.GridPicture.IsPicture.two_mul_crossingNumber_le`
-/

open Real Set Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {a b lev : ℤ → ℝ} {D : Diagram.PlaneDiagram 1}

/-- The crossings of a picture lie over the crossings of the segments. -/
theorem IsPicture.crossings_subset (hD : IsPicture n a b lev D) :
    D.crossings ⊆ {P | ∃ q p, Crosses a b q p ∧ P = !₂[a q, b (p + 1)]} := by
  obtain ⟨K, c, L, hn, hc', hc, h, -, hL, hp⟩ := hD
  rintro P ⟨i, j, s, t, rfl, ht, hne⟩
  have he : curve n a b c s = curve n a b c t := by
    rw [← vertProj_eq_curve hL i s, ← vertProj_eq_curve hL j t, ← hp.1, ← hp.1, ht]
  rcases sameParam_or_crossingAt h hn hc hc' he with hk | ⟨q, p, τ, σ, hcase, hx⟩
  · exact absurd ⟨Subsingleton.elim i j, hk⟩ hne
  refine ⟨q, p, hx.crosses, ?_⟩
  rw [hp.1, vertProj_eq_curve hL, curve]
  rcases hcase with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e]
  · rw [hx.fst_vertical, hx.snd_vertical]
  · rw [hx.fst_horizontal, hx.snd_horizontal]

/-- **The crossing bound for pictures.** -/
theorem IsPicture.two_mul_crossingNumber_le (hD : IsPicture n a b lev D)
    (ha : ∀ q q', a q = a q' → (n : ℤ) ∣ q - q') :
    2 * D.crossingNumber ≤ (n - 1) ^ 2 := by
  obtain ⟨K, -, -, hn, -, -, h, -⟩ := id hD
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have inj : Function.Injective fun j : Fin (m + 1) => a j.val := by
    intro i j hij
    have := Int.eq_zero_of_abs_lt_dvd (ha _ _ hij) (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  set r : Equiv.Perm (Fin (m + 1)) := Tuple.sort fun j => a j.val
  have hr : StrictMono fun k => a (r k).val :=
    (Tuple.monotone_sort fun j : Fin (m + 1) => a j.val).strictMono_of_injective
      (inj.comp r.injective)
  have lt_iff : ∀ x y, r.symm x < r.symm y ↔ a x.val < a y.val := fun x y => by
    simpa using (hr.lt_iff_lt (a := r.symm x) (b := r.symm y)).symm
  have per : ∀ q : ℤ, ∃ x : Fin (m + 1), ∀ {f : ℤ → ℝ}, (∀ q, f (q + (m + 1 : ℕ)) = f q) →
      f x.val = f q ∧ f (finRotate (m + 1) x).val = f (q + 1) := by
    intro q
    have h0 := Int.emod_nonneg q (show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos q (show (0 : ℤ) < (m + 1 : ℕ) by omega)
    have h2 := Int.emod_add_mul_ediv q (m + 1 : ℕ)
    refine ⟨⟨(q % (m + 1 : ℕ)).toNat, by omega⟩, fun {f} hf => ⟨?_, ?_⟩⟩
    · rw [← add_mul_eq hf _ (q / (m + 1 : ℕ))]
      congr 1
      simp only [Int.toNat_of_nonneg h0]
      exact h2
    · simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
      split_ifs with hl
      · rw [← add_mul_eq hf _ (q / (m + 1 : ℕ) + 1)]
        congr 1
        rw [mul_add, mul_one]
        omega
      · rw [← add_mul_eq hf _ (q / (m + 1 : ℕ))]
        congr 1
        simp only [Nat.cast_succ] at h0 h2 ⊢
        omega
  let σ : Equiv.Perm (Fin (m + 1)) := r.trans ((finRotate (m + 1)).trans r.symm)
  let S : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun jk =>
    jk.2 < jk.1 ∧ jk.1 < σ jk.2 ∨ σ jk.2 < jk.1 ∧ jk.1 < jk.2
  let point : Fin (m + 1) × Fin (m + 1) → EuclideanSpace ℝ (Fin 2) := fun jk =>
    !₂[a (r jk.1).val, b (finRotate (m + 1) (r jk.2)).val]
  have hsub : D.crossings ⊆ (S.image point : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro P hP
    obtain ⟨q, p, hx, rfl⟩ := hD.crossings_subset hP
    obtain ⟨x, hx'⟩ := per q
    obtain ⟨y, hy'⟩ := per p
    obtain ⟨hx₀, -⟩ := hx' h.periodic_fst
    obtain ⟨hy₀, hy₁⟩ := hy' h.periodic_fst
    rw [Finset.coe_image]
    refine ⟨(r.symm x, r.symm y), ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      simpa [-finRotate_apply, σ, lt_iff, hx₀, hy₀, hy₁, Strictly] using hx.1
    · simp [-finRotate_apply, point, hx₀, (hy' h.periodic_snd).2]
  calc 2 * D.crossingNumber ≤ 2 * S.card := by
        gcongr
        exact (ncard_le_ncard hsub (Finset.finite_toSet _)).trans
          ((ncard_coe_finset _).trans_le Finset.card_image_le)
    _ ≤ (m + 1 - 1) ^ 2 := LowDimensionalTopology.two_mul_card_spanning_le σ

end LowDimensionalTopology.GridPicture
