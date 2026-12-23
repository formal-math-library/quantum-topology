/-
The rates of the Ricci and the scalar curvature against the derivatives of the curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Surgery.Harnack.TensorBounds

/-!
# Rates of curvature under Ricci flow

Bounds on `|Rm|`, `|∇Rm|` and `|∇²Rm|` bound the rates of `Ric (v, v)` and of `R` under Ricci
flow.

* `Riemannian.Coord.exists_abs_rates_le`: the bounds.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian.Coord

/-- **The rates of curvature.** Where `|∇ᵏRm|² ≤ B` for `k ≤ 2`, the rate of `Ric (v, v)` under
Ricci flow is at most `C g (v, v)` and the rate of `R` at most `C`. -/
theorem exists_abs_rates_le (n : ℕ) (B : ℝ) :
    ∃ C ≥ 0, ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) (y : Space n),
      IsMetricOn g U → y ∈ U → (∀ k ≤ 2, derivSq g k y ≤ B) →
      (∀ v : Space n, |∑ i, ∑ j, v i * v j * ricRate g i j y| ≤ C * g y v v) ∧
        |lap g (scal g) y + 2 * tensorInner g (ric g) (ric g) y| ≤ C := by
  set A := ((n : ℝ) ^ 2 + 1) * √B with hA
  set M := A + 2 * ((n * n : ℕ) * A ^ 2) + 2 * (n * A ^ 2) with hM
  have hA0 : 0 ≤ A := by positivity
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max (√((Fintype.card (Fin 2 → Fin n) : ℝ) * M ^ 2))
      (√((n : ℝ) ^ 6 * B) + 2 * ((n : ℝ) ^ 2 * B)),
    (Real.sqrt_nonneg _).trans (le_max_left _ _), fun g U y hg hy hB => ?_⟩
  obtain ⟨E, hE⟩ := isGram_ginv hg hy
  obtain ⟨hR, hS, -, hL, -⟩ := curvature_frame_le hg hy hE hB
  refine ⟨fun v => ?_, ?_⟩
  · set T : Comp n 2 := fun a z => ricRate g (a 0) (a 1) z with hT
    have hfr : ∀ a, |TensorCalc.frame E (fun I => T I y) a| ≤ M := fun a => by
      rw [show a = ![a 0, a 1] from funext fun s => by fin_cases s <;> rfl, frame_two]
      obtain ⟨h1, h2⟩ := reaction_frame_le hg hy hE hR hS (a 0) (a 1)
      obtain ⟨-, h3⟩ := reaction_frame_le hg hy hE hR hS (a 1) (a 0)
      have h4 := hL ![a 0, a 1]
      rw [frame_two (fun (I : Fin 2 → Fin n) z => lap2 g (ric g) (I 0) (I 1) z)] at h4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
      have e : ∑ i, ∑ j, E (a 0) i * E (a 1) j * T ![i, j] y =
          (∑ i, ∑ j, E (a 0) i * E (a 1) j * lap2 g (ric g) i j y) +
            (∑ i, ∑ j, E (a 0) i * E (a 1) j * riemRic g i j y) +
            (∑ i, ∑ j, E (a 1) i * E (a 0) j * riemRic g i j y) -
            2 * ∑ i, ∑ j, E (a 0) i * E (a 1) j * ricSq g i j y := by
        rw [sum_comm (f := fun i j => E (a 1) i * E (a 0) j * riemRic g i j y), mul_sum]
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [hT, ricRate, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e, hM]
      rw [abs_le] at h1 h2 h3 h4 ⊢
      simp only [hA] at h4 ⊢
      constructor <;> linarith
    have hcomp : compSq g T y ≤ (Fintype.card (Fin 2 → Fin n) : ℝ) * M ^ 2 := by
      rw [compSq_eq, TensorCalc.inner_eq_sum_frame hE]
      refine (sum_le_card_nsmul _ _ (M ^ 2) fun J _ => ?_).trans_eq (by
        rw [nsmul_eq_mul, card_univ])
      rw [← sq]
      exact sq_le_sq.2 ((hfr J).trans (le_abs_self M))
    have hpos : 0 ≤ g y v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (hg.pos y hy v hv).le
    have h := sq_sum_le hg hy T fun _ => v
    simp only [Fin.prod_univ_two, sum_two, hT, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    refine (Real.abs_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hcomp
      (mul_nonneg hpos hpos)))).trans ?_
    rw [Real.sqrt_mul' _ (mul_nonneg hpos hpos), Real.sqrt_mul_self hpos]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : |lap g (scal g) y| ≤ √((n : ℝ) ^ 6 * B) := Real.abs_le_sqrt
      ((sq_lap_scal_le hg hy).trans (mul_le_mul_of_nonneg_left (hB 2 le_rfl) (by positivity)))
    have h2 : tensorInner g (ric g) (ric g) y ≤ (n : ℝ) ^ 2 * B := by
      rw [← compInner_two g (ric g) (ric g) y]
      exact (compSq_covIter_ricComp_le hg hy 0).trans
        (mul_le_mul_of_nonneg_left (hB 0 (Nat.zero_le _)) (by positivity))
    have h3 : 0 ≤ tensorInner g (ric g) (ric g) y := by
      rw [← compInner_two g (ric g) (ric g) y]
      exact compSq_nonneg hg hy _
    rw [abs_le] at h1 ⊢
    constructor <;> linarith

end Riemannian.Coord
