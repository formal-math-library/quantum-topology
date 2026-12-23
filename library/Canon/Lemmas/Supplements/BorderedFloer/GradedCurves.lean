/-
The displacements of the curves of a graded type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange
import Canon.Lemmas.Supplements.BorderedFloer.GradedTypeD

/-!
# Curves of graded type D structures

A grading of a type D structure by integers on its generators and on the four sides of the cut-open
torus gives a linear relation between the two displacements of every curve that represents it.

## Main results

* `Supplements.TypeDGrading.displacement_relation`: the relation.
-/

open BorderedFloer CurveUniqueness PuncturedTorus

namespace Supplements.TypeDGrading

/-- The sum of the differences of two opposite sides over the letters of a word is given by the
displacement of its curve. -/
theorem sum_inSide_sub_outSide {k : ℕ} (w : Fin (k + 1) → ZMod 4) {p : ℤ × ℤ}
    (hp : ∀ t, wordCurve w (t + 1) = wordCurve w t + latticePoint p) (κ : Fin 4 → ℤ) :
    ∑ i, (κ (inSide (w i)) - κ (outSide (w i))) =
      p.1 * (κ 2 - κ 0) + p.2 * (κ 1 - κ 3) := by
  have hl : (wordLetters w).map some ≠ [] := by simp [wordLetters]
  let L : ℤ × ℤ →+ ℤ :=
    { toFun := fun p => p.1 * (κ 2 - κ 0) + p.2 * (κ 1 - κ 3)
      map_zero' := by simp
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hL : ∀ d : ZMod 4, L (stepOf (some (dirLetter d))) = κ (inSide d) - κ (outSide d) := by
    intro d
    have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
    rcases hc with rfl | rfl | rfl | rfl
    · show L (stepOf (some (1, false))) = κ 3 - κ 1
      simp [L, stepOf]
    · show L (stepOf (some (0, false))) = κ 0 - κ 2
      simp [L, stepOf]
    · show L (stepOf (some (1, true))) = κ 1 - κ 3
      simp [L, stepOf]
    · show L (stepOf (some (0, true))) = κ 2 - κ 0
      simp [L, stepOf]
  have hp' : p = totalStep ((wordLetters w).map some) := by
    have h := hp 0
    rw [wordCurve_eq_polygon, polygon_add_one hl] at h
    exact (latticePoint_injective (add_left_cancel h)).symm
  show _ = L p
  rw [hp', totalStep, map_list_sum, List.map_map, List.map_map, wordLetters, List.map_ofFn,
    List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => (hL (w i)).symm

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {κ : Fin 4 → ℤ} {h : G → ℤ}

/-- **The displacements of the curves of a graded type D structure** satisfy a linear relation. -/
theorem displacement_relation (hN : IsGrading N κ h) {r : ℕ} {C : Fin r → DecoratedCurve}
    (hC : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) (c : Fin r) {p : ℤ × ℤ}
    (hp : ∀ t, (C c).curve (t + 1) = (C c).curve t + latticePoint p) :
    p.1 * (κ 2 - κ 0) + p.2 * (κ 1 - κ 3) = 0 := by
  obtain ⟨-, k, w, P, hw, hidem, hδ, hP⟩ := hC
  let B := wordBands w (fun c => (hw c).1) (fun c => (C c).monodromy) P hidem hδ
  obtain ⟨-, ⟨q, hq⟩, -⟩ := isClosedCurve_wordCurve (w c)
  obtain rfl : p = q := displacement_eq_of_isFreelyHomotopic (hw c).2 hp hq
  rw [← sum_inSide_sub_outSide (w c) hq κ, ← weight_eq_zero hN B hP (e := (⟨c, 0⟩, true))
    (C c).rank_pos (returns_wordBands_true w _ _ P hidem hδ c 0).1, weight, Finset.sum_range,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hval : ∀ i : Fin (k c + 1), (· + 1)^[(i : ℕ)] (0 : Fin (k c + 1)) = i := fun i =>
    Fin.ext (by rw [val_add_one_iterate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.isLt])
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [next_iterate_true, hval]
    rfl
  · rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (k c + 1)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [route_true, Function.iterate_succ_apply', hval]
    rfl

end Supplements.TypeDGrading
