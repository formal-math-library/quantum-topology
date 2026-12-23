/-
Rearranging products of forms on tuples of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts

/-!
# Products with one factor moved, merged or restricted to a part

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_wedgeForm_block`: a product may stand as one factor.
* `QuantisationTheory.BVBFV.wedgeValue_move_right`: a factor moves to the right.
* `QuantisationTheory.BVBFV.wedgeValue_ofFn_succAbove`: one factor of a family stands last.
-/

open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A product may stand as one factor. -/
theorem wedgeValue_wedgeForm_block (pre B post : List (HomForm V)) {D : ℕ}
    (hD : degreeSum B = D) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ (⟨D, wedgeForm D B⟩ :: post)) w = wedgeValue (pre ++ (B ++ post)) w := by
  induction pre generalizing N with
  | nil =>
    rw [List.nil_append, List.nil_append]
    by_cases hN : D + degreeSum post = N
    · subst hN
      rw [wedgeValue_cons_wedgeForm (⟨D, wedgeForm D B⟩ : HomForm V) post rfl rfl w, ← wedgeForm_append B post hD rfl,
        wedgeForm_apply]
      rfl
    · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN),
        wedgeValue_of_degreeSum_ne (by rwa [degreeSum_append, hD])]
  | cons c pre ih =>
    simp only [List.cons_append]
    refine (wedgeValue_cons_congr c ?_ (c := 1) (fun M v => by rw [one_mul]; exact ih v) w).trans
      (one_mul _)
    simp [degreeSum_append, degreeSum, hD]

/-- A factor moves to the right with the sign of the degrees passed. -/
theorem wedgeValue_move_right (pre : List (HomForm V)) (a : HomForm V) (l post : List (HomForm V))
    {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ a :: (l ++ post)) w =
      (-1) ^ (a.1 * degreeSum l) * wedgeValue (pre ++ l ++ a :: post) w := by
  rw [wedgeValue_move_front, wedgeValue_move_front (pre ++ l), List.append_assoc, ← mul_assoc,
    ← pow_add, degreeSum_append]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  simp only [Nat.even_add, Nat.even_mul]
  tauto

/-- **One factor of a family stands behind the others.** -/
theorem wedgeValue_ofFn_succAbove {k : ℕ} (f : Fin (k + 1) → HomForm V) (r : Fin (k + 1))
    (pre post : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ List.ofFn f ++ post) w =
      (-1) ^ ((f r).1 * ∑ j : Fin k, if r ≤ j.castSucc then (f j.succ).1 else 0) *
        wedgeValue (pre ++ List.ofFn (f ∘ r.succAbove) ++ f r :: post) w := by
  induction k generalizing pre with
  | zero =>
    obtain rfl : r = 0 := Fin.ext (by omega)
    simp
  | succ k ih =>
    induction r using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.append_assoc pre (f 0 :: _), List.cons_append, wedgeValue_move_right,
        List.ofFn_eq_map (f := fun i => f i.succ), degreeSum_map, ← List.ofFn_eq_map,
        List.sum_ofFn]
      rw [← List.ofFn_eq_map (f := fun i => f i.succ)]
      simp [Function.comp_def]
    | succ r =>
      rw [List.ofFn_succ, List.ofFn_succ (f := f ∘ r.succ.succAbove),
        show pre ++ (f 0 :: List.ofFn fun i => f i.succ) ++ post =
          (pre ++ [f 0]) ++ List.ofFn (fun i => f i.succ) ++ post by simp,
        ih (fun i => f i.succ) r (pre ++ [f 0])]
      refine congrArg₂ (· * ·) (congrArg _ (congrArg _ ?_)) ?_
      · rw [Fin.sum_univ_succ]
        simp [Fin.le_def]
      · simp [Function.comp_def, List.append_assoc]

end QuantisationTheory.BVBFV

end
