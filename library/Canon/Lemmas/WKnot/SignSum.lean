import Canon.Lemmas.WKnot.FiniteType

/-!
# The sum of the signs of the crossings of a long w-knot

The sum of the signs of the crossings of a Gauss diagram is unchanged by the moves of long
w-knots, so it is a function on long w-knots, their self-linking number. The linear extension
of a map on long w-knots to the resolution of a singular diagram is the signed sum of its
values on the resolutions; for the sum of the signs this signed sum is `1` on a diagram with
one semi-virtual crossing and `0` on a diagram with at least two.
-/

namespace WKnot

open Finset

/-- The sum of the signs of the crossings of a long w-knot. It is well defined because every
move of long w-knot diagrams keeps the sum of the signs. -/
def LongWKnot.signSum : LongWKnot → ℤ :=
  Quot.lift LongGaussDiagram.signSum fun _ _ => LongGaussDiagram.signSum_eq_of_wMove

/-- On the class of a diagram, the sum of the signs is that of the diagram. -/
theorem LongWKnot.signSum_mk (G : LongGaussDiagram) :
    LongWKnot.signSum (LongWKnot.mk G) = G.signSum :=
  rfl

/-- Removing an arrow from a valid signed word lowers the sum of the signs of its diagram by
the sign of that arrow. -/
theorem LongGaussDiagram.signSum_ofWord_deleteArrow {x : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (hv : Valid x) {a : ℕ × ℤˣ} (ha : a ∈ tails x) :
    signSum (ofWord (deleteArrow a x)) = signSum (ofWord x) - ((a.2 : ℤˣ) : ℤ) := by
  rw [signSum_ofWord (hv.deleteArrow a), signSum_ofWord hv, tails_deleteArrow]
  exact sum_map_filter_ne _ hv.1 ha

variable {A : Type*} [AddCommGroup A]

/-- The linear extension of a map with values in a rational vector space, on the resolution
of a singular diagram: the signed sum of the values of the map on the resolutions. -/
theorem SingularDiagram.linearCombination_resolution_eq_sum [Module ℚ A] (V : LongWKnot → A)
    (K : SingularDiagram) :
    Finsupp.linearCombination ℚ V K.resolution =
      ∑ S ∈ K.semivirtual.powerset,
        ((∏ i ∈ S, K.diagram.sign i) * ∏ i ∈ K.semivirtual \ S, -K.diagram.sign i) •
          V (LongWKnot.mk (K.diagram.erase (K.semivirtual \ S))) := by
  unfold resolution
  rw [map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul, Finsupp.linearCombination_single, one_smul, ← Int.cast_smul_eq_zsmul ℚ]
  congr 1
  push_cast
  rfl

section

variable {ι : Type*} [DecidableEq ι]

/-- The linear extension of a map on the resolution of a word without semi-virtual arrows. -/
theorem linearCombination_resW_empty [Module ℚ A] (V : LongWKnot → A)
    (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    Finsupp.linearCombination ℚ V (resW x ∅) =
      V (LongWKnot.mk (LongGaussDiagram.ofWord x)) := by
  unfold resW
  rw [powerset_empty, sum_singleton, prod_empty, Finset.sdiff_self, prod_empty, one_mul,
    one_smul, Finsupp.linearCombination_single, one_smul]
  exact congrArg (fun w => V (LongWKnot.mk (LongGaussDiagram.ofWord w))) (eraseArrows_empty x)

/-- The linear extension of a map on the resolution of a word with one more semi-virtual
arrow. -/
theorem linearCombination_resW_insert [Module ℚ A] (V : LongWKnot → A) {a : ι × ℤˣ}
    {M : Finset (ι × ℤˣ)} (ha : a ∉ M) (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    Finsupp.linearCombination ℚ V (resW x (insert a M)) =
      sgn a • (Finsupp.linearCombination ℚ V (resW x M) -
        Finsupp.linearCombination ℚ V (resW (deleteArrow a x) M)) := by
  rw [resW_insert ha, map_smul, map_sub]

end

/-- On a word with one semi-virtual arrow the sum of the signs extends to `1`. -/
theorem linearCombination_signSum_resW_singleton {x : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (hv : Valid x) {a : ℕ × ℤˣ} (ha : a ∈ tails x) :
    Finsupp.linearCombination ℚ (fun L => (LongWKnot.signSum L : ℚ)) (resW x {a}) = 1 := by
  have e : ({a} : Finset (ℕ × ℤˣ)) = insert a ∅ := rfl
  rw [e, linearCombination_resW_insert _ (notMem_empty a), linearCombination_resW_empty,
    linearCombination_resW_empty, LongWKnot.signSum_mk, LongWKnot.signSum_mk,
    LongGaussDiagram.signSum_ofWord_deleteArrow hv ha, Int.cast_sub, sub_sub_cancel, smul_eq_mul]
  exact sgn_mul_self a

/-- On a word with at least two semi-virtual arrows the sum of the signs extends to `0`. -/
theorem linearCombination_signSum_resW_eq_zero (M : Finset (ℕ × ℤˣ)) :
    ∀ {x : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}, Valid x → (∀ b ∈ M, b ∈ tails x) → 2 ≤ M.card →
      Finsupp.linearCombination ℚ (fun L => (LongWKnot.signSum L : ℚ)) (resW x M) = 0 := by
  induction M using Finset.induction_on with
  | empty =>
    intro x _ _ h
    simp at h
  | insert a M ha ih =>
    intro x hv hM hc
    rw [card_insert_of_notMem ha] at hc
    rw [linearCombination_resW_insert _ ha]
    have hM' : ∀ b ∈ M, b ∈ tails x := fun b hb => hM b (mem_insert_of_mem hb)
    have hM'' : ∀ b ∈ M, b ∈ tails (deleteArrow a x) := fun b hb => by
      rw [tails_deleteArrow]
      exact List.mem_filter.2 ⟨hM' b hb, by simpa using fun e : b = a => ha (e ▸ hb)⟩
    rcases Nat.lt_or_ge M.card 2 with h2 | h2
    · obtain ⟨b, rfl⟩ := card_eq_one.1 (by omega : M.card = 1)
      rw [linearCombination_signSum_resW_singleton hv (hM' b (mem_singleton_self b)),
        linearCombination_signSum_resW_singleton (hv.deleteArrow a)
          (hM'' b (mem_singleton_self b)), sub_self, smul_zero]
    · rw [ih hv hM' h2, ih (hv.deleteArrow a) hM'' h2, sub_self, smul_zero]

/-- The signed sum of the sums of the signs over the resolutions of a singular diagram with
at least two semi-virtual crossings is zero. -/
theorem SingularDiagram.sum_powerset_signSum_erase (K : SingularDiagram)
    (h : 2 ≤ K.semivirtual.card) :
    ∑ S ∈ K.semivirtual.powerset,
      ((∏ i ∈ S, K.diagram.sign i) * ∏ i ∈ K.semivirtual \ S, -K.diagram.sign i) •
        LongWKnot.signSum (LongWKnot.mk (K.diagram.erase (K.semivirtual \ S))) = 0 := by
  have e := K.linearCombination_resolution_eq_sum fun L => (LongWKnot.signSum L : ℚ)
  rw [K.resolution_eq_resW, linearCombination_signSum_resW_eq_zero _ K.diagram.valid_word
    (fun b hb => (LongGaussDiagram.mem_arrowSet.1 hb).1)
    (by rw [K.diagram.card_arrowSet K.subset]; exact h)] at e
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_zero, e, Int.cast_sum]
  exact sum_congr rfl fun S _ => by
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

/-- The signed count of the resolutions of a singular diagram with a semi-virtual crossing is
zero. -/
theorem SingularDiagram.sum_powerset_prod_sign (K : SingularDiagram)
    (h : K.semivirtual.Nonempty) :
    ∑ S ∈ K.semivirtual.powerset,
      (∏ i ∈ S, K.diagram.sign i) * ∏ i ∈ K.semivirtual \ S, -K.diagram.sign i = 0 := by
  rw [← prod_add]
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero hi (add_neg_cancel _)

end WKnot
