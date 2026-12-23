/-
The arrow polynomial on the diagrams of one virtual link.
-/
import Canon.Lemmas.Virtual.Arrow.MoveSum

/-!
# The arrow polynomial under the moves

The state sum of the classical code gives the arrow polynomial of a diagram with a component up
to the factor `-A ^ 2 - A ^ (-2)`, which is not a zero divisor.  So the moves act on the arrow
polynomial as on that state sum, and the writhe cancels the factor of a first move.

## Main results

* `Virtual.Arrow.arrowBracket_eq_of_sameSum`: the moves other than the first.
* `Virtual.Arrow.arrowBracket_of_isClassicalMove1`: the first move.
* `Virtual.Arrow.invariant_of_equivalent`: diagrams of one link.
-/

open LaurentPolynomial

namespace Virtual.Arrow

/-- `-T 3` to the powers `1` and `-1`. -/
theorem neg_unit_T_three_zpow {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (((-(isUnit_T (R := ℤ) 3).unit) ^ ε : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (3 * ε) := by
  rcases hε with rfl | rfl
  · simp
  · rw [zpow_neg, zpow_one]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_neg, IsUnit.unit_spec, neg_mul_neg, ← T_add]
    norm_num

/-- The value `d` as a constant is not a zero divisor. -/
theorem isLeftRegular_C_delta :
    IsLeftRegular (MvPolynomial.C delta : MvPolynomial ℕ+ ℤ[T;T⁻¹]) := by
  rw [← arrowLoop_zero]
  exact isLeftRegular_arrowLoop_zero

variable {X Y : OrientedDiagram}

/-- Equal state sums of classical codes keep having a component. -/
theorem numComponents_pos_of_componentCount
    (h : componentCount (diagramCode X) = componentCount (diagramCode Y))
    (hX : 0 < X.code.numComponentsB) : 0 < Y.code.numComponentsB := by
  rwa [← componentCount_diagramCode_pos, ← h, componentCount_diagramCode_pos]

/-- Equal state sums give equal unnormalised polynomials. -/
theorem arrowBracket_eq_of_sameSum (h : SameSum X Y) (hX : 0 < X.code.numComponentsB) :
    X.arrowBracket = Y.arrowBracket := by
  refine isLeftRegular_C_delta ?_
  show MvPolynomial.C delta * X.arrowBracket = MvPolynomial.C delta * Y.arrowBracket
  rw [C_delta_mul_arrowBracket_eq X hX,
    C_delta_mul_arrowBracket_eq Y (numComponents_pos_of_componentCount h.2.2 hX), h.2.1]

/-- Equal writhes and state sums give equal polynomials. -/
theorem arrowPolynomial_eq_of_sameSum (h : SameSum X Y) (hX : 0 < X.code.numComponentsB) :
    X.arrowPolynomial = Y.arrowPolynomial := by
  rw [OrientedDiagram.arrowPolynomial, OrientedDiagram.arrowPolynomial,
    OrientedDiagram.writheFactor, OrientedDiagram.writheFactor, h.1,
    arrowBracket_eq_of_sameSum h hX]

/-- A first move in either direction: the writhe changes by `±1` and the unnormalised polynomial
is multiplied by the corresponding power of `-A ^ 3`. -/
theorem arrowBracket_of_isClassicalMove1 (h : X.IsClassicalMove1 Y)
    (hX : 0 < X.code.numComponentsB) :
    0 < Y.code.numComponentsB ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Y.writhe = X.writhe + ε ∧
      Y.arrowBracket = MvPolynomial.C (-T (3 * ε)) * X.arrowBracket := by
  obtain ⟨ε, hε, hw, hs, hc⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Y.writhe = X.writhe + ε ∧
      arrowSum Y = MvPolynomial.C (-T (3 * ε)) * arrowSum X ∧
      componentCount (diagramCode Y) = componentCount (diagramCode X) := by
    rcases h with h | h
    · exact arrowSum_of_addsCurl h
    · obtain ⟨ε, hε, hw, hs, hc⟩ := arrowSum_of_addsCurl h
      refine ⟨-ε, by omega, by omega, ?_, hc.symm⟩
      rw [hs, ← mul_assoc, ← map_mul, neg_mul_neg, ← T_add, mul_neg, neg_add_cancel, T_zero,
        map_one, one_mul]
  have hY := numComponents_pos_of_componentCount hc.symm hX
  refine ⟨hY, ε, hε, hw, isLeftRegular_C_delta ?_⟩
  show MvPolynomial.C delta * Y.arrowBracket = MvPolynomial.C delta * _
  rw [mul_left_comm, C_delta_mul_arrowBracket_eq X hX, C_delta_mul_arrowBracket_eq Y hY, hs]

/-- The writhe cancels the factor of a first move. -/
theorem arrowPolynomial_eq_of_isClassicalMove1 (h : X.IsClassicalMove1 Y)
    (hX : 0 < X.code.numComponentsB) : X.arrowPolynomial = Y.arrowPolynomial := by
  obtain ⟨-, ε, hε, hw, hb⟩ := arrowBracket_of_isClassicalMove1 h hX
  rw [OrientedDiagram.arrowPolynomial, OrientedDiagram.arrowPolynomial,
    OrientedDiagram.writheFactor, OrientedDiagram.writheFactor, hb, ← mul_assoc, ← map_mul,
    ← neg_unit_T_three_zpow hε, ← Units.val_mul, ← zpow_add, hw]
  congr 5
  ring

/-- Diagrams of one virtual link have components together and then have one arrow polynomial. -/
theorem invariant_of_equivalent (h : X.Equivalent Y) :
    (0 < X.code.numComponentsB ↔ 0 < Y.code.numComponentsB) ∧
      (0 < X.code.numComponentsB → X.arrowPolynomial = Y.arrowPolynomial) := by
  have key : ∀ {U V : OrientedDiagram}, SameSum U V →
      (0 < U.code.numComponentsB ↔ 0 < V.code.numComponentsB) ∧
        (0 < U.code.numComponentsB → U.arrowPolynomial = V.arrowPolynomial) := fun hs =>
    ⟨⟨numComponents_pos_of_componentCount hs.2.2,
      numComponents_pos_of_componentCount hs.2.2.symm⟩, arrowPolynomial_eq_of_sameSum hs⟩
  induction h with
  | rel U V h =>
    rcases h with h | h | h | h | h
    · exact key (sameSum_of_isPlanarIsotopic h)
    · exact ⟨⟨fun hU => (arrowBracket_of_isClassicalMove1 h hU).1,
        fun hV => (arrowBracket_of_isClassicalMove1 (Or.symm h) hV).1⟩,
        arrowPolynomial_eq_of_isClassicalMove1 h⟩
    · exact key (sameSum_of_isClassicalMove2 h)
    · exact key (sameSum_of_isClassicalMove3 h)
    · exact key (sameSum_of_isVirtualMove h)
  | refl U => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm U V _ ih => exact ⟨ih.1.symm, fun hV => (ih.2 (ih.1.2 hV)).symm⟩
  | trans U V W _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hU => (ih₁.2 hU).trans (ih₂.2 (ih₁.1.1 hU))⟩

end Virtual.Arrow
