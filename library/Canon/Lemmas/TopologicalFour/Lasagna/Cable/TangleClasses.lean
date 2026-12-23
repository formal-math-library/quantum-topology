/-
Tangle complexes up to homotopy equivalence, with their products and moves in the two degrees.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.SlideSound

/-!
# Classes of tangle complexes

`BarNatan.StackClass` is the monoid of complexes on `N + N` points up to homotopy equivalence.
Cables of a knot with bands of different widths need products of tangles with different numbers of
bottom and top points, and moves of the homological and the quantum degree by different numbers.

## Main definitions

* `TopologicalFour.TangleClass R a b`: bounded above complexes of tangles from `a` to `b` points
  up to homotopy equivalence, stacked by `x.comp y` (`x` on top).
* `TopologicalFour.TangleClass.shift`: moves by `r` in the homological, `t` in the quantum degree.
* `TopologicalFour.TangleClass.diag`: a crossingless tangle in degree `0`.

## Main results

* `TopologicalFour.TangleClass.shift_comp`, `TopologicalFour.TangleClass.comp_shift`: moves go
  through products.
* `TopologicalFour.TangleClass.mk_oneSummand`: a complex of one summand is a moved tangle.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace TopologicalFour

open TemperleyLiebB (Diagram)
open ShiftedDotted (shiftBy)

variable (R : Type) [CommRing R]

/-- A complex of tangles from `a` to `b` points that is bounded above. -/
abbrev BddTangle (a b : ℕ) :=
  {K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ // boundedAbove K}

instance BddTangle.instSetoid (a b : ℕ) : Setoid (BddTangle R a b) where
  r X Y := Nonempty (HomotopyEquiv X.1 Y.1)
  iseqv := ⟨fun X => ⟨HomotopyEquiv.refl X.1⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- The bounded above complexes of tangles from `a` to `b` points up to homotopy equivalence. -/
def TangleClass (a b : ℕ) := Quotient (BddTangle.instSetoid R a b)

namespace TangleClass

variable {R} {a b c d : ℕ}

/-- The class of a complex. -/
def mk (K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ) (hK : boundedAbove K) :
    TangleClass R a b :=
  Quotient.mk _ ⟨K, hK⟩

/-- Classes agree exactly when the complexes are homotopy equivalent. -/
theorem mk_eq_mk {K L : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ} {hK : boundedAbove K}
    {hL : boundedAbove L} : mk K hK = mk L hL ↔ Nonempty (HomotopyEquiv K L) :=
  Quotient.eq

/-- Isomorphic complexes have one class. -/
theorem mk_congr {K L : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ} {hK : boundedAbove K}
    {hL : boundedAbove L} (h : Nonempty (K ≅ L)) : mk K hK = mk L hL :=
  mk_eq_mk.2 (h.map HomotopyEquiv.ofIso)

/-- Every class is that of a complex. -/
theorem exists_mk (x : TangleClass R a b) : ∃ K hK, mk K hK = x := by
  obtain ⟨⟨K, hK⟩⟩ := x
  exact ⟨K, hK, rfl⟩

/-- The product of two classes, the first on top. -/
def comp (x : TangleClass R b c) (y : TangleClass R a b) : TangleClass R a c :=
  Quotient.map₂ (fun X Y => ⟨stackComplex (Or.inl rfl) X.1 Y.1 X.2 Y.2,
      boundedAbove_stackComplex _ X.2 Y.2⟩)
    (fun X X' e Y Y' e' =>
      nonempty_homotopyEquiv_stackComplex (Or.inl rfl) X.2 Y.2 X'.2 Y'.2 e e') x y

/-- The class of a product. -/
theorem mk_comp_mk {K : CochainComplex (Mat_ (ShiftedDotted R (b + c))) ℤ}
    {L : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ} (hK : boundedAbove K)
    (hL : boundedAbove L) : (mk K hK).comp (mk L hL) =
      mk (stackComplex (Or.inl rfl) K L hK hL) (boundedAbove_stackComplex _ hK hL) :=
  rfl

/-- A crossingless tangle in degree `0`. -/
def diag (D : Diagram a b) : TangleClass R a b :=
  mk _ (boundedAbove_diagramComplex R _ (Smoothing.ofDiagram D))

/-- The identity tangle. -/
abbrev one (a : ℕ) : TangleClass R a a := diag (Diagram.id a)

/-- Products are associative. -/
theorem comp_assoc (x : TangleClass R c d) (y : TangleClass R b c) (z : TangleClass R a b) :
    (x.comp y).comp z = x.comp (y.comp z) := by
  obtain ⟨K, hK, rfl⟩ := exists_mk x
  obtain ⟨L, hL, rfl⟩ := exists_mk y
  obtain ⟨M, hM, rfl⟩ := exists_mk z
  exact mk_congr (nonempty_stackComplex_assoc (hc := Or.inl rfl) hK hL hM)

/-- The identity tangle is a unit on the left. -/
@[simp]
theorem one_comp (x : TangleClass R a b) : (one b).comp x = x := by
  obtain ⟨K, hK, rfl⟩ := exists_mk x
  exact mk_congr (nonempty_stackComplex_id_left (Or.inl rfl) K _ hK)

/-- The identity tangle is a unit on the right. -/
@[simp]
theorem comp_one (x : TangleClass R a b) : x.comp (one a) = x := by
  obtain ⟨K, hK, rfl⟩ := exists_mk x
  exact mk_congr (nonempty_stackComplex_id_right (Or.inl rfl) K hK _)

/-- A class moved by `r` in the homological and `t` in the quantum degree. -/
def shift (r t : ℤ) : TangleClass R a b → TangleClass R a b :=
  Quotient.map (fun X => ⟨shiftedComplex (shiftBy R (a + b) t) r (Or.inl rfl) X.1,
      boundedAbove_shiftedComplex _ _ _ X.2⟩)
    fun _ _ e => nonempty_homotopyEquiv_shiftedComplex _ r (Or.inl rfl) e

/-- The class of a moved complex. -/
theorem shift_mk (r t : ℤ) {K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ}
    (hK : boundedAbove K) : shift r t (mk K hK) =
      mk (shiftedComplex (shiftBy R (a + b) t) r (Or.inl rfl) K)
        (boundedAbove_shiftedComplex _ _ _ hK) :=
  rfl

/-- No move. -/
@[simp]
theorem shift_zero (x : TangleClass R a b) : shift 0 0 x = x := by
  obtain ⟨K, hK, rfl⟩ := exists_mk x
  exact mk_congr (nonempty_shiftedComplex_zero (a + b) (Or.inl rfl) K)

/-- **The product of two moved classes** is the product moved by the sums. -/
theorem shift_comp_shift (r t r' t' : ℤ) (x : TangleClass R b c) (y : TangleClass R a b) :
    (shift r t x).comp (shift r' t' y) = shift (r + r') (t + t') (x.comp y) := by
  obtain ⟨K, hK, rfl⟩ := exists_mk x
  obtain ⟨L, hL, rfl⟩ := exists_mk y
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  let s : Fin 2 → ℤ := ![t, t']
  let u : Fin 2 → ℤ := ![r, r']
  obtain ⟨e₁⟩ := nonempty_boundedAboveOperation_shift
    (fun i => shiftBy R (stackSizes a b c i) (s i)) (shiftBy R (a + c) (∑ i, s i))
    ((stackArcs a b c).shiftedDotOpShiftIso (isDrawable_stackArcs a b c) s)
    (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := c))
    (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := c)) hc u
    (stackFamily K L) (boundedAbove_stackFamily hK hL)
  rw [Fin.sum_univ_two s, Fin.sum_univ_two u] at e₁
  rw [shift_mk, shift_mk, mk_comp_mk, mk_comp_mk, shift_mk]
  refine mk_congr ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := hc) _ _ ?_ ≪≫ e₁⟩
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Iso.refl _
  | 1, _ => exact Iso.refl _

/-- Moves go out of the upper factor. -/
@[simp]
theorem shift_comp (r t : ℤ) (x : TangleClass R b c) (y : TangleClass R a b) :
    (shift r t x).comp y = shift r t (x.comp y) := by
  simpa using shift_comp_shift r t 0 0 x y

/-- Moves go out of the lower factor. -/
@[simp]
theorem comp_shift (r t : ℤ) (x : TangleClass R b c) (y : TangleClass R a b) :
    x.comp (shift r t y) = shift r t (x.comp y) := by
  simpa using shift_comp_shift 0 0 r t x y

/-- Moves add up. -/
@[simp]
theorem shift_shift (r t r' t' : ℤ) (x : TangleClass R a b) :
    shift r t (shift r' t' x) = shift (r + r') (t + t') x := by
  have h := shift_comp_shift r t r' t' (one b) x
  rw [shift_comp, one_comp, one_comp] at h
  exact h

/-- A moved class determines the class. -/
theorem shift_injective (r t : ℤ) :
    Function.Injective (shift r t : TangleClass R a b → TangleClass R a b) := fun x y h => by
  simpa using congrArg (shift (-r) (-t)) h

/-- **A complex of one summand is the moved identity tangle.** -/
theorem mk_oneSummand_id (r t : ℤ) :
    mk (oneSummand (ComplexShape.up ℤ) r
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id a)) t)) (boundedAbove_oneSummand r _) =
      shift r t (one (R := R) a) := by
  rw [one, diag, shift_mk]
  refine mk_congr ⟨(?_ : _ ≅ _).symm⟩
  refine shiftedComplexMapIso _ r (Or.inl rfl) (diagramIsoOneSummand _) ≪≫
    HomologicalComplex.isoOfSummandEquiv
      (fun p => Equiv.plift.trans ⟨fun h => ⟨by omega⟩, fun h => by
          have := h.down
          omega, fun _ => rfl, fun _ => rfl⟩)
      (fun p x => eqToIso (ShiftedDotted.eq_of_obj_eq rfl (zero_add t)))
      fun p q _ x y => ?_
  exact (congrArg (· ≫ _) ((shiftBy R _ t).map_zero _ _)).trans (zero_comp.trans comp_zero.symm)

/-- **A complex of one summand is a moved crossingless tangle.** -/
theorem mk_oneSummand (r t : ℤ) (D : Diagram a b) :
    mk (oneSummand (ComplexShape.up ℤ) r (ShiftedDotted.of R (Smoothing.ofDiagram D) t))
      (boundedAbove_oneSummand r _) = shift r t (diag D) := by
  obtain ⟨f⟩ := nonempty_stack_oneSummand (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) r 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id b)) t)
    (ShiftedDotted.of R (Smoothing.ofDiagram D) 0)
  obtain ⟨g⟩ := nonempty_stackObj_id (R := R) D t 0
  have h0 : diag D = mk (oneSummand (ComplexShape.up ℤ) 0
      (ShiftedDotted.of R (Smoothing.ofDiagram D) 0)) (boundedAbove_oneSummand 0 _) :=
    mk_congr ⟨diagramIsoOneSummand _⟩
  conv_rhs => rw [← one_comp (diag D), ← shift_comp, ← mk_oneSummand_id, h0, mk_comp_mk]
  exact mk_congr ⟨(f ≪≫ oneSummandMapIso (r + 0) g ≪≫
    (eqToIso (by rw [add_zero, add_zero]))).symm⟩

end TangleClass

end TopologicalFour
