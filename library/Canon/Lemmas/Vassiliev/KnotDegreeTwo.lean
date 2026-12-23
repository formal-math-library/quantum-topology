/-
Vassiliev invariants of knots in the orders one and two.
-/
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.TrefoilUnfolding
import Canon.Lemmas.Vassiliev.OrderZero
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.Order

/-!
# Knot invariants of order one and two

Two consequences of the symbol map `Vassiliev.symbolMap` for knots in `ℝ³`.

* `Vassiliev.exists_eq_const_of_mem_invariantsOfOrderLE_one`: a Vassiliev invariant of order at
  most one is constant. Its symbol in order one is an unframed weight system, hence zero, since the
  chord diagram with one chord has an isolated chord; so the invariant has order zero.
* `Vassiliev.isVassilievOfOrderLE_zero_of_one`: the same for values in an abelian group, in the
  form that an invariant of order at most one has order at most zero.
* `Vassiliev.exists_mem_invariantsOfOrderLE_two_sub_eq_one`: over a commutative ring that contains
  the rational numbers there is an invariant of order at most two whose values on the left-handed
  trefoil and on the unknot differ by one. Its symbol is the unframed weight system that is one on
  the diagram of two crossing chords.
* `Vassiliev.invariantsOfOrderLE_one_lt_two`: hence, if the ring is not zero, the invariants of
  order at most one form a proper submodule of the invariants of order at most two.
-/

open scoped Manifold

namespace Vassiliev

open Knot

variable {R : Type*} [CommRing R]

/-- A Vassiliev invariant of knots in `ℝ³` of order at most one is constant. -/
theorem exists_eq_const_of_mem_invariantsOfOrderLE_one
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : v ∈ invariantsOfOrderLE R 1 1) : ∃ c : R, v = fun _ => c := by
  have key : ∀ D ∈ ChordDiagram.OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  have h0 : symbolMap (R := R) 1 ⟨v, hv⟩ = 0 := by
    apply Subtype.ext
    funext D
    exact (symbolMap (R := R) 1 ⟨v, hv⟩).2.2 D
      (key D.1 (ChordDiagram.OnCircles.mem_ofOrder.2 D.2))
  have hker : (⟨v, hv⟩ : ↥(invariantsOfOrderLE R 1 1)) ∈ LinearMap.ker (symbolMap (R := R) 1) :=
    LinearMap.mem_ker.2 h0
  rw [ker_symbolMap 0] at hker
  have hv0 : Link.IsVassilievOfOrderLE 0 v := hker
  exact ⟨v (unlink 1), funext fun K => hv0.apply_eq_unlink_of_zero K⟩

/-- A Vassiliev invariant of knots in `ℝ³` of order at most one with values in an abelian group
has order at most zero: its symbol in order one vanishes, since the chord diagram with one chord
has an isolated chord. -/
theorem isVassilievOfOrderLE_zero_of_one {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE 1 v) : Link.IsVassilievOfOrderLE 0 v := by
  have key : ∀ D ∈ ChordDiagram.OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  exact isVassilievOfOrderLE_of_braidSymbol_eq_zero hv (funext fun D =>
    braidSymbol_eq_zero_of_hasIsolatedChord hv D
      (key D.1 (ChordDiagram.OnCircles.mem_ofOrder.2 D.2)))

variable (R) in
/-- Over a commutative ring that contains the rational numbers there is a Vassiliev invariant of
knots in `ℝ³` of order at most two whose value on the left-handed trefoil exceeds its value on the
unknot by one. -/
theorem exists_mem_invariantsOfOrderLE_two_sub_eq_one [Algebra ℚ R] :
    ∃ v ∈ invariantsOfOrderLE R 1 2, v leftTrefoil - v unknot = 1 := by
  obtain ⟨v, hv⟩ := surjective_symbolMap (R := R) 2
    ⟨_, ChordDiagram.crossIndicator_mem_unframedWeightSystem R⟩
  refine ⟨v.1, v.2, ?_⟩
  have hX : (ChordDiagram.OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by
    decide
  have hr := isSymbol_symbolMap v ⟨_, hX⟩
  rw [hv] at hr
  have h := apply_leftTrefoil_sub_apply_unknot v.1 v.2.1 (by decide) hr
  rw [h]
  show (if (ChordDiagram.OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)) =
    ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : R) else 0) = 1
  exact if_pos rfl

variable (R) in
/-- Over a nonzero commutative ring that contains the rational numbers, the Vassiliev invariants
of knots in `ℝ³` of order at most one form a proper submodule of those of order at most two. -/
theorem invariantsOfOrderLE_one_lt_two [Algebra ℚ R] [Nontrivial R] :
    invariantsOfOrderLE R 1 1 < invariantsOfOrderLE R 1 2 := by
  refine lt_of_le_of_ne (fun v hv => ⟨hv.1, fun k K T hk hT => hv.2 k K T (by omega) hT⟩) ?_
  intro h
  obtain ⟨v, hv, hd⟩ := exists_mem_invariantsOfOrderLE_two_sub_eq_one R
  rw [← h] at hv
  obtain ⟨c, rfl⟩ := exists_eq_const_of_mem_invariantsOfOrderLE_one hv
  simp at hd

end Vassiliev
