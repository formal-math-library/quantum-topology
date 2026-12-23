/-
An even weakly periodic cohomology theory that is not periodic.
-/
import Canon.Models.FurtherNotions.PeriodicCohomology.Point
import Canon.Models.FurtherNotions.PeriodicCohomology.WeaklyPeriodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Cohomology twisted by the Möbius bundle

Let `R` be the ring of even continuous functions on the circle, that is of continuous functions on
the real projective line, and let `L` be the module of odd continuous functions, the sections of
the Möbius bundle.  Then `L ⊗ L = R`, and singular cohomology `∏ Hⁿ⁺²ᵏ(X; Lᵏ)` is an even
multiplicative theory with `A⁰(pt) = R` and `A²(pt) = L`.  It is weakly periodic.  It is not
periodic, as an odd function on the circle has a zero.
-/

open CategoryTheory Opposite TopPair

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

/-- The circle. -/
abbrev S : Type := Metric.sphere (0 : ℂ) 1

/-- The sign `(-1)ʲ`. -/
def parity (j : ℤ) : ℝ :=
  ((j.negOnePow : ℤ) : ℝ)

/-- The sign has square `1`. -/
theorem parity_mul_self (j : ℤ) : parity j * parity j = 1 := by
  rw [parity, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The sign of a sum is the product of the signs. -/
theorem parity_add (i j : ℤ) : parity (i + j) = parity i * parity j := by
  rw [parity, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  rfl

/-- The even or odd part of a function, according to the parity of `j`. -/
def parityPart (j : ℤ) : C(S, ℝ) →+ C(S, ℝ) where
  toFun f := ⟨fun z => (f z + parity j * f (-z)) / 2, by fun_prop⟩
  map_zero' := by
    ext z
    simp
  map_add' f g := by
    ext z
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk]
    ring

/-- The values of the even or odd part. -/
theorem parityPart_apply (j : ℤ) (f : C(S, ℝ)) (z : S) :
    parityPart j f z = (f z + parity j * f (-z)) / 2 :=
  rfl

/-- The even part is even, and the odd part is odd. -/
theorem parityPart_neg (j : ℤ) (f : C(S, ℝ)) (z : S) :
    parityPart j f (-z) = parity j * parityPart j f z := by
  rw [parityPart_apply, parityPart_apply, neg_neg]
  linear_combination (-(f (-z)) / 2) * parity_mul_self j

/-- An even function is its even part, and an odd function is its odd part. -/
theorem parityPart_eq_self {j : ℤ} {f : C(S, ℝ)} (h : ∀ z, f (-z) = parity j * f z) :
    parityPart j f = f := by
  ext z
  rw [parityPart_apply, h]
  linear_combination (f z / 2) * parity_mul_self j

/-- The splitting of the continuous functions on the circle into even and odd functions. -/
def mobius : RingWeights C(S, ℝ) where
  part := parityPart
  part_mul i j f g := by
    ext z
    rw [parityPart_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
      ContinuousMap.mul_apply, parityPart_neg, parityPart_apply j, parity_add]
    linear_combination (parity j * parityPart i f z * g (-z) / 2) * parity_mul_self i
  part_one := parityPart_eq_self fun z => by
    simp [parity]

/-- The constant function `1` is a sum of products of two odd functions. -/
theorem one_mem_closure_mobius : (1 : C(S, ℝ)) ∈ AddSubgroup.closure
    {a | ∃ r s, mobius.part (-1) r = r ∧ mobius.part 1 s = s ∧ r * s = a} := by
  let x : C(S, ℝ) := ⟨fun z => z.1.re, by fun_prop⟩
  let y : C(S, ℝ) := ⟨fun z => z.1.im, by fun_prop⟩
  have hx (j : ℤ) (hj : Odd j) : parityPart j x = x := parityPart_eq_self fun z => by
    simp [x, parity, Int.negOnePow_odd j hj]
  have hy (j : ℤ) (hj : Odd j) : parityPart j y = y := parityPart_eq_self fun z => by
    simp [y, parity, Int.negOnePow_odd j hj]
  have h : x * x + y * y = 1 := by
    ext z
    have hz : ‖z.1‖ = 1 := by simp
    have := Complex.sq_norm_sub_sq_re z.1
    simp only [x, y, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.one_apply]
    rw [hz] at this
    linarith
  rw [← h]
  exact add_mem
    (AddSubgroup.subset_closure ⟨x, x, hx (-1) (by decide), hx 1 (by decide), rfl⟩)
    (AddSubgroup.subset_closure ⟨y, y, hy (-1) (by decide), hy 1 (by decide), rfl⟩)

/-- The theory twisted by the Möbius bundle is weakly periodic. -/
theorem isWeaklyTwoPeriodic_mobius : mobius.theory.IsWeaklyTwoPeriodic :=
  mobius.isWeaklyTwoPeriodic one_mem_closure_mobius

/-- The theory twisted by the Möbius bundle is not periodic. -/
theorem not_isPeriodic_mobius : ¬mobius.theory.IsPeriodic := by
  rw [RingWeights.isPeriodic_iff]
  rintro ⟨f, g, hf, -, h⟩
  have hodd (z : S) : f (-z) = -f z := by
    have := parityPart_neg 1 f z
    rw [show parityPart 1 f = f from hf, parity, Int.negOnePow_one] at this
    simpa using this
  have : ConnectedSpace S := Subtype.connectedSpace (isConnected_sphere (by simp) 0 zero_le_one)
  obtain ⟨z, hz⟩ : ∃ z, f z = 0 := by
    let w : S := ⟨1, by simp⟩
    rcases le_total (f w) 0 with hw | hw
    · exact mem_range_of_exists_le_of_exists_ge f.continuous ⟨w, hw⟩
        ⟨-w, by rw [hodd]; exact neg_nonneg.2 hw⟩
    · exact mem_range_of_exists_le_of_exists_ge f.continuous
        ⟨-w, by rw [hodd]; exact neg_nonpos.2 hw⟩ ⟨w, hw⟩
  have h₁ := congrArg (fun k : C(S, ℝ) => k z) h
  simp [hz] at h₁

end ComplementaryLemmas.PeriodicCohomology
