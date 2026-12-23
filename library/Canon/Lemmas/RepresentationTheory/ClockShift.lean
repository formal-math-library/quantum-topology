/-
The clock and shift matrices as a projective unitary family.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Clock and shift

For `n ≥ 1` the matrices `S ^ a * C ^ b`, with `S` the cyclic shift and `C` the diagonal of the
`n`-th roots of unity, are unitary and multiply as `(a, b) (a', b') = ζ ^ (b * a') (a + a', b + b')`.

## Main results

* `Representation.clockShift n`: the unitaries, indexed by `(ℤ/n)²`.
* `Representation.clockShift_mul`: their multiplication.
* `Representation.clockShiftCocycle n`: the phases, a 2-cocycle.
* `Representation.clockShiftPhase_ne`: for `n ≥ 2` it is not symmetric.
* `Representation.clockShiftClass_ne_zero`: so its class is not zero.
-/

namespace Representation

open groupCohomology

variable (n : ℕ) [NeZero n]

/-- The matrix `S ^ a * C ^ b` of `(a, b)`. -/
noncomputable def clockShiftMatrix (g : Multiplicative (ZMod n × ZMod n)) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j =>
    if i = j + g.toAdd.1 then (ZMod.toCircle (g.toAdd.2 * j) : ℂ) else 0

/-- The phase of the product of two clock and shift matrices. -/
noncomputable def clockShiftPhase (g h : Multiplicative (ZMod n × ZMod n)) : Circle :=
  ZMod.toCircle (g.toAdd.2 * h.toAdd.1)

/-- Clock and shift matrices multiply up to the phases. -/
theorem clockShiftMatrix_mul (g h : Multiplicative (ZMod n × ZMod n)) :
    clockShiftMatrix n g * clockShiftMatrix n h =
      (clockShiftPhase n g h : ℂ) • clockShiftMatrix n (g * h) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + h.toAdd.1)]
  · simp only [clockShiftMatrix, clockShiftPhase, Matrix.of_apply, Matrix.smul_apply, toAdd_mul,
      Prod.fst_add, Prod.snd_add, if_true, smul_eq_mul]
    rw [show j + h.toAdd.1 + g.toAdd.1 = j + (g.toAdd.1 + h.toAdd.1) by abel]
    split_ifs with hi
    · rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · simp
  · intro k _ hk
    simp [clockShiftMatrix, hk]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- Clock and shift matrices are unitary. -/
theorem clockShiftMatrix_mem (g : Multiplicative (ZMod n × ZMod n)) :
    clockShiftMatrix n g ∈ unitary (Matrix (ZMod n) (ZMod n) ℂ) := by
  refine Matrix.mem_unitaryGroup_iff'.2 ?_
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + g.toAdd.1)]
  · simp only [clockShiftMatrix, Matrix.star_apply, Matrix.of_apply, if_true, Matrix.one_apply,
      add_left_inj]
    split_ifs with h
    · subst h
      rw [RCLike.star_def, Complex.conj_mul', Circle.norm_coe]
      simp
    · simp
  · intro k _ hk
    simp [clockShiftMatrix, Matrix.star_apply, hk]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The clock and shift unitaries. -/
noncomputable def clockShift (g : Multiplicative (ZMod n × ZMod n)) :
    unitary (Matrix (ZMod n) (ZMod n) ℂ) :=
  ⟨clockShiftMatrix n g, clockShiftMatrix_mem n g⟩

/-- Clock and shift unitaries multiply up to the phases. -/
theorem clockShift_mul (g h : Multiplicative (ZMod n × ZMod n)) :
    (clockShift n g : Matrix (ZMod n) (ZMod n) ℂ) * clockShift n h =
      (clockShiftPhase n g h : ℂ) • (clockShift n (g * h) : Matrix (ZMod n) (ZMod n) ℂ) :=
  clockShiftMatrix_mul n g h

/-- The phases of clock and shift as a 2-cocycle. -/
noncomputable def clockShiftCocycle :
    cocycles₂ (Rep.trivial ℤ (Multiplicative (ZMod n × ZMod n)) (Additive Circle)) :=
  ⟨fun p => Additive.ofMul (clockShiftPhase n p.1 p.2),
    (mem_cocycles₂_iff
      (A := Rep.trivial ℤ (Multiplicative (ZMod n × ZMod n)) (Additive Circle)) _).2 fun g h j => by
    show Additive.ofMul (clockShiftPhase n (g * h) j) + Additive.ofMul (clockShiftPhase n g h) =
      Additive.ofMul (clockShiftPhase n h j) + Additive.ofMul (clockShiftPhase n g (h * j))
    simp only [← ofMul_mul, clockShiftPhase, ← AddChar.map_add_eq_mul, toAdd_mul, Prod.fst_add,
      Prod.snd_add]
    congr 2
    ring⟩

/-- The shift and the clock: their phases in the two orders differ for `n ≥ 2`. -/
theorem clockShiftPhase_ne (hn : 2 ≤ n) :
    clockShiftPhase n (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) ≠
      clockShiftPhase n (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) := by
  simp only [clockShiftPhase, toAdd_ofAdd, mul_one, mul_zero]
  have : Fact (1 < n) := ⟨hn⟩
  exact fun h => one_ne_zero (ZMod.injective_toCircle h)

/-- The class of the phases is not zero for `n ≥ 2`. -/
theorem clockShiftClass_ne_zero (hn : 2 ≤ n) :
    H2π (Rep.trivial ℤ (Multiplicative (ZMod n × ZMod n)) (Additive Circle))
      (clockShiftCocycle n) ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff _).1 h
  refine clockShiftPhase_ne n hn (Additive.ofMul.injective ?_)
  show clockShiftCocycle n (_, _) = clockShiftCocycle n (_, _)
  rw [← congrFun hf (_, _), ← congrFun hf (_, _)]
  show f _ - f (_ * _) + f _ = f _ - f (_ * _) + f _
  rw [mul_comm (Multiplicative.ofAdd ((0 : ZMod n), (1 : ZMod n)))]
  abel

end Representation
