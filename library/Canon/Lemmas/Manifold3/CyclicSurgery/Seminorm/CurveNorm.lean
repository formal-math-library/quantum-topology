/-
The seminorm of a curve of characters on a lattice in the group.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurvePrimes
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Canon.Lemmas.Manifold3.CyclicSurgery.Seminorm.LeastNorm
import Canon.Lemmas.RingTheory.FibrePrime

/-!
# The seminorm of a curve of characters

The function field of a curve of `SL₂(ℂ)`-characters of a group `G` is a function field in one
variable, the traces of a homomorphism `ℤ² → G` form a trace function in it, and so the bound on
the distance of two vectors of least seminorm applies to them.

## Main results

* `AlgebraicSet.Curve.trdeg_functionField_le_one`,
  `AlgebraicSet.Curve.essFiniteType_functionField`: the function field of a curve.
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_curve`: the bound for a curve of characters.
-/

namespace Ideal

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] (P : Ideal R) [P.IsPrime]
  [Algebra.FiniteType k (R ⧸ P)]

/-- The residue field of a prime with finitely generated quotient is essentially of finite
type. -/
theorem essFiniteType_residueField_of_finiteType_quotient :
    Algebra.EssFiniteType k P.ResidueField :=
  have : Algebra.EssFiniteType (R ⧸ P) P.ResidueField :=
    Algebra.EssFiniteType.of_isLocalization P.ResidueField (nonZeroDivisors (R ⧸ P))
  Algebra.EssFiniteType.comp k (R ⧸ P) P.ResidueField

/-- The residue field of a prime whose quotient is finitely generated of dimension at most one
has transcendence degree at most one. -/
theorem trdeg_residueField_le_one [Ring.KrullDimLE 1 (R ⧸ P)] :
    Algebra.trdeg k P.ResidueField ≤ 1 := by
  have halg : Algebra.IsAlgebraic (R ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (R ⧸ P))
  have h := trdeg_add_eq k (R ⧸ P) (A := P.ResidueField)
  have h1 : Algebra.trdeg k (R ⧸ P) ≤ 1 := Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one k _
  rw [trdeg_eq_zero (R := R ⧸ P) (A := P.ResidueField), add_zero] at h
  exact h ▸ h1

end Ideal

namespace AlgebraicSet.Curve

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} {A : Subalgebra k (V → k)}

/-- The function field of a curve is finitely generated over the constants. -/
theorem essFiniteType_functionField (C : Curve A) : Algebra.EssFiniteType k C.functionField :=
  have := C.finiteType
  Ideal.essFiniteType_residueField_of_finiteType_quotient _

/-- The function field of a curve has transcendence degree at most one. -/
theorem trdeg_functionField_le_one (C : Curve A)
    (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y) :
    Algebra.trdeg k C.functionField ≤ 1 :=
  have := C.finiteType
  have := C.krullDimLE_one_quotient A hsep
  Ideal.trdeg_residueField_le_one _

/-- A rational function on a curve that is no constant is transcendental over the constants. -/
theorem transcendental_of_forall_ne_algebraMap (C : Curve A) {z : C.functionField}
    (h : ∀ c : k, z ≠ algebraMap k C.functionField c) : Transcendental k z := fun hz => by
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := IntermediateField.adjoin k {z})).2 ⟨z, IntermediateField.mem_adjoin_simple_self k z⟩
  exact h c (congrArg Subtype.val hc).symm

end AlgebraicSet.Curve

namespace Manifold3.CyclicSurgery

open AlgebraicSet CharacterVariety

variable {G : Type*} [Group G]

/-- The trace of the unit element is two on a curve of characters. -/
theorem curveTrace_one (C : Curve (characterCoordinateRing G)) : curveTrace C (1 : G) = 2 := by
  rw [curveTrace, ← map_ofNat (algebraMap (characterCoordinateRing G) C.functionField) 2]
  exact congrArg _ (Subtype.ext traceFunction_one_eq_two)

/-- The trace identity on a curve of characters. -/
theorem curveTrace_mul (C : Curve (characterCoordinateRing G)) (g h : G) :
    curveTrace C g * curveTrace C h = curveTrace C (g * h) + curveTrace C (g * h⁻¹) := by
  rw [curveTrace, curveTrace, curveTrace, curveTrace, ← map_mul, ← map_add]
  exact congrArg _ (Subtype.ext (traceFunction_mul_eq g h))

/-- **The distance bound of a curve of characters.**  Let `ι : ℤ² → G` be a homomorphism, `C` a
curve of characters with the trace of `ι v` constant for no `v ≠ 0`, and `a`, `b` primitive.
Suppose that at every place where the trace of `ι a` is regular all traces of the lattice are,
and that there `tr (ι a) ^ 2 - 4` divides every `tr (ι v) ^ 2 - 4`, and the same for `b`.  Then
the distance of `a` and `b` is at most one. -/
theorem slopeDistance_le_one_of_curve (C : Curve (characterCoordinateRing G))
    (ι : Multiplicative (ℤ × ℤ) →* G)
    (hne : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ z : ℂ,
      curveTrace C (ι (.ofAdd v)) ≠ algebraMap ℂ C.functionField z)
    {a b : ℤ × ℤ} (ha : IsCoprime a.1 a.2) (hb : IsCoprime b.1 b.2)
    (hdet : ∀ c, c = a ∨ c = b → ∀ x : Place ℂ C.functionField,
      curveTrace C (ι (.ofAdd c)) ∈ x.ring → ∀ v, curveTrace C (ι (.ofAdd v)) ∈ x.ring)
    (hdvd : ∀ c, c = a ∨ c = b → ∀ x : Place ℂ C.functionField,
      (∀ v, curveTrace C (ι (.ofAdd v)) ∈ x.ring) → ∀ v, ∃ q ∈ x.ring,
        q * (curveTrace C (ι (.ofAdd c)) ^ 2 - 4) = curveTrace C (ι (.ofAdd v)) ^ 2 - 4) :
    slopeDistance a b ≤ 1 := by
  have := C.essFiniteType_functionField
  have : CharZero C.functionField :=
    charZero_of_injective_algebraMap (algebraMap ℂ C.functionField).injective
  refine slopeDistance_le_one_of_dvd
    (C.trdeg_functionField_le_one characterCoordinateRing.eq_of_forall_apply_eq)
    (t := fun v => curveTrace C (ι (.ofAdd v))) ?_ (fun v w => ?_)
    (fun v hv => C.transcendental_of_forall_ne_algebraMap (hne v hv)) ha hb hdet hdvd
  · rw [ofAdd_zero, map_one, curveTrace_one]
  · simp only [curveTrace_mul, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

end Manifold3.CyclicSurgery
