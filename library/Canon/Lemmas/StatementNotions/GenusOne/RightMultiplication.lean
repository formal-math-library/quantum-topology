/-
Right multiplication on the moduli algebra modulo the moment ideal.
-/
import Canon.ChainFactorization.HamiltonianReduction

/-!
# Right multiplication modulo the moment ideal

Let `A` be the moduli algebra and `I` its moment ideal.  The quantised character variety acts on
`A / I` by right multiplication, which reverses products.  So a commutative ring that maps to the
quantised character variety acts on `A / I`.

## Main definitions

* `StatementNotions.GenusOne.mulRightHom`: the action of a commutative ring.
* `StatementNotions.GenusOne.invariantClass`: invariants of `A` in the quantised character variety.
-/

open ChainFactorization QuantumGroup
open ChainFactorization.quantumCharacterVariety (mulRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ} {R : Type*} [CommRing R]

theorem mulRight_mk (y : quantumCharacterVariety D g) (a : moduliAlgebra D g) :
    mulRight y (Submodule.Quotient.mk a) = a • y.1 := rfl

/-- Right multiplication reverses products. -/
theorem mulRight_mul (x y : quantumCharacterVariety D g) :
    mulRight (x * y) = mulRight y ∘ₗ mulRight x := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact (map_smul (mulRight y) a x.1).symm

/-- Right multiplication with the values of a homomorphism from a commutative ring. -/
def mulRightHom (c : R →+* quantumCharacterVariety D g) :
    R →+* Module.End (moduliAlgebra D g) (moduliAlgebra D g ⧸ momentIdeal D g) where
  toFun r := mulRight (c r)
  map_one' := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [map_one, mulRight_mk]
    exact congrArg Submodule.Quotient.mk (mul_one a)
  map_mul' r s := by rw [mul_comm, map_mul, mulRight_mul]; rfl
  map_zero' := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [map_zero, mulRight_mk]
    exact smul_zero a
  map_add' r s := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [map_add, mulRight_mk]
    exact smul_add a _ _

/-- Invariants of the moduli algebra in the quantised character variety. -/
def invariantClass [Algebra ℂ R] (c : R →ₐ[ℂ] moduliAlgebra D g)
    (hc : ∀ f h, (moduliAlgebra.action D g).act h (c f) = Coalgebra.counit (R := ℂ) h • c f) :
    R →ₐ[ℂ] quantumCharacterVariety D g :=
  AlgHom.ofLinearMap
    { toFun f := ⟨Submodule.Quotient.mk (c f), mk_mem_invariantsModulo_iff.2 fun h => by
        rw [hc, sub_self]
        exact zero_mem _⟩
      map_add' f f' := Subtype.ext (congrArg Submodule.Quotient.mk (map_add c f f'))
      map_smul' r f := Subtype.ext (congrArg Submodule.Quotient.mk (map_smul c r f)) }
    (Subtype.ext (congrArg Submodule.Quotient.mk (map_one c)))
    fun f f' => Subtype.ext (congrArg Submodule.Quotient.mk (map_mul c f f'))

end StatementNotions.GenusOne

end
