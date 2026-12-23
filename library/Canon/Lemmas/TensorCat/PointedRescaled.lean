import Canon.Lemmas.TensorCat.Pointed

/-!
# Rescaled left duals in the pointed category of a bicharacter

In the pointed category of a bicharacter on `G` the object of degree `-g` is a right dual of the
object of degree `g` through the pairing with coevaluation and evaluation of scalar `1`.  It is
also a left dual of it, and a left dual pairing may be rescaled by any unit: coevaluation `t`,
evaluation `t⁻¹`.  When the units `t g` depend on `g`, loops that run through the left dual
pairings pick up the factor `t g / t (-g)`, which loops through the right dual pairings do not
see; on `ℤ/3` over `ℤ/7` the character `t g = 2 ^ g` gives the factor `4` in degree `1`.
-/

universe v u

namespace TensorCat.Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The object of degree `-g` paired with the object `x` of degree `g` as a left dual of `x`,
the pairing rescaled by the unit `t g`: the coevaluation `𝟙 ⟶ (-g) ⊗ g` has the scalar `t g` and
the evaluation `g ⊗ (-g) ⟶ 𝟙` the scalar `(t g)⁻¹`. -/
@[instance_reducible]
def rescaledPairing (t : G → Rˣ) (x : Pointed b) : ExactPairing (⟨-x.deg⟩ : Pointed b) x where
  coevaluation' := ofScalar (t x.deg) (by simp)
  evaluation' := ofScalar ↑(t x.deg)⁻¹ (by simp)
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- The left dual of `x` given by the pairing rescaled by the units `t`. -/
@[instance_reducible]
def hasLeftDualRescaled (t : G → Rˣ) (x : Pointed b) : HasLeftDual x where
  leftDual := ⟨-x.deg⟩
  exact := rescaledPairing t x

/-- The left duals of the pointed category of `ℤ/3` over `ℤ/7` given by the pairings rescaled
by the character `g ↦ 2 ^ g`. Not an instance: tests that compare loops through left duals with
loops through right duals make it a local one. -/
@[instance_reducible]
def hasLeftDualThree (x : Pointed bicharThree) : HasLeftDual x :=
  hasLeftDualRescaled (fun g => cubeRootSeven ^ g.val) x

attribute [local instance] hasLeftDualThree in
/-- The coevaluation of the rescaled left dual pairing of the object of degree `g` has the
scalar `2 ^ g`. -/
theorem scalar_coevaluation_hasLeftDualThree (x : Pointed bicharThree) :
    scalar (η_ (ᘁx) x) = ((cubeRootSeven ^ x.deg.val : (ZMod 7)ˣ) : ZMod 7) := rfl

attribute [local instance] hasLeftDualThree in
/-- The evaluation of the rescaled left dual pairing of the object of degree `g` has the
scalar `2 ^ (-g)`. -/
theorem scalar_evaluation_hasLeftDualThree (x : Pointed bicharThree) :
    scalar (ε_ (ᘁx) x) = (((cubeRootSeven ^ x.deg.val)⁻¹ : (ZMod 7)ˣ) : ZMod 7) := rfl

end TensorCat.Pointed
