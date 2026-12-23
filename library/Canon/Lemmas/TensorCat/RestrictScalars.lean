/-
Restriction of scalars of a linear category, and the fusion property.
-/
import Canon.TensorCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Restriction of scalars of a linear category

A category that is linear over a commutative ring `S` is linear over every commutative ring
`R` with an algebra structure `R → S`: a scalar of `R` acts through its image in `S`. The
categorical structure does not change; what changes is the ring over which the morphism
spaces are modules.

* `CategoryTheory.Linear.restrictScalars`: the restricted linear structure.
* `TensorCat.not_isFusion_restrictScalars`: a monoidal category linear over a field `K`, in
  which distinct scalars of `K` are distinct endomorphisms of the unit object, is not a fusion
  category over a field `k` that does not map onto `K`: the endomorphisms of the unit object
  are more than the scalars of `k`.
* `TensorCat.not_isFusion_real_of_complex`: a fusion category over the complex numbers is not
  a fusion category over the real numbers.
-/

universe w w' v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Linear

/-- Restriction of scalars: a category linear over `S` is linear over `R` along the structure
map `R → S` of an algebra, a scalar of `R` acting as its image in `S`. -/
abbrev restrictScalars (R : Type w) (S : Type w') [CommSemiring R] [CommSemiring S]
    [Algebra R S] (C : Type u) [Category.{v} C] [Preadditive C] [Linear S C] : Linear R C where
  homModule X Y := Module.compHom (X ⟶ Y) (algebraMap R S)
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (algebraMap R S r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (algebraMap R S r) g

/-- With scalars restricted along `R → S`, a scalar of `R` is, as an endomorphism of an
object, its image in `S`. -/
theorem algebraMap_end_restrictScalars (R : Type w) (S : Type w') [CommSemiring R]
    [CommSemiring S] [Algebra R S] (C : Type u) [Category.{v} C] [Preadditive C] [Linear S C]
    (X : C) (r : R) :
    letI := restrictScalars R S C
    algebraMap R (End X) r = algebraMap S (End X) (algebraMap R S r) :=
  rfl

end CategoryTheory.Linear

namespace TensorCat

/-- A monoidal category linear over a field `K`, in which distinct scalars of `K` are distinct
endomorphisms of the unit object, is not a fusion category over a field `k` whose structure
map `k → K` is not surjective, for the linear structure restricted to `k`: a scalar of `K`
outside the image of `k` is an endomorphism of the unit object that is not a scalar of `k`. -/
theorem not_isFusion_restrictScalars (k : Type w) (K : Type w') [Field k] [Field K]
    [Algebra k K] (hkK : ¬ Function.Surjective (algebraMap k K)) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear K C] [MonoidalCategory C]
    (hinj : Function.Injective (algebraMap K (End (𝟙_ C)))) :
    letI := Linear.restrictScalars k K C
    ¬ IsFusion k C := by
  let _ := Linear.restrictScalars k K C
  intro h
  refine hkK fun c => ?_
  obtain ⟨r, hr⟩ := h.unit_end.2 (algebraMap K (End (𝟙_ C)) c)
  exact ⟨r, hinj ((Linear.algebraMap_end_restrictScalars k K C (𝟙_ C) r).symm.trans hr)⟩

/-- A fusion category over the complex numbers is not a fusion category over the real
numbers, for the linear structure restricted to the real numbers: the endomorphisms of its
unit object are the complex numbers, and the imaginary unit is not a real scalar. -/
theorem not_isFusion_real_of_complex (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] :
    letI := Linear.restrictScalars ℝ ℂ C
    ¬ IsFusion ℝ C := by
  refine not_isFusion_restrictScalars ℝ ℂ (fun h => ?_) C
    (IsFusion.unit_end (k := ℂ) (C := C)).1
  obtain ⟨r, hr⟩ := h Complex.I
  simpa using congrArg Complex.im hr

end TensorCat
