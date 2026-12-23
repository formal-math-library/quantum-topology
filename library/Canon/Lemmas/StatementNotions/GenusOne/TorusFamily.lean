import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder

/-!
# Families of points of a torus

A point `τ` of a torus with characters `Λ` and a homomorphism `a` from `Λ` to a group `X` give the
coset of `τ` by the image of the torus with characters `X`.  Here this coset is one map: from the
functions on the first torus to the functions on the second one, with coefficients in any algebra.

## Main definitions

* `StatementNotions.GenusOne.torusFamily`: the points of a coset, as one map.
-/

noncomputable section

open AddMonoidAlgebra AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable (H : Type*) [CommRing H] [Algebra ℂ H] {Λ : Type} {X : Type*} [AddCommGroup Λ]
  [AddCommGroup X]

/-- The points of a coset in a torus, as one map. -/
def torusFamily (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (a : Λ →+ X) :
    AddMonoidAlgebra ℂ Λ →ₐ[ℂ] AddMonoidAlgebra H X :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra H X) Λ
    { toFun x := single (a x.toAdd) (algebraMap ℂ H (characterValue x.toAdd τ))
      map_one' := by
        change single (a 0) (algebraMap ℂ H (τ.hom 1)) = 1
        rw [map_zero, map_one, map_one, one_def]
      map_mul' x y := by
        rw [single_mul_single, ← map_mul, ← map_add]
        congr 2
        change τ.hom (single (x.toAdd + y.toAdd) 1) = _
        rw [← one_mul (1 : ℂ), ← single_mul_single, map_mul]
        rfl }

theorem torusFamily_single (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (a : Λ →+ X) (x : Λ) :
    torusFamily H τ a (single x 1) = single (a x) (algebraMap ℂ H (characterValue x τ)) := by
  simp [torusFamily]

end StatementNotions.GenusOne

end
