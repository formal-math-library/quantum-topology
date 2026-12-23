/-
The map of first homology modulo torsion dual to a map of first cohomology.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.AlexanderNorm

/-!
# Duality between first cohomology and first homology modulo torsion

For a space `X` the Kronecker pairing identifies `H¹(X; ℤ)` with the homomorphisms from
`H₁(X; ℤ) / torsion` to `ℤ`, when the latter group is finitely generated.  So a homomorphism
`g : H¹(Y; ℤ) → H¹(X; ℤ)` has a dual `g_* : H₁(X; ℤ) / torsion → H₁(Y; ℤ) / torsion`.

## Main definitions

* `Manifold3.IsDualHom g h`: `h` is the dual `g_*` of `g`.
-/

open AlgebraicTopology

namespace Manifold3

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The value of an integral class of degree one on a loop: its Kronecker pairing with the
homology class of the loop. -/
noncomputable def loopValue {x₀ : X} (α : singularCohomologyB ℤ X ℤ 1)
    (p : FundamentalGroup X x₀) : ℤ :=
  singularCohomologyB.kronecker ℤ X ℤ 1 α
    (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x₀
      (Additive.ofMul p))

/-- The homomorphism `h : H₁(X; ℤ)/torsion → H₁(Y; ℤ)/torsion` is the **dual** `g_*` of the
homomorphism `g : H¹(Y; ℤ) → H¹(X; ℤ)`: for every class `α` of `Y` and all loops `p` in `X` and
`q` in `Y` such that `h` sends the class of `p` to that of `q`, the value of `g α` on `p` is the
value of `α` on `q`.

See more: ohtsuki-problems-invariants p.142
See more: standard textbooks
Convention: `H₁` modulo torsion is that of the fundamental group at the base points, classes being evaluated on loops by the Kronecker pairing; `X` and `Y` are any spaces, the case of use being closed connected manifolds, where `g` determines `h`. -/
def IsDualHom {x₀ : X} {y₀ : Y}
    (g : singularCohomologyB ℤ Y ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1)
    (h : FreeFirstHomology X x₀ →+ FreeFirstHomology Y y₀) : Prop :=
  ∀ (α : singularCohomologyB ℤ Y ℤ 1) (p : FundamentalGroup X x₀) (q : FundamentalGroup Y y₀),
    h (freeClass (Additive.ofMul (Abelianization.of p))) =
        freeClass (Additive.ofMul (Abelianization.of q)) →
      loopValue (g α) p = loopValue α q

end Manifold3
