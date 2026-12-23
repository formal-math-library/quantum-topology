/-
The Kronecker pairing of a first cohomology class with the homology class of a loop.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One

/-!
# The Kronecker pairing with the class of a loop

* `AlgebraicTopology.singularCohomologyB.kronecker_homologyπ_eq_evalLoop`: the Kronecker pairing
  of a class of `H¹(X; A)` with the homology class of a cycle whose chain is the `1`-chain of a
  loop is the value of the class on the loop.
* `AlgebraicTopology.exists_kronecker_circle_eq`: for every element `c` of the coefficient
  module there is a class of `H¹(S¹; A)` whose Kronecker pairing with the homology class of the
  loop that runs once counterclockwise around the circle is `c`.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The Kronecker pairing of a class `ω` of `H¹(X; A)` with the homology class of a cycle `z`
whose chain is the `1`-chain `1 · γ` of a loop `γ` is the value of `ω` on `γ`. -/
theorem singularCohomologyB.kronecker_homologyπ_eq_evalLoop (ω : singularCohomologyB R X A 1)
    {x : X} (γ : Path x x)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
        singularSimplexChain R (SingularSimplex.ofPath γ)) :
    singularCohomologyB.kronecker R X A 1 ω
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) =
      singularCohomologyB.evalLoop R A γ ω := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq ω
  rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain,
    singularCohomologyB.evalLoop_mk]

/-- For every `c` in `A` the circle carries a class of `H¹(S¹; A)` whose value on the loop
that runs once counterclockwise is `c`; its Kronecker pairing with the homology class of this
loop, the class of the `1`-chain of the loop, is `c`. -/
theorem exists_kronecker_circle_eq (c : A) :
    ∃ (ω : singularCohomologyB R Circle A 1)
      (z : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).cycles 1),
      singularCohomologyB.evalLoop R A (Circle.loop 0 1) ω = c ∧
        ((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
          (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).iCycles 1).hom z =
            singularSimplexChain R (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
        singularCohomologyB.kronecker R Circle A 1 ω
            (((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
              (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).homologyπ 1).hom z) =
          c := by
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq ((singularCohomologyOneCircle R A).symm c)
  obtain ⟨z, hz, hk⟩ := singularCohomologyB.kronecker_mk_ofPath R φ (Circle.loop 0 1)
  have hc : (φ : singularCochain Circle A 1) (SingularSimplex.ofPath (Circle.loop 0 1)) = c := by
    rw [← singularCohomologyOneCircle_mk, hφ, LinearEquiv.apply_symm_apply]
  refine ⟨Submodule.Quotient.mk φ, z, ?_, hz, ?_⟩
  · rw [singularCohomologyB.evalLoop_mk, hc]
  · rw [hk, hc]

end AlgebraicTopology
