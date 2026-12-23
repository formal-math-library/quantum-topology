/-
The real class of an integral class, the integral lattice and the Kronecker pairing.
-/
import Canon.Manifold3.RealCoefficients
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Integral classes in real first cohomology and homology, and their pairing

For a path-connected space `X` with base point `x₀` one has `H¹(X; A) = Hom(π₁(X, x₀), A)` for
every abelian group `A`, and `H₁(X; ℤ)` is the abelianisation of `π₁(X, x₀)`, so that
`H₁(X; ℝ) = ℝ ⊗ π₁(X, x₀)ᵃᵇ`.  The Thurston norm is defined on classes
`φ : FundamentalGroup X x₀ →* Multiplicative ℤ`; this file gives the maps of these classes and of
the loops into `H¹(X; ℝ)` and `H₁(X; ℝ)`, and the pairing of these two spaces.

## Main definitions

* `Manifold3.realClass φ`: the image in `H¹(X; ℝ)` of the integral class `φ`.
* `Manifold3.integralLattice X x₀`: the image of `H₁(X; ℤ)` in `H₁(X; ℝ)`.
* `Manifold3.kroneckerPairing`: the pairing `⟨v, β⟩` of `H¹(X; ℝ)` with `H₁(X; ℝ)`.
-/

open scoped TensorProduct

namespace Manifold3

universe u

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The image in `H¹(X; ℝ)` of an integral class `φ ∈ H¹(X; ℤ) = Hom(π₁(X, x₀), ℤ)`: the same
homomorphism, read with values in `ℝ`.

See more: kitayama-survey-thurston-norm p.5
Convention: integral classes are homomorphisms into `Multiplicative ℤ`, so that their sum is the pointwise product. -/
noncomputable def realClass (φ : FundamentalGroup X x₀ →* Multiplicative ℤ) : RealFirstCohomology X x₀ :=
  (Int.castAddHom ℝ).comp (MonoidHom.toAdditiveLeft φ)

/-- The lattice in `H₁(X; ℝ)` formed by the image of `H₁(X; ℤ)`: the classes `1 ⊗ c` with `c` an
integral class.

See more: kitayama-survey-thurston-norm p.6 -/
noncomputable def integralLattice (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Set (RealFirstHomology X x₀) :=
  Set.range fun c : Additive (Abelianization (FundamentalGroup X x₀)) => (1 : ℝ) ⊗ₜ[ℤ] c

/-- The map `H₁(X; ℤ) → ℝ` given by a real cohomology class. -/
noncomputable def abelianEval (v : RealFirstCohomology X x₀) :
    Additive (Abelianization (FundamentalGroup X x₀)) →+ ℝ :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))

/-- The **Kronecker pairing** `⟨v, β⟩` of `H¹(X; ℝ)` with `H₁(X; ℝ)`: it is bilinear, and its
value on the class of a loop is the value of `v` on that loop.

See more: kitayama-survey-thurston-norm p.6 -/
noncomputable def kroneckerPairing :
    RealFirstCohomology X x₀ →ₗ[ℝ] RealFirstHomology X x₀ →ₗ[ℝ] ℝ where
  toFun v := (abelianEval v).toIntLinearMap.liftBaseChange ℝ
  map_add' v w := by
    ext c
    obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
      QuotientGroup.mk_surjective c.toMul
    simp [abelianEval]
  map_smul' r v := by
    ext c
    obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
      QuotientGroup.mk_surjective c.toMul
    simp [abelianEval]

end Manifold3
