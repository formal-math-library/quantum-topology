import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold3.RealClass

/-!
# The real class of an integral class in singular cohomology

## Main result

* `Manifold3.exists_realClass_eq`: `Manifold3.realClass` is the map from `H¹(X; ℤ)` to `H¹(X; ℝ)`
  that reads the values of an integral singular cocycle as real numbers.
-/

open AlgebraicTopology

namespace Manifold3

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- The image in `H¹(X; ℝ)` of a class in `H¹(X; ℤ)`. Under the isomorphisms of singular cohomology
with the homomorphisms from the fundamental group, the map `ι` from `H¹(X; ℤ)` to `H¹(X; ℝ)` that
reads the values of cocycles as real numbers is `Manifold3.realClass`. -/
theorem exists_realClass_eq (x₀ : X) :
    ∃ ι : singularCohomologyB ℤ X ℤ 1 →+ singularCohomologyB ℝ X ℝ 1,
      (∀ (φ : singularCocyclesB ℤ X ℤ 1) (ψ : singularCocyclesB ℝ X ℝ 1),
        (∀ s, ψ.1 s = φ.1 s) → ι (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ) ∧
      ∀ c, singularCohomologyOneEquivHom ℝ X ℝ x₀ (ι c) = realClass
        (AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ X ℤ x₀ c)) := by
  let e := singularCohomologyOneEquivHom ℝ X ℝ x₀
  refine ⟨AddMonoidHom.mk' (fun c ↦ e.symm (realClass
    (AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ X ℤ x₀ c))))
      fun c d ↦ e.injective (AddMonoidHom.ext fun g ↦ ?_), fun φ ψ h ↦ e.injective
        (AddMonoidHom.ext fun g ↦ ?_), fun c ↦ e.apply_symm_apply _⟩
  · simp [e, realClass]
  · obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.toMul)
    obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g :=
      congrArg (fun p ↦ Additive.ofMul (FundamentalGroup.fromPath p)) hγ
    exact (DFunLike.congr_fun (e.apply_symm_apply _) _).trans (h _).symm

end Manifold3
