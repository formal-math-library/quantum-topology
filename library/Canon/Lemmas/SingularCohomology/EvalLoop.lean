/-
The value of a first cohomology class on a loop, in terms of the fundamental group.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.SingularCohomology.One

/-!
# Values of first cohomology classes on loops

For a path-connected space `X`, the first singular cohomology `H^1(X; A)` is the module of
homomorphisms from the fundamental group at a base point `x₀` to `A`
(`AlgebraicTopology.singularCohomologyOneEquivHom`).  This file reads the value
`AlgebraicTopology.singularCohomologyB.evalLoop` of a class on a loop based anywhere through
this identification.

* `AlgebraicTopology.singularCohomologyB.evalLoop_eq_equivHom`: the value of a class on a loop
  `δ` is the value of its homomorphism on the class of `δ` carried to the base point along any
  path.
* `AlgebraicTopology.singularCohomologyB.evalLoop_equivHom_symm`: the class of a homomorphism
  `f` takes on `δ` the value of `f` on the carried class.
* `AlgebraicTopology.singularCohomologyB.evalLoop_map`: the value of a pulled-back class on a
  loop is the value of the class on the image loop.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The value of a pulled-back class on a loop is the value of the class on the image loop. -/
theorem singularCohomologyB.evalLoop_map (f : C(X, Y)) {x : X} (γ : Path x x)
    (c : singularCohomologyB R Y A 1) :
    singularCohomologyB.evalLoop R A γ (singularCohomologyB.map R A 1 f c) =
      singularCohomologyB.evalLoop R A (γ.map f.continuous) c := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  change singularCochainMap R A 1 f (φ : singularCochain Y A 1) (SingularSimplex.ofPath γ) =
    (φ : singularCochain Y A 1) (SingularSimplex.ofPath (γ.map f.continuous))
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]

/-- **The value of a class on a loop through the fundamental group.**  For a path-connected
space, the value of a first cohomology class on a loop `δ` based at `x` is the value of the
homomorphism of the class, at the base point `x₀`, on the class of `δ` carried to `x₀` along
any path `p` from `x` to `x₀`. -/
theorem singularCohomologyB.evalLoop_eq_equivHom [PathConnectedSpace X] (x₀ : X)
    (c : singularCohomologyB R X A 1) {x : X} (δ : Path x x) (p : Path x x₀) :
    singularCohomologyB.evalLoop R A δ c =
      singularCohomologyOneEquivHom R X A x₀ c
        (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
    have h : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocyclesSubmodule R X A :=
      singularCocycles_one_eq R X A ▸ φ.2
    exact h
  change (φ : singularCochain X A 1) (SingularSimplex.ofPath δ) =
    singularCohomologyOneEquivHom R X A x₀ (Submodule.Quotient.mk φ)
      (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (p.symm.trans (δ.trans p)))))
  rw [singularCohomologyOneEquivHom_mk, SingularCochain.map_ofPath_trans hφ,
    SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ]
  abel

/-- The class of a homomorphism `f` of the fundamental group at `x₀` takes on a loop `δ` the
value of `f` on the class of `δ` carried to `x₀` along any path. -/
theorem singularCohomologyB.evalLoop_equivHom_symm [PathConnectedSpace X] (x₀ : X)
    (f : Additive (FundamentalGroup X x₀) →+ A) {x : X} (δ : Path x x) (p : Path x x₀) :
    singularCohomologyB.evalLoop R A δ ((singularCohomologyOneEquivHom R X A x₀).symm f) =
      f (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))) := by
  rw [singularCohomologyB.evalLoop_eq_equivHom x₀ _ δ p, LinearEquiv.apply_symm_apply]

end AlgebraicTopology
