/-
The second Stiefel–Whitney class of a topological manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare

/-!
# The second Stiefel–Whitney class of a topological manifold

The tangent bundle of a topological manifold `M` without boundary is its tangent microbundle
`M → M × M → M`, the diagonal followed by the first projection.  Its Stiefel–Whitney classes are
given by Thom's formula, with the cohomology of `M × M` modulo the complement of the diagonal in
the place of that of the Thom space.

## Main definitions

* `TopManifold.cupLeft φ`: the product `x ↦ φ ∪ x` with a cocycle on the cohomology of a pair.
* `TopManifold.IsDiagonalClass n M u`: `u` is a Thom class of the tangent microbundle.
* `TopManifold.IsSecondStiefelWhitneyClass n M w`: the class `w` is `w₂(M)`.
-/

open AlgebraicTopology

noncomputable section

namespace TopManifold

variable {X : Type} [TopologicalSpace X]

/-- The cup product `x ↦ φ ∪ x` with a cocycle `φ` of `X` on the cohomology of the pair `(X, S)`,
with coefficients in `ℤ/2`. -/
def cupLeft {p : ℕ} (φ : singularCocyclesB (ZMod 2) X (ZMod 2) p) (S : Set X) (n : ℕ) :
    relativeCohomology (ZMod 2) X (ZMod 2) S n →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) X (ZMod 2) S (p + n) :=
  Submodule.mapQ _ _ ((cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p n φ.1).restrict fun _ h =>
    ⟨cochainCupAux_mem_relativeCochains_right _ h.1 p (p + n) φ.1,
      cochainCup_mem_singularCocycles _ φ.2 h.2⟩) <| by
    rintro ⟨ψ, hψ⟩ h
    exact cochainCup_mem_relativeCoboundaries_right (LinearMap.mul (ZMod 2) (ZMod 2)) φ.2
      (show ψ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S n from h)

/-- The class `u` of `H^n(M × M, M × M ∖ Δ; ℤ/2)` is a **Thom class** of the tangent microbundle of
the `n`-manifold `M`: its restriction to each fibre `{x} × (M, M ∖ x)` is not zero. -/
def IsDiagonalClass (n : ℕ) (M : Type) [TopologicalSpace M]
    (u : relativeCohomology (ZMod 2) (M × M) (ZMod 2) (Set.diagonal M)ᶜ n) : Prop :=
  ∀ x : M, relativeCohomology.map (ZMod 2) (ZMod 2) (S := {x}ᶜ) (T := (Set.diagonal M)ᶜ) n
    ⟨fun y => (x, y), by fun_prop⟩ (fun _ h e => h (Eq.symm e)) u ≠ 0

/-- The class `w` of `H²(M; ℤ/2)` is the **second Stiefel–Whitney class** of the `n`-manifold `M`
without boundary, by Thom's formula `w₂ = Φ⁻¹ (Sq² (Φ 1))`: the Thom class `u = Φ 1` of the tangent
microbundle has the square `Sq² u = Φ w = p₁^* w ∪ u`. -/
def IsSecondStiefelWhitneyClass (n : ℕ) (M : Type) [TopologicalSpace M]
    (w : singularCohomologyB (ZMod 2) M (ZMod 2) 2) : Prop :=
  ∃ u, IsDiagonalClass n M u ∧ ∃ φ : singularCocyclesB (ZMod 2) M (ZMod 2) 2,
    Submodule.Quotient.mk φ = w ∧
      cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) 2 ⟨Prod.fst, continuous_fst⟩ φ) _ n u =
        steenrodSq 2 _ (Nat.add_comm n 2) u

end TopManifold

end
