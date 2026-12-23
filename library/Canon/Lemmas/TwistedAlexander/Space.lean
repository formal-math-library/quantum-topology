/-
The twisted Alexander polynomials of a space in terms of those of its fundamental group.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.LiftedResolution
import Canon.Lemmas.TwistedAlexander.LiftedAspherical
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Twisted Alexander polynomials of a space and of its fundamental group

Let `N` be a space with base point `x₀`, `φ : π₁(N, x₀) → ℤ` a homomorphism and `α` a
representation of `π₁(N, x₀)`.

* In the degrees `0` and `1` the module `TwistedAlexanderB.module φ α i` is the homology of the
  group `π₁(N, x₀)` with coefficients in `coefficientRep φ α`
  (`TwistedAlexanderB.moduleLinearEquivGroupModule`), so the twisted Alexander polynomials of
  `(N, φ, α)` are those of its fundamental group
  (`TwistedAlexanderB.isModuleOrder_iff_isGroupPolynomial`).
* If `N` is covered by a contractible space, the same holds in every degree
  (`TwistedAlexanderB.isModuleOrder_iff_isGroupPolynomial_of_isCoveringMap`).
-/

open scoped LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

variable {N : Type} [TopologicalSpace N] {x₀ : N} {R V : Type} [CommRing R] [AddCommGroup V]
  [Module R V] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
  (α : Representation R (FundamentalGroup N x₀) V)

/-- In the degrees `0` and `1` the twisted Alexander module of a pointed space is the homology
of its fundamental group with the same coefficients. -/
noncomputable def moduleLinearEquivGroupModule (i : ℕ) (hi : i ≤ 1) :
    TwistedAlexanderB.module φ α i ≃ₗ[R[T;T⁻¹]] groupModule φ α i :=
  (AlgebraicTopology.groupHomologyIsoUniversalCoverHomology R[T;T⁻¹]
    (Rep.of (coefficientRep φ α)) i hi).symm.toLinearEquiv

/-- In the degrees `0` and `1` the twisted Alexander polynomials of a pointed space are those of
its fundamental group. -/
theorem isModuleOrder_iff_isGroupPolynomial {i : ℕ} (hi : i ≤ 1)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ α i Δ ↔ IsGroupPolynomial φ α i Δ :=
  ⟨fun h => Module.IsOrderB.map_linearEquiv (moduleLinearEquivGroupModule φ α i hi) h,
    fun h => Module.IsOrderB.map_linearEquiv (moduleLinearEquivGroupModule φ α i hi).symm h⟩

/-- If `N` is covered by a contractible space, its twisted Alexander module of every degree is
the homology of its fundamental group with the same coefficients. -/
noncomputable def moduleLinearEquivGroupModuleOfIsCoveringMap {E : Type} [TopologicalSpace E]
    {p : E → N} (cov : IsCoveringMap p) [ContractibleSpace E] (e₀ : E) (he : p e₀ = x₀) (i : ℕ) :
    TwistedAlexanderB.module φ α i ≃ₗ[R[T;T⁻¹]] groupModule φ α i :=
  (AlgebraicTopology.groupHomologyIsoUniversalCoverHomologyOfContractible cov e₀ he R[T;T⁻¹]
    (Rep.of (coefficientRep φ α)) i).symm.toLinearEquiv

/-- If `N` is covered by a contractible space, its twisted Alexander polynomials of every degree
are those of its fundamental group. -/
theorem isModuleOrder_iff_isGroupPolynomial_of_isCoveringMap {E : Type}
    [TopologicalSpace E] {p : E → N} (cov : IsCoveringMap p) [ContractibleSpace E] (e₀ : E)
    (he : p e₀ = x₀) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ α i Δ ↔ IsGroupPolynomial φ α i Δ :=
  ⟨fun h => Module.IsOrderB.map_linearEquiv
      (moduleLinearEquivGroupModuleOfIsCoveringMap φ α cov e₀ he i) h,
    fun h => Module.IsOrderB.map_linearEquiv
      (moduleLinearEquivGroupModuleOfIsCoveringMap φ α cov e₀ he i).symm h⟩

end TwistedAlexanderB
