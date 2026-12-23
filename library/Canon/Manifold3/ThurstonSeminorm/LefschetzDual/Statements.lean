/-
The two descriptions of the surfaces dual to a first cohomology class: statement.
-/
import Canon.Manifold3.ThurstonSeminorm.LefschetzDual

/-!
# Dual surfaces and the Thurston norm

* `ComparisonTheorems.ThurstonNorm.isFibreDualSurface_iff_and_thurstonNormOfHom_eq`: the fibres of circle
  maps inducing a class are the surfaces whose fundamental class is Poincaré–Lefschetz dual to it, so
  that both give the same norm.
-/

open Manifold3 TopManifold

namespace ComparisonTheorems.ThurstonNorm

/-- **Dual surfaces and the Thurston norm.**  Let `M` be a compact connected oriented 3-manifold,
possibly with boundary, and `φ ∈ H¹(M; ℤ)`.

* A subset `S` of `M` is a compact orientable surface which is the fibre, over a point near which the
  map is a product, of a map to the circle inducing `φ` if and only if it is a properly embedded
  surface whose fundamental class in `H₂(M, ∂M; ℤ)`, for a suitable orientation, is `φ ∩ [M, ∂M]`.
* The least complexity of the surfaces of the first kind, `Manifold3.thurstonNormOfHom φ`, is
  therefore that of the surfaces of the second kind, and it is finite.
* The empty surface is dual to `φ`, in either sense, exactly when `φ = 0`.

Catalogue: qt-thm-w-std-bridge-2-5-is-thurston-seminorm
Convention: `H¹(M; ℤ) = Hom(π₁(M), ℤ)` is written multiplicatively, so the class `0` is `1`.
First proved or stated (we believe): This library. -/
theorem isFibreDualSurface_iff_and_thurstonNormOfHom_eq {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifold 3 M)
    (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) (x₀ : M) (φ : IntegralFirstCohomology M x₀) :
    (∀ S : Set M, IsFibreDualSurface φ S ↔ IsHomologicalDualSurface μ φ S) ∧
      (∃ n : ℕ, thurstonNormOfHom φ = n ∧ homologicalNorm μ φ = n) ∧
      (IsFibreDualSurface φ ∅ ↔ φ = 1) ∧ (IsHomologicalDualSurface μ φ ∅ ↔ φ = 1) := sorry

end ComparisonTheorems.ThurstonNorm
