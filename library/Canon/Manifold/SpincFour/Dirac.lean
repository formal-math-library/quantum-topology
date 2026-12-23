/-
The Dirac operator of a spin-c structure on a four-manifold.
-/
import Canon.Manifold.SpincFour.Connection

/-!
# The Dirac operator on positive spinors

For a spin-c structure with a unitary connection `A` on its determinant line, the Dirac operator
`D_A : Γ(S⁺) → Γ(S⁻)` is `ψ ↦ ∑ γ(b k) ∇_{b k} ψ` for an orthonormal basis `b`, with `∇` the
spin connection of `A`.

## Main definition

* `Manifold.SpincStructureFour.DeterminantConnection.IsDiracOperator A D`: `D` is `D_A`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The complex linear map `D` from smooth positive to smooth negative spinors is the **chiral
Dirac operator** `D⁺` of the connection `A`: at every point `x`, in every frame `i` there, for every
orthonormal basis `b` of the tangent space and the matrices `ωp` of the spin connection on `S⁺`,
its value on `ψ` is `∑ k, γ(b k) (dψ (b k) + ωp (b k) ψ)`.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Lin, A Morse-Bott approach to monopole Floer homology and the Triangulation
conjecture, arXiv:1404.4561, Chapter 1, Section 1: the Dirac operator from positive to negative
spinors; Salamon, Spin Geometry and Seiberg-Witten Invariants; Moore, Lecture Notes on
Seiberg-Witten Invariants, 2.6)
Convention: only the chiral half `D⁺ : Γ(S⁺) → Γ(S⁻)` of `c ∘ ∇` on `S⁺ ⊕ S⁻` is meant, the operator whose index is taken in dimension four; a relation, with unique existence asserted where it is used; unnormalised, so on flat space it is `∑ γ(e k) ∂ k`. -/
def IsDiracOperator (A : DeterminantConnection S)
    (D : S.plusSections →ₗ[ℂ] S.minusSections) : Prop :=
  ∀ (ψ : S.plusSections) (i : S.Index) (x : M), x ∈ S.baseSet i →
    ∀ ωp ωm, A.IsSpinConnectionAt i x ωp ωm →
      ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
        (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) →
          S.minusCoord i (D ψ).1 x =
            ∑ k, S.clifford i x (b k) *ᵥ
              ((show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x (b k)) +
                ωp (b k) *ᵥ S.plusCoord i ψ.1 x)

end Manifold.SpincStructureFour.DeterminantConnection
