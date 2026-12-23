import Canon.NumberTheory.GaloisRepresentation.Deformation.Basic
import Mathlib.Algebra.DualNumber

noncomputable section

universe u

open DualNumber

namespace Representation

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- `End⁰(M)`: for `M` finitely generated and free over `R`, the trace-zero `R`-linear
endomorphisms of `M`, a sub-`R[G]`-module of `End(M)`, `g` acting by `φ ↦ g ∘ φ ∘ g⁻¹`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
def traceZeroEnd (ρ : Representation R G M) [Module.Free R M] [Module.Finite R M] :
    Subrepresentation (ρ.linHom ρ) where
  toSubmodule := LinearMap.ker (LinearMap.trace R M)
  apply_mem_toSubmodule g φ hφ := by
    have h : (φ ∘ₗ ρ g⁻¹) ∘ₗ ρ g = φ := LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, Representation.inv_self_apply]
    rw [LinearMap.mem_ker] at hφ ⊢
    rw [Representation.linHom_apply, LinearMap.trace_comp_comm', h, hφ]

end Representation

namespace Matrix.GeneralLinearGroup

variable {R G : Type u} [CommRing R] [Group G] {d : ℕ}

/-- `M_ρ`: the underlying `R[G]`-module of `ρ : G → GL_d(R)`, namely `R^d` (column vectors) with
`g` acting by the matrix `ρ(g)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-not-underlying-module-of-a-representation. -/
abbrev toRep (ρ : G →* GL (Fin d) R) : Rep R G :=
  Rep.of (toRepresentation R ρ)

/-- `ad ρ = End(M_ρ)`: the `R`-linear endomorphisms of `M_ρ = R^d`, with
`(g φ)(m) = g (φ (g⁻¹ m))`, i.e. `φ ↦ ρ(g) φ ρ(g)⁻¹`. Its trace-zero part `ad⁰ρ` is `adZero ρ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
abbrev ad (ρ : G →* GL (Fin d) R) : Rep R G :=
  Rep.of ((toRepresentation R ρ).linHom (toRepresentation R ρ))

/-- Definition obligation of `infinitesimalDeformation`: the matrix form of the cocycle identity
of `ξ : G → ad ρ`, `ξ(gh) ρ(g) = ξ(g) ρ(g) + ρ(g) ξ(h)`, matrices in the standard basis of `R^d`
(used by its `map_mul'`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
private theorem toMatrix'_cocycle_mul (ρ : G →* GL (Fin d) R)
    (ξ : groupCohomology.cocycles₁
      (Rep.of ((toRepresentation R ρ).linHom (toRepresentation R ρ))))
    (g h : G) :
    LinearMap.toMatrix' (ξ (g * h)) * (ρ g : Matrix (Fin d) (Fin d) R) =
      LinearMap.toMatrix' (ξ g) * (ρ g : Matrix (Fin d) (Fin d) R) +
        (ρ g : Matrix (Fin d) (Fin d) R) * LinearMap.toMatrix' (ξ h) := by
  have hρ : ∀ k : G, (ρ k : Matrix (Fin d) (Fin d) R) =
      LinearMap.toMatrix' (toRepresentation R ρ k) := fun k ↦ by
    rw [show toRepresentation R ρ k = Matrix.toLin' (ρ k : Matrix (Fin d) (Fin d) R) from
      LinearMap.ext fun v ↦ rfl, LinearMap.toMatrix'_toLin']
  have hξ : ξ (g * h) ∘ₗ toRepresentation R ρ g =
      ξ g ∘ₗ toRepresentation R ρ g + toRepresentation R ρ g ∘ₗ ξ h := by
    rw [(groupCohomology.mem_cocycles₁_iff ξ).1 ξ.2 g h]
    refine LinearMap.ext fun v ↦ ?_
    change toRepresentation R ρ g (ξ h (toRepresentation R ρ g⁻¹ (toRepresentation R ρ g v))) +
      ξ g (toRepresentation R ρ g v) = _
    rw [Representation.inv_self_apply, add_comm]
    rfl
  rw [hρ, ← LinearMap.toMatrix'_comp, hξ, map_add, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_comp]

/-- `ρ_ξ : G → GL_d(R[ε]/(ε²))`, `g ↦ (1 + ε ξ(g)) ρ(g)`: the infinitesimal deformation of
`ρ : G → GL_d(R)` along a 1-cocycle `ξ : G → ad ρ`, with `ξ(g)` acting through its matrix in the
standard basis of `R^d`. The type of `ξ` is `cocycles₁ (ad ρ)`, written out.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
def infinitesimalDeformation (ρ : G →* GL (Fin d) R)
    (ξ : groupCohomology.cocycles₁
      (Rep.of ((toRepresentation R ρ).linHom (toRepresentation R ρ)))) :
    G →* GL (Fin d) (DualNumber R) :=
  MonoidHom.toHomUnits
    { toFun g := (algebraMap R (DualNumber R)).mapMatrix (ρ g : Matrix (Fin d) (Fin d) R) +
        (ε : DualNumber R) • (algebraMap R (DualNumber R)).mapMatrix
          (LinearMap.toMatrix' (ξ g) * (ρ g : Matrix (Fin d) (Fin d) R))
      map_one' := by
        simp only [map_one, Units.val_one, map_zero, groupCohomology.cocycles₁_map_one, mul_one,
          smul_zero, add_zero]
      map_mul' g h := by
        rw [map_mul ρ, Units.val_mul, ← Matrix.mul_assoc, toMatrix'_cocycle_mul]
        simp only [map_mul, map_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_smul, eps_mul_eps, zero_smul, add_zero, Matrix.mul_assoc]
        abel }

end Matrix.GeneralLinearGroup
