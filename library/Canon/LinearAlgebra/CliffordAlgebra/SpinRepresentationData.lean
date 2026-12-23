import Canon.LinearAlgebra.CliffordAlgebra.SpinRepresentation
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford

open scoped TensorProduct

universe u v

namespace InnerProductSpace

/-- A spin representation of `Spin^c(V)`, with the module that induces it: a nonzero complex vector
space `Δ`, an action of the complex Clifford algebra `Cl^c(V)` of a Euclidean space with no invariant
complex subspace other than `0` and `Δ`, and the representation `rep` of `Spin^c(V)` on `Δ` that
this action restricts to.

See more: bohn-intro-sw-3-manifolds p.158
See more: bohn-intro-sw-3-manifolds p.157
Convention: the inducing module is kept with the representation, since for odd dimension two modules that are not isomorphic restrict to equivalent representations; `v` squares to `-‖v‖²` in the algebra. -/
structure SpinRepresentation (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The space of spinors. -/
  Δ : Type v
  [addCommGroup : AddCommGroup Δ]
  [module : Module ℂ Δ]
  /-- The module structure over the complex Clifford algebra. -/
  clifford : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) →ₐ[ℂ] Module.End ℂ Δ
  /-- `Δ ≠ 0`. -/
  nontrivial : Nontrivial Δ
  /-- The only `clifford`-invariant `ℂ`-subspaces of `Δ` are `0` and `Δ`. -/
  irreducible : ∀ U : Submodule ℂ Δ,
    (∀ (a : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) (w : Δ), w ∈ U → clifford a w ∈ U) →
      U = ⊥ ∨ U = ⊤
  /-- The spin representation of `Spin^c(V)` on `Δ`. -/
  rep : Representation ℂ (spinc V) Δ :=
    (clifford.toMonoidHom.comp (Units.coeHom _)).comp (spinc V).subtype
  /-- The spin representation is the restriction of `clifford` to `Spin^c(V)`. -/
  rep_eq : ∀ g : spinc V, rep g = clifford ((g : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ) :
    ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) := by intro; rfl

attribute [instance] SpinRepresentation.addCommGroup SpinRepresentation.module

namespace SpinRepresentation

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The spin representation: an element of `Spin^c(V)`, a unit of the complex Clifford algebra,
acts on `Δ` as that element of the algebra. -/
noncomputable instance instDistribMulAction (ρ : SpinRepresentation.{u, v} V) :
    DistribMulAction (spinc V) ρ.Δ where
  smul g ψ := ρ.clifford ((g : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ) :
    ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) ψ
  one_smul ψ := by
    change ρ.clifford _ ψ = ψ
    simp only [OneMemClass.coe_one, Units.val_one, map_one, Module.End.one_apply]
  mul_smul g h ψ := by
    change ρ.clifford _ ψ = ρ.clifford _ (ρ.clifford _ ψ)
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul, Module.End.mul_apply]
  smul_zero g := map_zero _
  smul_add g ψ φ := map_add _ ψ φ

/-- The spin representation is complex linear. -/
instance instSMulCommClass (ρ : SpinRepresentation.{u, v} V) : SMulCommClass (spinc V) ℂ ρ.Δ where
  smul_comm _ c ψ := map_smul _ c ψ

end SpinRepresentation

end InnerProductSpace
