import Canon.Geometry.Manifold.LieGroup.CartanInvolution
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom

open scoped ContDiff

noncomputable section

namespace Setoid

variable {A B : Type*}

/-- `B` classifies the elements of `A` modulo the equivalence relation `s` through `f : A → B`
(`B` classifies the `s`-classes of elements of `A`): `f` is surjective and its fibres are exactly
the `s`-classes, `f a = f a' ↔ s a a'`; equivalently `f` induces a bijection `A/s ≃ B`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties),
Notations and conventions, unnumbered, p. 266.
Catalogue: nt-def-classifies-terminology-for-quotient-sets. -/
def Classifies (s : Setoid A) (f : A → B) : Prop :=
  Function.Surjective f ∧ Setoid.ker f = s

end Setoid

namespace Matrix.GeneralLinearGroup.AlgebraicSubgroup

variable {n : ℕ} (G : AlgebraicSubgroup n)

/-- `G(ℝ)⁺`: the identity component of `G(ℝ) ⊆ GL_n(ℝ)` for the real topology.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §3,
unnumbered, p. 289.
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose, unnumbered.
Catalogue: nt-def-arithmetic-subgroup-of-a-connected-real-lie-group. -/
def realIdentityComponent : Subgroup (G.points ℝ) :=
  Subgroup.connectedComponentOfOne (G.points ℝ)

/-- `Γ₀ ∩ G(ℝ)⁺`: the elements of `G(ℝ)⁺` lying in the image of `Γ₀ ⊆ GL_n(ℚ)` in `GL_n(ℝ)`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §3,
unnumbered, p. 289.
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose, unnumbered.
Catalogue: nt-def-arithmetic-subgroup-of-a-connected-real-lie-group. -/
def infRealIdentityComponent (Γ₀ : Subgroup (GL (Fin n) ℚ)) :
    Subgroup G.realIdentityComponent :=
  (Γ₀.map (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ))).comap
    ((G.points ℝ).subtype.comp G.realIdentityComponent.subtype)

end Matrix.GeneralLinearGroup.AlgebraicSubgroup

namespace LieGroup

open Matrix.GeneralLinearGroup

/-- A subgroup `Γ` of a real Lie group `H` is arithmetic: there are an algebraic group `G ⊆ GL_n`
over `ℚ`, an arithmetic subgroup `Γ₀` of `G(ℚ)` and a continuous surjective homomorphism
`φ : G(ℝ)⁺ → H` with compact kernel such that `φ(Γ₀ ∩ G(ℝ)⁺) = Γ`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §3,
unnumbered, p. 289.
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose, unnumbered.
Catalogue: nt-def-arithmetic-subgroup-of-a-connected-real-lie-group. -/
def IsArithmeticSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] (I : ModelWithCorners ℝ E M) {H : Type*} [Group H] [TopologicalSpace H]
    [ChartedSpace M H] [LieGroup I ∞ H] (Γ : Subgroup H) : Prop :=
  ∃ (n : ℕ) (G : AlgebraicSubgroup n) (Γ₀ : Subgroup (GL (Fin n) ℚ))
    (φ : G.realIdentityComponent →ₜ* H),
    Matrix.GeneralLinearGroup.IsArithmeticSubgroup (G.points ℚ) Γ₀ ∧ Function.Surjective φ ∧
      IsCompact (φ.toMonoidHom.ker : Set G.realIdentityComponent) ∧
      (G.infRealIdentityComponent Γ₀).map φ.toMonoidHom = Γ

end LieGroup
