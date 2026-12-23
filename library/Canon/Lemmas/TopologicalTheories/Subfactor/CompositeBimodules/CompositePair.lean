import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.SmallRank
import Canon.Lemmas.Subfactor.EvenPartPowers
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Composite pairs of bimodules

A composite pair in a class with a dimension consists of two self-dual objects `g`, `τ` with
`g ⊗ g ≅ 𝟙` and `τ ⊗ τ ≅ 𝟙 ⊞ τ`, of dimensions `1` and `δ`, that generate the class, with
`M ≅ 𝟙 ⊞ g` and `T ≅ 𝟙 ⊞ τ`.

## Main definitions

* `FarTopology.Subfactor.IsCompositePair`
-/

open CategoryTheory Limits MonoidalCategory Module

universe v u

namespace FarTopology.Subfactor

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasBinaryBiproducts C] [HasFiniteBiproducts C]

/-- The objects `g`, `τ` of the class `K` with dimension `d` are self-dual with only scalar
endomorphisms, `g ⊗ g ≅ 𝟙`, `τ ⊗ τ ≅ 𝟙 ⊞ τ`, their dimensions are `1` and `δ`, no map from the
unit object reaches them, every member is a summand of sums of powers of `g ⊞ τ`, and
`M ≅ 𝟙 ⊞ g`, `T ≅ 𝟙 ⊞ τ`. -/
structure IsCompositePair (K : ObjectProperty C) (d : C → ℝ) (δ : ℝ) (M T g τ : C) : Prop
    extends IsDimensionClass k K d where
  /-- The invertible object is self-adjoint. -/
  selfAdjoint_g : IsSelfAdjoint k K g
  /-- The golden object is self-adjoint. -/
  selfAdjoint_tau : IsSelfAdjoint k K τ
  /-- The invertible object is self-dual. -/
  exactPairing_g : Nonempty (ExactPairing g g)
  /-- The golden object is self-dual. -/
  exactPairing_tau : Nonempty (ExactPairing τ τ)
  /-- The first object is `𝟙 ⊞ g`. -/
  iso_unit_g : Nonempty (M ≅ 𝟙_ C ⊞ g)
  /-- The second object is `𝟙 ⊞ τ`. -/
  iso_unit_tau : Nonempty (T ≅ 𝟙_ C ⊞ τ)
  /-- The invertible object squares to the unit object. -/
  g_tensor_g : Nonempty (g ⊗ g ≅ 𝟙_ C)
  /-- The golden rule. -/
  tau_tensor_tau : Nonempty (τ ⊗ τ ≅ 𝟙_ C ⊞ τ)
  /-- The dimension of `g`. -/
  dim_g : d g = 1
  /-- The dimension of `τ`. -/
  dim_tau : d τ = δ
  /-- The endomorphisms of `g` are the scalars. -/
  finrank_end_g : finrank k (g ⟶ g) = 1
  /-- The endomorphisms of `τ` are the scalars. -/
  finrank_end_tau : finrank k (τ ⟶ τ) = 1
  /-- No map from the unit object reaches `g`. -/
  finrank_unit_hom_g : finrank k (𝟙_ C ⟶ g) = 0
  /-- No map from the unit object reaches `τ`. -/
  finrank_unit_hom_tau : finrank k (𝟙_ C ⟶ τ) = 0
  /-- The two objects generate. -/
  generated : K ≤ _root_.Subfactor.SummandOfPowers (g ⊞ τ)

end FarTopology.Subfactor
