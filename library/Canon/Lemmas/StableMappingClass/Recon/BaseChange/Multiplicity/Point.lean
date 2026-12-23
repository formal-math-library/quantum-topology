/-
Transversal points of fibre products of orbifolds.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Transversal points

At a transversal point of the fibre product of `f : X → Y` and `g : P → Y`, met once by
`(η, q) : Z → P × X`, the two maps are in a chart of `Y` the inclusions of two subspaces `A` and
`B` spanning the space with every translate, the third space is the chart of `A ⊓ B`, and the
orders of the groups satisfy `|G_Y| |G_Z| = |G_X| |G_P|`.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.IsChartOf`: a chart of a given atlas.
* `StableMappingClass.Recon.TransversalPoint`: the data.
-/

open Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- A chart compatible with those of an atlas and with the same weights. -/
structure OrbifoldChart.IsChartOf {X : Type u} [TopologicalSpace X] {d : ℕ}
    (c : OrbifoldChart d X) (weight : X → ℕ) (chart : X → OrbifoldChart d X) : Prop where
  /-- Transition maps into the charts of the atlas. -/
  compatible : ∀ x, c.IsCompatible (chart x)
  /-- Transition maps from the charts of the atlas. -/
  compatible' : ∀ x, (chart x).IsCompatible c
  /-- The weight is the order of the stabiliser. -/
  weight_eq : ∀ v ∈ c.source, weight (c.toFun v) = c.stabilizerCard v

end StableMappingClass.Moduli

namespace StableMappingClass.Recon

open StableMappingClass.Moduli

variable {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Z] {dX dY dP m : ℕ}

/-- **A transversal point** `z` of the fibre product of `f` and `g`, met once by `(η, q)`. -/
structure TransversalPoint (wX : X → ℕ) (chartX : X → OrbifoldChart dX X) (wY : Y → ℕ)
    (chartY : Y → OrbifoldChart dY Y) (wP : P → ℕ) (chartP : P → OrbifoldChart dP P)
    (wZ : Z → ℕ) (chartZ : Z → OrbifoldChart m Z) (f : C(X, Y)) (g : C(P, Y)) (q : C(Z, X))
    (η : C(Z, P)) (z : Z) where
  /-- The chart of the target. -/
  cY : OrbifoldChart dY Y
  /-- The chart of the first space. -/
  cX : OrbifoldChart dX X
  /-- The chart of the second space. -/
  cP : OrbifoldChart dP P
  /-- The chart of the third space. -/
  cZ : OrbifoldChart m Z
  isChartOf_Y : cY.IsChartOf wY chartY
  isChartOf_X : cX.IsChartOf wX chartX
  isChartOf_P : cP.IsChartOf wP chartP
  isChartOf_Z : cZ.IsChartOf wZ chartZ
  centre_X : cX.toFun 0 = q z
  centre_P : cP.toFun 0 = η z
  centre_Z : cZ.toFun 0 = z
  /-- The subspace of the first map. -/
  A : Submodule ℂ (Fin dY → ℂ)
  /-- The subspace of the second map. -/
  B : Submodule ℂ (Fin dY → ℂ)
  finrank_A : Module.finrank ℂ A = dX
  finrank_B : Module.finrank ℂ B = dP
  finrank_inf : Module.finrank ℂ ↥(A ⊓ B) = m
  /-- The translates are transversal. -/
  sup_act : ∀ γ : cY.G, A ⊔ B.map (cY.act γ).toLinearEquiv.toLinearMap = ⊤
  /-- The group fixes the intersection. -/
  act_eq_self : ∀ (γ : cY.G), ∀ v ∈ A ⊓ B, cY.act γ v = v
  /-- A neighbourhood of the centre. -/
  nhd : Set (Fin dY → ℂ)
  isOpen_nhd : IsOpen nhd
  zero_mem : (0 : Fin dY → ℂ) ∈ nhd
  nhd_subset : nhd ⊆ cY.source
  /-- The first map in the charts. -/
  toX : (Fin dY → ℂ) → (Fin dX → ℂ)
  /-- The second map in the charts. -/
  toP : (Fin dY → ℂ) → (Fin dP → ℂ)
  /-- The map of the intersection in the charts. -/
  toZ : (Fin dY → ℂ) → (Fin m → ℂ)
  differentiableOn_toX : DifferentiableOn ℂ toX nhd
  differentiableOn_toP : DifferentiableOn ℂ toP nhd
  differentiableOn_toZ : DifferentiableOn ℂ toZ nhd
  toX_zero : toX 0 = 0
  toP_zero : toP 0 = 0
  toZ_zero : toZ 0 = 0
  mapsTo_toX : MapsTo toX nhd cX.source
  mapsTo_toP : MapsTo toP nhd cP.source
  mapsTo_toZ : MapsTo toZ nhd cZ.source
  injOn_toX : InjOn toX (nhd ∩ A)
  injOn_toP : InjOn toP (nhd ∩ B)
  injOn_toZ : InjOn toZ (nhd ∩ ↑(A ⊓ B))
  map_toX : ∀ v ∈ nhd, v ∈ A → f (cX.toFun (toX v)) = cY.toFun v
  map_toP : ∀ v ∈ nhd, v ∈ B → g (cP.toFun (toP v)) = cY.toFun v
  fst_toZ : ∀ v ∈ nhd, v ∈ A ⊓ B → q (cZ.toFun (toZ v)) = cX.toFun (toX v)
  snd_toZ : ∀ v ∈ nhd, v ∈ A ⊓ B → η (cZ.toFun (toZ v)) = cP.toFun (toP v)
  /-- The point is met once. -/
  eq_of_eq : ∀ z', q z' = q z → η z' = η z → z' = z
  /-- The orders of the groups. -/
  card_eq : Nat.card cY.G * Nat.card cZ.G = Nat.card cX.G * Nat.card cP.G

end StableMappingClass.Recon
