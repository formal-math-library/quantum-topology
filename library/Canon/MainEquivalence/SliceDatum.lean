import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.MainEquivalence.Separated.ConnectionElement
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# Deformations of a connection under a Levi subgroup

Let `M` be a maximal Levi subgroup of a reductive group `G`, the centraliser of a cocharacter `l`,
and let `c₀` be an irreducible connection under `M` over a differential field `E`. Matrices `A` and
`B` of weights `1` and `-1` deform it to the connections `c₀ + a A + b B` under `G`.

## Main definitions

* `MainEquivalence.gauge`, `MainEquivalence.loopGauge`: gauge transformations.
* `MainEquivalence.IsSliceDatum`: the conditions on `c₀`, `A` and `B`.
* `MainEquivalence.IsMember`: the connections `c₀ + a A + b B` over power series.
-/

noncomputable section

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TrivSqZeroExt
open scoped PowerSeries LaurentSeries

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Gauge

variable {R : Type*} [CommRing R] [Algebra k R] (D : Derivation k R R)

/-- The gauge transformation of a connection by a point of the group. -/
def gauge (c : Points k H (DualNumber R)) (g : Points k H R) : Points k H (DualNumber R) :=
  (pointsMap k H (flow D) g)⁻¹ * c * pointsMap k H (TrivSqZeroExt.inlAlgHom k R R) g

/-- The gauge transformation of a connection over Laurent series by a loop. -/
def loopGauge (c : LoopGroup k H (DualNumber R)) (g : LoopGroup k H R) :
    LoopGroup k H (DualNumber R) :=
  (LoopGroup.map k H (flow D) g)⁻¹ * c *
    LoopGroup.map k H (TrivSqZeroExt.inlAlgHom k R R) g

end Gauge

variable {E : Type u} [Field E] [Algebra k E] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ}

/-- An irreducible connection `c₀` under the centraliser of a cocharacter `l` without horizontal
matrices of weights other than `0`, and two matrices `A` and `B` of weights `1` and `-1` that are
not exact.

This is meant for a fundamental cocharacter `l`, whose centraliser is a maximal Levi subgroup. If
the centraliser has a central cocharacter that is not a multiple of `l` up to a central one of the
whole group, then no connection meets `exists_fixedIdeal_eq_bot`, irreducible or not. -/
structure IsSliceDatum (V : WeightRep P.torus n) (D : Derivation k E E) (l : Λ →+ ℤ)
    (c₀ : Points k H (DualNumber E)) (A B : Matrix (Fin n) (Fin n) E) : Prop where
  fst_eq_one : pointsMap k H (fstHom k E E) c₀ = 1
  mem_levi : ∀ f ∈ fixedIdeal (innerAction P.torus) l, pointHom c₀ f = 0
  weight_A : ∀ i j, l (V.χ i) ≠ l (V.χ j) + 1 → A i j = 0
  weight_B : ∀ i j, l (V.χ i) + 1 ≠ l (V.χ j) → B i j = 0
  /-- The connection is irreducible: after a change of frame by a point of the centraliser it lies in
  a parabolic subgroup, the attractor of a cocharacter `x`, only if the whole centraliser does. -/
  attractorIdeal_le : ∀ m : Points k H E,
    (∀ f ∈ fixedIdeal (innerAction P.torus) l, pointHom m f = 0) → ∀ x : Λ →+ ℤ,
      (∀ f ∈ attractorIdeal (innerAction P.torus) x, pointHom (gauge D c₀ m) f = 0) →
        attractorIdeal (innerAction P.torus) x ≤ fixedIdeal (innerAction P.torus) l
  not_exact_A : ∀ (Y : Matrix (Fin n) (Fin n) E) (α : E), D α = 0 →
    (∀ i j, l (V.χ i) ≤ l (V.χ j) → Y i j = 0) →
      Y.map D = (V.mat c₀).map snd * Y - Y * (V.mat c₀).map snd + α • A → Y = 0 ∧ α = 0
  not_exact_B : ∀ (Y : Matrix (Fin n) (Fin n) E) (β : E), D β = 0 →
    (∀ i j, l (V.χ j) ≤ l (V.χ i) → Y i j = 0) →
      Y.map D = (V.mat c₀).map snd * Y - Y * (V.mat c₀).map snd + β • B → Y = 0 ∧ β = 0

/-- The connection `c` over power series is `c₀ + a A + b B`. -/
structure IsMember (V : WeightRep P.torus n) (c₀ : Points k H (DualNumber E))
    (A B : Matrix (Fin n) (Fin n) E) (a b : E⟦X⟧) (c : ArcGroup k H (DualNumber E)) : Prop where
  fst_eq_one : ArcGroup.map k H (fstHom k E E) c = 1
  snd_eq : ∀ i j m, (PowerSeries.coeff m (V.mat c i j)).snd = PowerSeries.coeff m
    (PowerSeries.C (V.mat c₀ i j).snd + a * PowerSeries.C (A i j) + b * PowerSeries.C (B i j))

end MainEquivalence

end
